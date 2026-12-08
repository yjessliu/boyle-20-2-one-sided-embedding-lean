import BoyleEmb.Paths

/-!
# (H1): `h(E0) < log 2`

Words of length `m + 1` of `E0` are paths of length `m`, so by the weight bound there are at most
`Σᵢⱼ c m i j ≤ (436/43) · 1.6ᵐ` of them.  Hence for `n ≥ 11` there are at most `1.9ⁿ` words of
length `n`, so `h(E0) ≤ log 1.9 < log 2`.
-/

namespace BoyleEmb

open Finset

lemma words_E0_card_le (m : ℕ) : 43 * (words E0 (m + 1)).ncard * 10 ^ m ≤ 436 * 16 ^ m := by
  let F : Finset (Fin (m + 1) → Fin 4) := univ.biUnion fun i => univ.biUnion fun j => paths m i j
  have hsub : words E0 (m + 1) ⊆ (F : Set (Fin (m + 1) → Fin 4)) := by
    rintro w ⟨x, hx, hxw⟩
    simp only [F, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe]
    refine ⟨w 0, w (Fin.last m), ?_⟩
    simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    intro k
    rw [← hxw, ← hxw]
    simpa using hx k
  have hcard : (words E0 (m + 1)).ncard ≤ ∑ i, ∑ j, c m i j := by
    calc (words E0 (m + 1)).ncard ≤ (F : Set (Fin (m + 1) → Fin 4)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet F)
      _ = F.card := Set.ncard_coe_finset F
      _ ≤ ∑ i, (univ.biUnion fun j => paths m i j).card := Finset.card_biUnion_le
      _ ≤ ∑ i, ∑ j, c m i j := Finset.sum_le_sum fun i _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => card_paths_le m i j)
  calc 43 * (words E0 (m + 1)).ncard * 10 ^ m ≤ ∑ i, 43 * (∑ j, c m i j) * 10 ^ m := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)
    _ ≤ ∑ _i : Fin 4, 109 * 16 ^ m := Finset.sum_le_sum fun i _ => row_le m i
    _ = 436 * 16 ^ m := by simp; ring

lemma ineq19 (m : ℕ) (hm : 10 ≤ m) : 4360 * 16 ^ m ≤ 817 * 19 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℕ) < 16) m]

/-- For `n ≥ 11`, `E0` has at most `1.9ⁿ` words of length `n`. -/
lemma words_E0_le (n : ℕ) (hn : 11 ≤ n) :
    ((words E0 n).ncard : ℝ) ≤ (19 / 10 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := words_E0_card_le m
  have h2 := ineq19 m (by omega)
  have h3 : (words E0 (m + 1)).ncard * 10 ^ (m + 1) ≤ 19 ^ (m + 1) := by
    have : 43 * ((words E0 (m + 1)).ncard * 10 ^ (m + 1)) ≤ 43 * 19 ^ (m + 1) := by
      calc 43 * ((words E0 (m + 1)).ncard * 10 ^ (m + 1))
          = (43 * (words E0 (m + 1)).ncard * 10 ^ m) * 10 := by ring
        _ ≤ 436 * 16 ^ m * 10 := Nat.mul_le_mul_right _ h1
        _ = 4360 * 16 ^ m := by ring
        _ ≤ 817 * 19 ^ m := h2
        _ = 43 * 19 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  have h4 : ((words E0 (m + 1)).ncard : ℝ) * 10 ^ (m + 1) ≤ 19 ^ (m + 1) := by exact_mod_cast h3
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact h4

theorem e0H1 : E0H1 := by
  unfold E0H1 entropy
  have hlt : Real.log (19 / 10) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  refine lt_of_le_of_lt ?_ hlt
  refine Filter.limsup_le_of_le ?_ ?_
  · refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) fun n => ?_
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 11] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hnpos]
    by_cases h0 : (words E0 n).ncard = 0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Real.log_nonneg (by norm_num)) hnpos.le
    · have hpos : (0 : ℝ) < (words E0 n).ncard := by exact_mod_cast Nat.pos_of_ne_zero h0
      calc Real.log ((words E0 n).ncard) ≤ Real.log ((19 / 10 : ℝ) ^ n) :=
            Real.log_le_log hpos (words_E0_le n hn)
        _ = Real.log (19 / 10) * n := by rw [Real.log_pow]; ring

end BoyleEmb
