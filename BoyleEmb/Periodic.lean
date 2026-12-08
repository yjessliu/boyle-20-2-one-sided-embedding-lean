import BoyleEmb.Paths

/-!
# (H3): least-period point counts

`E0` side: a point of `E0` of least period `n` is fixed by `σⁿ`, so its first `n + 1` symbols form a
closed path of length `n`; hence there are at most `T n = Σᵢ c n i i = tr Aⁿ` of them.

2-shift side: there are `2ⁿ` points fixed by `σⁿ`; those of least period `< n` have a period
`d ≤ n/2`, and there are at most `S n = Σ_{1 ≤ d ≤ n/2} 2ᵈ` of them.

Arithmetic: `T n + S n ≤ 2ⁿ` for all `n ≥ 1` (exact computation for `n ≤ 7`; weight bound
`T n ≤ 4 · 1.6ⁿ` for `n ≥ 8`).
-/

namespace BoyleEmb

open Finset

lemma iterate_shift_apply {α : Type*} (x : ℕ → α) (n k : ℕ) : (shift^[n] x) k = x (k + n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

lemma periodic_mod {α : Type*} {x : ℕ → α} {n : ℕ} (hx : shift^[n] x = x) (k : ℕ) :
    x k = x (k % n) := by
  have step : ∀ q r, x (r + n * q) = x r := by
    intro q
    induction q with
    | zero => intro r; rfl
    | succ q ih =>
      intro r
      have h := congrFun hx (r + n * q)
      rw [iterate_shift_apply] at h
      rw [show r + n * (q + 1) = r + n * q + n by ring, h, ih]
  conv_lhs => rw [← Nat.mod_add_div k n]
  exact step _ _

/-- Points of `S` fixed by `σⁿ`. -/
def fixPts {α : Type*} (S : Set (ℕ → α)) (n : ℕ) : Set (ℕ → α) := {x | x ∈ S ∧ shift^[n] x = x}

lemma leastPeriod_subset_fix {α : Type*} (S : Set (ℕ → α)) (n : ℕ) :
    leastPeriodPoints S n ⊆ fixPts S n := by
  rintro x ⟨hx, hmin⟩
  refine ⟨hx, ?_⟩
  have := Function.isPeriodicPt_minimalPeriod shift x
  rw [hmin] at this
  exact this

/-- Two points fixed by `σⁿ` (`n ≥ 1`) that agree below `n` are equal. -/
lemma eq_of_fix {α : Type*} {x y : ℕ → α} {n : ℕ} (hn : 0 < n) (hx : shift^[n] x = x)
    (hy : shift^[n] y = y) (h : ∀ k < n, x k = y k) : x = y := by
  funext k
  rw [periodic_mod hx k, periodic_mod hy k]
  exact h _ (Nat.mod_lt _ hn)

/-! ## `E0` side -/

/-- `tr Aⁿ`. -/
def T (n : ℕ) : ℕ := ∑ i, c n i i

lemma encard_fix_E0_le (n : ℕ) (hn : 0 < n) : (fixPts E0 n).encard ≤ T n := by
  let r : (ℕ → Fin 4) → (Fin (n + 1) → Fin 4) := fun x k => x k
  let F : Finset (Fin (n + 1) → Fin 4) := univ.biUnion fun i => paths n i i
  have hmaps : Set.MapsTo r (fixPts E0 n) (F : Set (Fin (n + 1) → Fin 4)) := by
    rintro x ⟨hx, hfix⟩
    simp only [F, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe]
    refine ⟨x 0, ?_⟩
    simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, r]
    refine ⟨fun k => ?_, by simp, ?_⟩
    · simpa using hx k
    · have := congrFun hfix 0
      rw [iterate_shift_apply] at this
      simpa using this
  have hinj : Set.InjOn r (fixPts E0 n) := by
    intro x hx y hy hxy
    refine eq_of_fix hn hx.2 hy.2 fun k hk => ?_
    have := congrFun hxy ⟨k, by omega⟩
    simpa [r] using this
  calc (fixPts E0 n).encard ≤ (F : Set (Fin (n + 1) → Fin 4)).encard :=
        Set.encard_le_encard_of_injOn hmaps hinj
    _ = F.card := Set.encard_coe_eq_coe_finsetCard F
    _ ≤ T n := by
        have : F.card ≤ T n :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => card_paths_le n i i)
        exact_mod_cast this

/-! ## 2-shift side -/

lemma encard_fix_full_le (d : ℕ) (hd : 0 < d) : (fixPts (fullShift 2) d).encard ≤ 2 ^ d := by
  let r : (ℕ → Fin 2) → (Fin d → Fin 2) := fun x k => x k
  have hinj : Set.InjOn r (fixPts (fullShift 2) d) := by
    intro x hx y hy hxy
    refine eq_of_fix hd hx.2 hy.2 fun k hk => ?_
    have := congrFun hxy ⟨k, hk⟩
    simpa [r] using this
  calc (fixPts (fullShift 2) d).encard ≤ (Set.univ : Set (Fin d → Fin 2)).encard :=
        Set.encard_le_encard_of_injOn (fun _ _ => Set.mem_univ _) hinj
    _ = 2 ^ d := by simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]

lemma encard_fix_full_ge (n : ℕ) (hn : 0 < n) : (2 : ℕ∞) ^ n ≤ (fixPts (fullShift 2) n).encard := by
  let e : (Fin n → Fin 2) → (ℕ → Fin 2) := fun w k => w ⟨k % n, Nat.mod_lt _ hn⟩
  have hmaps : Set.MapsTo e Set.univ (fixPts (fullShift 2) n) := by
    intro w _
    refine ⟨Set.mem_univ _, funext fun k => ?_⟩
    rw [iterate_shift_apply]
    simp [e, Nat.add_mod_right]
  have hinj : Set.InjOn e Set.univ := by
    intro w _ w' _ h
    funext k
    have := congrFun h k
    simpa [e, Nat.mod_eq_of_lt k.isLt] using this
  calc (2 : ℕ∞) ^ n = (Set.univ : Set (Fin n → Fin 2)).encard := by
        simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ ≤ _ := Set.encard_le_encard_of_injOn hmaps hinj

lemma encard_biUnion_le' {β : Type*} (s : Finset ℕ) (f : ℕ → Set β) :
    (⋃ d ∈ s, f d).encard ≤ ∑ d ∈ s, (f d).encard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

/-- `S n = Σ_{1 ≤ d ≤ n/2} 2ᵈ`. -/
def Ssum (n : ℕ) : ℕ := ∑ d ∈ Icc 1 (n / 2), 2 ^ d

lemma fix_subset (n : ℕ) (hn : 0 < n) :
    fixPts (fullShift 2) n ⊆
      leastPeriodPoints (fullShift 2) n ∪ ⋃ d ∈ Icc 1 (n / 2), fixPts (fullShift 2) d := by
  rintro y ⟨-, hy⟩
  have hper : Function.IsPeriodicPt shift n y := hy
  have hpos := hper.minimalPeriod_pos hn
  have hdvd := hper.minimalPeriod_dvd
  by_cases heq : Function.minimalPeriod shift y = n
  · exact Or.inl ⟨Set.mem_univ _, heq⟩
  · right
    set m := Function.minimalPeriod shift y with hm
    have hle : m ≤ n / 2 := by
      obtain ⟨q, hq⟩ := hdvd
      have hq2 : 2 ≤ q := by
        rcases q with _ | _ | q
        · omega
        · simp at hq; omega
        · omega
      rw [Nat.le_div_iff_mul_le (by norm_num), hq]
      exact Nat.mul_le_mul_left _ hq2
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨m, ⟨hpos, hle⟩, Set.mem_univ _, Function.isPeriodicPt_minimalPeriod shift y⟩

lemma leastPeriod_full_ge (n : ℕ) (hn : 0 < n) :
    (2 : ℕ∞) ^ n ≤ (leastPeriodPoints (fullShift 2) n).encard + Ssum n := by
  calc (2 : ℕ∞) ^ n ≤ (fixPts (fullShift 2) n).encard := encard_fix_full_ge n hn
    _ ≤ (leastPeriodPoints (fullShift 2) n ∪
          ⋃ d ∈ Icc 1 (n / 2), fixPts (fullShift 2) d).encard :=
        Set.encard_le_encard (fix_subset n hn)
    _ ≤ (leastPeriodPoints (fullShift 2) n).encard +
          (⋃ d ∈ Icc 1 (n / 2), fixPts (fullShift 2) d).encard := Set.encard_union_le _ _
    _ ≤ (leastPeriodPoints (fullShift 2) n).encard + ∑ d ∈ Icc 1 (n / 2), (2 : ℕ∞) ^ d := by
        refine add_le_add le_rfl ((encard_biUnion_le' _ _).trans ?_)
        exact Finset.sum_le_sum fun d hd =>
          encard_fix_full_le d (by simp at hd; omega)
    _ = (leastPeriodPoints (fullShift 2) n).encard + Ssum n := by
        simp [Ssum]

/-! ## Arithmetic -/

lemma Ssum_le (m : ℕ) : ∑ d ∈ Icc 1 m, 2 ^ d ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ 2 (m + 1)]
    omega

lemma big_ineq (n : ℕ) (hn : 8 ≤ n) : 16 * 16 ^ n ≤ 3 * 20 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℕ) < 16) n]

lemma T_add_S_le (n : ℕ) (hn : 1 ≤ n) : T n + Ssum n ≤ 2 ^ n := by
  by_cases hsmall : n ≤ 7
  · interval_cases n <;> decide
  · push Not at hsmall
    have hT : 4 * T n ≤ 3 * 2 ^ n := by
      have h1 : T n * 10 ^ n ≤ 4 * 16 ^ n := by
        unfold T
        rw [Finset.sum_mul]
        calc ∑ i, c n i i * 10 ^ n ≤ ∑ _i : Fin 4, 16 ^ n := Finset.sum_le_sum fun i _ => diag_le n i
          _ = 4 * 16 ^ n := by simp
      have h2 := big_ineq n (by omega)
      have h3 : (4 * T n) * 10 ^ n ≤ (3 * 2 ^ n) * 10 ^ n := by
        calc (4 * T n) * 10 ^ n = 4 * (T n * 10 ^ n) := by ring
          _ ≤ 4 * (4 * 16 ^ n) := Nat.mul_le_mul_left _ h1
          _ = 16 * 16 ^ n := by ring
          _ ≤ 3 * 20 ^ n := h2
          _ = (3 * 2 ^ n) * 10 ^ n := by rw [show (20 : ℕ) = 2 * 10 by norm_num, mul_pow]; ring
      exact Nat.le_of_mul_le_mul_right h3 (by positivity)
    have hS : 4 * Ssum n ≤ 2 ^ n := by
      have h1 := Ssum_le (n / 2)
      have h2 : 4 * 2 ^ (n / 2 + 1) ≤ 2 ^ n := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold Ssum
      omega
    omega

theorem e0H3 : E0H3 := by
  intro n hn
  have h1 := (Set.encard_le_encard (leastPeriod_subset_fix E0 n)).trans (encard_fix_E0_le n hn)
  have h2 := leastPeriod_full_ge n hn
  have h3 : ((T n : ℕ) : ℕ∞) + (Ssum n : ℕ∞) ≤ 2 ^ n := by exact_mod_cast T_add_S_le n hn
  have h4 : (T n : ℕ∞) + Ssum n ≤ (leastPeriodPoints (fullShift 2) n).encard + Ssum n :=
    h3.trans h2
  have h5 : (T n : ℕ∞) ≤ (leastPeriodPoints (fullShift 2) n).encard :=
    (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h4
  exact h1.trans h5

end BoyleEmb
