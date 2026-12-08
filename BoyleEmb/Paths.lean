import BoyleEmb.Basic

/-!
# Counting paths in the graph of `E0`

`c n i j` is the `(i, j)` entry of `Aⁿ`, defined by recursion.  It bounds the number of
allowed words of length `n + 1` from `i` to `j`, and it satisfies the weight bound
`Σⱼ c n i j · v j ≤ 1.6ⁿ · v i` for the positive vector `v = (43, 109, 100, 66)`
(which satisfies `A v ≤ 1.6 v` entrywise).
-/

namespace BoyleEmb

open Finset

/-- `c n i j = (Aⁿ) i j`, computed by recursion. -/
def c : ℕ → Fin 4 → Fin 4 → ℕ
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑ k, A i k * c n k j

/-- A positive sub-eigenvector: `A v ≤ 1.6 v`. -/
def v : Fin 4 → ℕ := ![43, 109, 100, 66]

lemma Av_le (i : Fin 4) : 10 * ∑ k, A i k * v k ≤ 16 * v i := by
  fin_cases i <;> decide

lemma v_ge (i : Fin 4) : 43 ≤ v i := by fin_cases i <;> decide
lemma v_le (i : Fin 4) : v i ≤ 109 := by fin_cases i <;> decide

lemma A_le_one (i k : Fin 4) : A i k ≤ 1 := by fin_cases i <;> fin_cases k <;> decide

lemma weight (n : ℕ) (i : Fin 4) : (∑ j, c n i j * v j) * 10 ^ n ≤ 16 ^ n * v i := by
  induction n generalizing i with
  | zero =>
    simp [c]
  | succ n ih =>
    have e : ∑ j, c (n + 1) i j * v j = ∑ k, A i k * ∑ j, c n k j * v j := by
      simp only [c, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    calc (∑ k, A i k * ∑ j, c n k j * v j) * 10 ^ (n + 1)
        = 10 * ∑ k, A i k * ((∑ j, c n k j * v j) * 10 ^ n) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ 10 * ∑ k, A i k * (16 ^ n * v k) := by
          exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (ih k))
      _ = 16 ^ n * (10 * ∑ k, A i k * v k) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ 16 ^ n * (16 * v i) := Nat.mul_le_mul_left _ (Av_le i)
      _ = 16 ^ (n + 1) * v i := by ring

/-- Diagonal bound: `c n i i · 10ⁿ ≤ 16ⁿ`. -/
lemma diag_le (n : ℕ) (i : Fin 4) : c n i i * 10 ^ n ≤ 16 ^ n := by
  have h1 : c n i i * v i ≤ ∑ j, c n i j * v j :=
    Finset.single_le_sum (f := fun j => c n i j * v j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 := weight n i
  have hv : 0 < v i := lt_of_lt_of_le (by norm_num) (v_ge i)
  have : c n i i * 10 ^ n * v i ≤ 16 ^ n * v i := by
    calc c n i i * 10 ^ n * v i = (c n i i * v i) * 10 ^ n := by ring
      _ ≤ (∑ j, c n i j * v j) * 10 ^ n := by gcongr
      _ ≤ 16 ^ n * v i := h2
  exact Nat.le_of_mul_le_mul_right this hv

/-- Row-sum bound: `43 · (Σⱼ c n i j) · 10ⁿ ≤ 109 · 16ⁿ`. -/
lemma row_le (n : ℕ) (i : Fin 4) : 43 * (∑ j, c n i j) * 10 ^ n ≤ 109 * 16 ^ n := by
  have h1 : 43 * ∑ j, c n i j ≤ ∑ j, c n i j * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [mul_comm]; exact Nat.mul_le_mul_left _ (v_ge j)
  calc 43 * (∑ j, c n i j) * 10 ^ n ≤ (∑ j, c n i j * v j) * 10 ^ n := by gcongr
    _ ≤ 16 ^ n * v i := weight n i
    _ ≤ 16 ^ n * 109 := by gcongr; exact v_le i
    _ = 109 * 16 ^ n := by ring

/-- Prepend a symbol to a finite word. -/
def consW {n : ℕ} (i : Fin 4) (w : Fin (n + 1) → Fin 4) : Fin (n + 2) → Fin 4 := Fin.cons i w

/-- Allowed words of length `n + 1` from `i` to `j` (as a finset). -/
def paths (n : ℕ) (i j : Fin 4) : Finset (Fin (n + 1) → Fin 4) :=
  univ.filter fun w => (∀ k : Fin n, A (w k.castSucc) (w k.succ) = 1) ∧ w 0 = i ∧ w (Fin.last n) = j

lemma card_paths_le (n : ℕ) (i j : Fin 4) : (paths n i j).card ≤ c n i j := by
  induction n generalizing i with
  | zero =>
    by_cases hij : i = j
    · simp only [c, hij, ite_true]
      refine Finset.card_le_one.2 fun w hw w' hw' => ?_
      simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
      funext k
      have : k = 0 := Fin.ext (by have := k.isLt; simp)
      subst this
      rw [hw.2.1, hw'.2.1]
    · simp only [c, hij, ite_false, Nat.le_zero, Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
      simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hij (by rw [← hw.2.1, ← hw.2.2]; rfl)
  | succ n ih =>
    have hsub : paths (n + 1) i j ⊆
        (univ.filter fun k => A i k = 1).biUnion fun k => (paths n k j).image (consW i) := by
      intro w hw
      simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨hpath, h0, hlast⟩ := hw
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      refine ⟨w 1, ?_, Fin.tail w, ?_, ?_⟩
      · have := hpath 0; rw [← h0]; exact this
      · simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun k => ?_, rfl, ?_⟩
        · have := hpath k.succ
          show A (w k.castSucc.succ) (w k.succ.succ) = 1
          rw [Fin.succ_castSucc]; exact this
        · show w (Fin.last n).succ = j
          rw [Fin.succ_last]; exact hlast
      · subst h0; exact Fin.cons_self_tail w
    calc (paths (n + 1) i j).card
        ≤ ∑ k ∈ univ.filter (fun k => A i k = 1), ((paths n k j).image (consW i)).card :=
          by refine (Finset.card_le_card hsub).trans ?_; exact Finset.card_biUnion_le
      _ ≤ ∑ k ∈ univ.filter (fun k => A i k = 1), c n k j :=
          Finset.sum_le_sum fun k _ => Finset.card_image_le.trans (ih k)
      _ = ∑ k, A i k * c n k j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          have := A_le_one i k
          split_ifs with h
          · rw [h, one_mul]
          · have : A i k = 0 := by omega
            rw [this, zero_mul]
      _ = c (n + 1) i j := rfl

end BoyleEmb
