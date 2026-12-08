import BoyleEmb.Statement

/-!
# Basic facts: prepending a symbol, the subshift `E0`, preimages, mixing
-/

namespace BoyleEmb

/-- Prepend a symbol: `cons a x = a x₀ x₁ …`. -/
def cons {α : Type*} (a : α) (x : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => x i

@[simp] lemma cons_zero {α : Type*} (a : α) (x : ℕ → α) : cons a x 0 = a := rfl
@[simp] lemma cons_succ {α : Type*} (a : α) (x : ℕ → α) (i : ℕ) : cons a x (i + 1) = x i := rfl
@[simp] lemma shift_cons {α : Type*} (a : α) (x : ℕ → α) : shift (cons a x) = x := rfl
@[simp] lemma shift_apply {α : Type*} (x : ℕ → α) (i : ℕ) : shift x i = x (i + 1) := rfl

lemma cons_head_shift {α : Type*} (y : ℕ → α) : cons (y 0) (shift y) = y := by
  funext i; cases i <;> rfl

lemma E0_shift {x : ℕ → Fin 4} (hx : x ∈ E0) : shift x ∈ E0 := fun i => hx (i + 1)

lemma E0_cons {a : Fin 4} {x : ℕ → Fin 4} (hx : x ∈ E0) (ha : A a (x 0) = 1) : cons a x ∈ E0 := by
  intro i
  cases i with
  | zero => exact ha
  | succ i => exact hx i

lemma isClosed_E0 : IsClosed E0 := by
  have : E0 = ⋂ i : ℕ, {x : ℕ → Fin 4 | A (x i) (x (i + 1)) = 1} := by
    ext x; simp [E0]
  rw [this]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_discrete {p : Fin 4 × Fin 4 | A p.1 p.2 = 1}).preimage
    (f := fun x : ℕ → Fin 4 => (x i, x (i + 1))) (by fun_prop)

theorem e0IsSubshift : E0IsSubshift := ⟨isClosed_E0, fun _ hx => E0_shift hx⟩

theorem e0Mixing : E0Mixing := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [A, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]

/-- The periodic point `(032)^∞`. -/
def p032 : ℕ → Fin 4 := fun i => if i % 3 = 0 then 0 else if i % 3 = 1 then 3 else 2

lemma p032_mem : p032 ∈ E0 := by
  intro i
  rcases (by omega : (i % 3 = 0 ∧ (i + 1) % 3 = 1) ∨ (i % 3 = 1 ∧ (i + 1) % 3 = 2) ∨
      (i % 3 = 2 ∧ (i + 1) % 3 = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [p032, h1, h2] <;> decide

/-- Preimages of `x ∈ E0` are `cons a x` with `A a (x 0) = 1`. -/
lemma preimage_eq_cons {x z : ℕ → Fin 4} (hz : shift z = x) : z = cons (z 0) x := by
  rw [← hz, cons_head_shift]

theorem e0H2 : E0H2 := by
  intro x _
  have hsub : preimages E0 x ⊆ (fun a => cons a x) '' {a | A a (x 0) = 1} := by
    rintro z ⟨hz, hzx⟩
    refine ⟨z 0, ?_, (preimage_eq_cons hzx).symm⟩
    have := hz 0
    rw [show z 1 = x 0 by rw [← hzx]; rfl] at this
    exact this
  refine (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans ?_)
  have hfin : ∀ b : Fin 4, ({a : Fin 4 | A a b = 1} : Set (Fin 4)).encard ≤ 2 := by
    intro b
    have hs : ({a : Fin 4 | A a b = 1} : Set (Fin 4)) =
        ↑(Finset.univ.filter (fun a : Fin 4 => A a b = 1)) := by ext; simp
    rw [hs, Set.encard_coe_eq_coe_finsetCard]
    have hc : (Finset.univ.filter (fun a : Fin 4 => A a b = 1)).card ≤ 2 := by
      fin_cases b <;> decide
    exact_mod_cast hc
  exact hfin _

end BoyleEmb
