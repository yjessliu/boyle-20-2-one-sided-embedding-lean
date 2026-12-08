import BoyleEmb.Basic

/-!
# Main theorem: `E0` does not embed in the one-sided full 2-shift

Types: `U` (first symbol `0` or `1`), `2`, `3`, encoded by `typ : Fin 4 → Fin 3`.
Preimage types: a point of type `U` has one preimage, of type `2`; type `2` has two preimages, of
types `U` and `3`; type `3` has two preimages, both of type `U`.

`P φ j`: whenever the images of `x, x' ∈ E0` agree in coordinates `< j`, `x` and `x'` have the same
type.  By compactness `P φ m` holds for some `m`; we show `P φ (j+1) → P φ j`; and `P φ 0` is false.
-/

namespace BoyleEmb

/-- The type of a symbol: `0, 1 ↦ U = 0`, `2 ↦ 1`, `3 ↦ 2`. -/
def typ : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2

variable (φ : (ℕ → Fin 4) → (ℕ → Fin 2))

/-- The type of a point of `E0` is determined by the first `j` symbols of its image. -/
def P (j : ℕ) : Prop :=
  ∀ x ∈ E0, ∀ x' ∈ E0, (∀ i < j, φ x i = φ x' i) → typ (x 0) = typ (x' 0)

variable {φ}

lemma phi_cons (hφ : ∀ x ∈ E0, φ (shift x) = shift (φ x)) {a : Fin 4} {x : ℕ → Fin 4}
    (hax : cons a x ∈ E0) : φ (cons a x) = cons (φ (cons a x) 0) (φ x) := by
  conv_lhs => rw [← cons_head_shift (φ (cons a x))]
  rw [← hφ _ hax, shift_cons]

/-- Descent lemma.  Let the images of `x, x'` agree below `j`; let `x` have two distinct
preimages `cons a₁ x`, `cons a₂ x`, and `x'` a preimage `cons b x'`.  If `P (j+1)`, then
`typ b = typ a₁` or `typ b = typ a₂`. -/
lemma descent (hinj : Set.InjOn φ E0) (hφ : ∀ x ∈ E0, φ (shift x) = shift (φ x)) {j : ℕ}
    (hP : P φ (j + 1)) {x x' : ℕ → Fin 4} (hagree : ∀ i < j, φ x i = φ x' i)
    {a₁ a₂ b : Fin 4} (h12 : a₁ ≠ a₂) (h1 : cons a₁ x ∈ E0) (h2 : cons a₂ x ∈ E0)
    (hb : cons b x' ∈ E0) : typ a₁ = typ b ∨ typ a₂ = typ b := by
  have e1 := phi_cons hφ h1
  have e2 := phi_cons hφ h2
  have eb := phi_cons hφ hb
  -- the two preimages of `x` have different first image symbols
  have hne : φ (cons a₁ x) 0 ≠ φ (cons a₂ x) 0 := by
    intro h
    have : φ (cons a₁ x) = φ (cons a₂ x) := by rw [e1, e2, h]
    have := congrFun (hinj h1 h2 this) 0
    exact h12 (by simpa using this)
  -- so one of them matches the first image symbol of `cons b x'`
  have key : ∀ a, cons a x ∈ E0 → φ (cons a x) 0 = φ (cons b x') 0 → typ a = typ b := by
    intro a ha h0
    have ea := phi_cons hφ ha
    have := hP _ ha _ hb (by
      intro i hi
      cases i with
      | zero => exact h0
      | succ i => rw [ea, eb]; exact hagree i (by omega))
    simpa using this
  have : φ (cons a₁ x) 0 = φ (cons b x') 0 ∨ φ (cons a₂ x) 0 = φ (cons b x') 0 := by
    generalize φ (cons a₁ x) 0 = u at hne ⊢
    generalize φ (cons a₂ x) 0 = v at hne ⊢
    generalize φ (cons b x') 0 = w
    have hu := u.isLt; have hv := v.isLt; have hw := w.isLt
    rw [Ne, Fin.ext_iff] at hne
    rw [Fin.ext_iff, Fin.ext_iff]
    omega
  rcases this with h | h
  · exact Or.inl (key _ h1 h)
  · exact Or.inr (key _ h2 h)

/-- One step of window shrinking. -/
lemma P_step (hinj : Set.InjOn φ E0) (hφ : ∀ x ∈ E0, φ (shift x) = shift (φ x)) {j : ℕ}
    (hP : P φ (j + 1)) : P φ j := by
  -- one-sided version: if `x` has two preimages and `x'` is any point, types agree
  have side : ∀ x ∈ E0, ∀ x' ∈ E0, (∀ i < j, φ x i = φ x' i) → x 0 = 2 ∨ x 0 = 3 →
      typ (x 0) = typ (x' 0) := by
    intro x hx x' hx' hag h23
    -- In-neighbours: of 0,1: {2}; of 2: {1,3}; of 3: {0,1}.
    have pre : ∀ y ∈ E0, ∀ a : Fin 4, A a (y 0) = 1 → cons a y ∈ E0 := fun y hy a ha =>
      E0_cons hy ha
    rcases h23 with h | h
    · -- x has type 2, preimages 1 and 3 (types U, 3)
      have d : ∀ b, cons b x' ∈ E0 → typ 1 = typ b ∨ typ 3 = typ b := fun b hb =>
        descent hinj hφ hP hag (a₁ := 1) (a₂ := 3) (by decide)
          (pre x hx 1 (by rw [h]; decide)) (pre x hx 3 (by rw [h]; decide)) hb
      -- x' : choose a preimage
      have hx'0 := x' 0
      rcases (by omega : (x' 0).val = 0 ∨ (x' 0).val = 1 ∨ (x' 0).val = 2 ∨ (x' 0).val = 3)
        with k | k | k | k
      · have e : x' 0 = 0 := Fin.ext k
        have := d _ (pre x' hx' 2 (by rw [e]; decide)); simp [typ] at this
      · have e : x' 0 = 1 := Fin.ext k
        have := d _ (pre x' hx' 2 (by rw [e]; decide)); simp [typ] at this
      · have e : x' 0 = 2 := Fin.ext k
        rw [h, e]
      · -- x' of type 3: its preimages 0, 1 have type U; use the symmetric argument
        have e : x' 0 = 3 := Fin.ext k
        have d' := descent hinj hφ hP (fun i hi => (hag i hi).symm) (a₁ := 0) (a₂ := 1)
          (by decide) (pre x' hx' 0 (by rw [e]; decide)) (pre x' hx' 1 (by rw [e]; decide))
          (b := 3) (pre x hx 3 (by rw [h]; decide))
        simp [typ] at d'
    · -- x has type 3, preimages 0 and 1 (both type U)
      have d : ∀ b, cons b x' ∈ E0 → typ 0 = typ b ∨ typ 1 = typ b := fun b hb =>
        descent hinj hφ hP hag (a₁ := 0) (a₂ := 1) (by decide)
          (pre x hx 0 (by rw [h]; decide)) (pre x hx 1 (by rw [h]; decide)) hb
      rcases (by omega : (x' 0).val = 0 ∨ (x' 0).val = 1 ∨ (x' 0).val = 2 ∨ (x' 0).val = 3)
        with k | k | k | k
      · have e : x' 0 = 0 := Fin.ext k
        have := d _ (pre x' hx' 2 (by rw [e]; decide)); simp [typ] at this
      · have e : x' 0 = 1 := Fin.ext k
        have := d _ (pre x' hx' 2 (by rw [e]; decide)); simp [typ] at this
      · have e : x' 0 = 2 := Fin.ext k
        have := d _ (pre x' hx' 3 (by rw [e]; decide)); simp [typ] at this
      · have e : x' 0 = 3 := Fin.ext k
        rw [h, e]
  intro x hx x' hx' hag
  rcases (by omega : (x 0).val ≤ 1 ∨ (x 0).val = 2 ∨ (x 0).val = 3) with k | k | k
  · rcases (by omega : (x' 0).val ≤ 1 ∨ (x' 0).val = 2 ∨ (x' 0).val = 3) with k' | k' | k'
    · have e : x 0 = 0 ∨ x 0 = 1 := by omega
      have e' : x' 0 = 0 ∨ x' 0 = 1 := by omega
      rcases e with e | e <;> rcases e' with e' | e' <;> rw [e, e'] <;> rfl
    · exact (side x' hx' x hx (fun i hi => (hag i hi).symm) (Or.inl (Fin.ext k'))).symm
    · exact (side x' hx' x hx (fun i hi => (hag i hi).symm) (Or.inr (Fin.ext k'))).symm
  · exact side x hx x' hx' hag (Or.inl (Fin.ext k))
  · exact side x hx x' hx' hag (Or.inr (Fin.ext k))

/-- Compactness gives a finite window. -/
lemma exists_P (hcont : ContinuousOn φ E0) (hinj : Set.InjOn φ E0) : ∃ m, P φ m := by
  set K : Set ((ℕ → Fin 4) × (ℕ → Fin 4)) :=
    {p | p.1 ∈ E0 ∧ p.2 ∈ E0 ∧ typ (p.1 0) ≠ typ (p.2 0)} with hK
  have hKsub : K ⊆ E0 ×ˢ E0 := fun p hp => ⟨hp.1, hp.2.1⟩
  have hKc : IsClosed K := by
    have : K = (E0 ×ˢ E0) ∩ (fun p : (ℕ → Fin 4) × (ℕ → Fin 4) => (p.1 0, p.2 0)) ⁻¹'
        {q | typ q.1 ≠ typ q.2} := by
      ext p; simp [K, and_assoc]
    rw [this]
    exact (isClosed_E0.prod isClosed_E0).inter ((isClosed_discrete _).preimage (by fun_prop))
  have hKcpt : IsCompact K := hKc.isCompact
  let g : (ℕ → Fin 4) × (ℕ → Fin 4) → (ℕ → Fin 2) × (ℕ → Fin 2) := fun p => (φ p.1, φ p.2)
  have hg : ContinuousOn g K := by
    have h1 : ContinuousOn (fun p : (ℕ → Fin 4) × (ℕ → Fin 4) => φ p.1) (E0 ×ˢ E0) :=
      hcont.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : (ℕ → Fin 4) × (ℕ → Fin 4) => φ p.2) (E0 ×ˢ E0) :=
      hcont.comp continuous_snd.continuousOn (fun p hp => hp.2)
    exact (h1.prodMk h2).mono hKsub
  let T : ℕ → Set ((ℕ → Fin 2) × (ℕ → Fin 2)) := fun m => {q | ∀ i < m, q.1 i = q.2 i}
  have hT : ∀ m, IsClosed (T m) := by
    intro m
    have : T m = ⋂ i ∈ Set.Iio m, {q : (ℕ → Fin 2) × (ℕ → Fin 2) | q.1 i = q.2 i} := by
      ext q; simp [T]
    rw [this]
    exact isClosed_biInter fun i _ => isClosed_eq (by fun_prop) (by fun_prop)
  let F : ℕ → Set ((ℕ → Fin 4) × (ℕ → Fin 4)) := fun m => K ∩ g ⁻¹' T m
  have hF : ∀ m, IsClosed (F m) := fun m => hg.preimage_isClosed_of_isClosed hKc (hT m)
  have hFanti : Antitone F := by
    intro m n hmn p hp
    exact ⟨hp.1, fun i hi => hp.2 i (lt_of_lt_of_le hi hmn)⟩
  have hempty : K ∩ ⋂ m, F m = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpK hall
    have heq : φ p.1 = φ p.2 := funext fun i => (hall (i + 1)).2 i (Nat.lt_succ_self i)
    have := hinj hpK.1 hpK.2.1 heq
    exact hpK.2.2 (by rw [this])
  obtain ⟨m, hm⟩ := hKcpt.elim_directed_family_closed F hF
    (Set.disjoint_iff_inter_eq_empty.mpr hempty) hFanti.directed_ge
  refine ⟨m, fun x hx x' hx' hag => ?_⟩
  by_contra hne
  have hmem : ((x, x') : (ℕ → Fin 4) × (ℕ → Fin 4)) ∈ K := ⟨hx, hx', hne⟩
  exact Set.disjoint_left.mp hm hmem ⟨hmem, hag⟩

lemma P_zero_of (hinj : Set.InjOn φ E0) (hφ : ∀ x ∈ E0, φ (shift x) = shift (φ x)) :
    ∀ m, P φ m → P φ 0 := by
  intro m
  induction m with
  | zero => exact id
  | succ m ih => exact fun h => ih (P_step hinj hφ h)

theorem e0NotEmbeds : E0NotEmbeds := by
  rintro ⟨φ, hcont, hinj, hφ⟩
  obtain ⟨m, hm⟩ := exists_P hcont hinj
  have h0 := P_zero_of hinj hφ m hm
  have hq : shift (shift p032) ∈ E0 := E0_shift (E0_shift p032_mem)
  have := h0 _ p032_mem _ hq (fun i hi => absurd hi (Nat.not_lt_zero i))
  revert this
  decide

end BoyleEmb
