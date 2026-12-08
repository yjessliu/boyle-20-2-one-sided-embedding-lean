import BoyleEmb.Basic

/-!
# Sanity checks on the definitions in `Statement.lean`

* `Embeds` is satisfiable: the full 2-shift embeds in itself.
* A conjugacy of a subshift `S` onto a subshift `Y` of the full `N`-shift (a homeomorphism
  `S ≃ₜ Y` commuting with the shifts) gives `Embeds S N`; so `¬ Embeds E0 2` covers "`E0` is
  isomorphic to a subshift of the full 2-shift".
* The entropy of the full 2-shift is `log 2` (so `entropy` is not a junk value).
-/

namespace BoyleEmb

example : Embeds (fullShift 2) 2 :=
  ⟨id, continuousOn_id, Set.injOn_id _, fun _ _ => rfl⟩

theorem embeds_of_conj {α : Type*} [TopologicalSpace α] {S : Set (ℕ → α)} {N : ℕ}
    (hN : 0 < N) (Y : Set (ℕ → Fin N)) (h : S ≃ₜ Y)
    (hS : ∀ x ∈ S, shift x ∈ S)
    (hcomm : ∀ x : S, (h ⟨shift x.1, hS x.1 x.2⟩ : ℕ → Fin N) = shift (h x : ℕ → Fin N)) :
    Embeds S N := by
  classical
  let φ : (ℕ → α) → (ℕ → Fin N) := fun x => if hx : x ∈ S then (h ⟨x, hx⟩ : ℕ → Fin N) else fun _ => ⟨0, hN⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict φ = fun x : S => (h x : ℕ → Fin N) := by
      funext x; simp [φ, Set.domRestrict, x.2]
    rw [this]
    exact continuous_subtypeVal.comp h.continuous
  · intro x hx y hy hxy
    simp only [φ, hx, hy, dite_true] at hxy
    have := h.injective (Subtype.ext hxy)
    simpa using this
  · intro x hx
    simp only [φ, hx, hS x hx, dite_true]
    exact hcomm ⟨x, hx⟩

theorem entropy_fullShift_two : entropy (fullShift 2) = Real.log 2 := by
  have hw : ∀ n, (words (fullShift 2) n).ncard = 2 ^ n := by
    intro n
    have : words (fullShift 2) n = Set.univ := by
      ext w
      refine ⟨fun _ => trivial, fun _ => ⟨fun k => if hk : k < n then w ⟨k, hk⟩ else 0, trivial,
        fun i => by simp [i.isLt]⟩⟩
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  unfold entropy
  have hev : (fun n : ℕ => Real.log ((words (fullShift 2) n).ncard) / n) =ᶠ[Filter.atTop]
      fun _ => Real.log 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hw, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  rw [Filter.limsup_congr hev, Filter.limsup_const]

end BoyleEmb
