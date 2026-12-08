import Mathlib

/-!
# Statement: Boyle, "Open problems in symbolic dynamics" (2008), Question 20.2

> Suppose `S` is a onesided subshift, `T` is the full onesided shift on `N` symbols,
> `h(S) < h(T) = log N`, and no point of `S` has more than `N` preimages.
> Must [`S` be isomorphic to a subshift of `T`]?

(Read in the direction `S` into `T`, as in Boyle's Problem 20.1 and the paragraph after the question.)
We also add Krieger's periodic-orbit condition (H3): `S` has at most as many periodic orbits of each
least period `n` as the full shift.  Without it the answer is trivially no.

We state the NEGATIVE answer for `N = 2` with an explicit one-sided vertex shift `E0` on the four
symbols `0, 1, 2, 3`: `E0` is a mixing one-sided subshift of finite type satisfying (H1)–(H3), and
it does not embed in the one-sided full 2-shift.

Points of one-sided shifts are sequences `ℕ → α` with the product topology (`α` finite, discrete).
All definitions are meant to be read by a reviewer.
-/

namespace BoyleEmb

/-! ## General definitions -/

/-- The (left) shift `(σ x)ᵢ = xᵢ₊₁` on one-sided sequences. -/
def shift {α : Type*} (x : ℕ → α) : ℕ → α := fun i => x (i + 1)

/-- A one-sided subshift: a closed, shift-invariant set of sequences. -/
def IsSubshift {α : Type*} [TopologicalSpace α] (S : Set (ℕ → α)) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, shift x ∈ S

/-- The one-sided full shift on `N` symbols `{0, …, N-1}`. -/
def fullShift (N : ℕ) : Set (ℕ → Fin N) := Set.univ

/-- `S` embeds in the one-sided full `N`-shift: there is a map `φ` that is continuous on `S`,
injective on `S` and commutes with the shift on `S`.  (Its image is then a subshift of the full
shift and `φ` is a conjugacy of `S` onto it, since `S` is compact; conversely every conjugacy of `S`
onto a subshift of the full shift is such a map — see `Sanity.lean`.) -/
def Embeds {α : Type*} [TopologicalSpace α] (S : Set (ℕ → α)) (N : ℕ) : Prop :=
  ∃ φ : (ℕ → α) → (ℕ → Fin N),
    ContinuousOn φ S ∧ Set.InjOn φ S ∧ ∀ x ∈ S, φ (shift x) = shift (φ x)

/-- The preimages of `x` in `S`: the points `z ∈ S` with `σ z = x`. -/
def preimages {α : Type*} (S : Set (ℕ → α)) (x : ℕ → α) : Set (ℕ → α) :=
  {z | z ∈ S ∧ shift z = x}

/-- The words of length `n` occurring in `S` (as initial segments of points of `S`; for a
shift-invariant `S` these are all words occurring anywhere). -/
def words {α : Type*} (S : Set (ℕ → α)) (n : ℕ) : Set (Fin n → α) :=
  {w | ∃ x ∈ S, ∀ i : Fin n, x i = w i}

/-- Topological entropy `h(S) = limsup_n (1/n) log #(words of length n)`.  (For a subshift the
limit exists, by subadditivity, so this is the usual entropy.  Over a finite alphabet `α` the
sequence lies between `0` and `log |α|`, so the `limsup` is a genuine one.) -/
noncomputable def entropy {α : Type*} (S : Set (ℕ → α)) : ℝ :=
  Filter.limsup (fun n : ℕ => Real.log ((words S n).ncard) / n) Filter.atTop

/-- The points of `S` of least period `n` under the shift.  Each periodic orbit of least period `n`
consists of exactly `n` such points, so for `n ≥ 1` comparing these point counts is the same as
comparing the numbers `|O_n|` of periodic orbits of least period `n`. -/
def leastPeriodPoints {α : Type*} (S : Set (ℕ → α)) (n : ℕ) : Set (ℕ → α) :=
  {x | x ∈ S ∧ Function.minimalPeriod shift x = n}

/-! ## The example `E0` -/

/-- The transition matrix of `E0` (rows = from):
allowed transitions `0→3, 1→2, 1→3, 2→0, 2→1, 3→2`. -/
def A : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 0, 0, 1;
     0, 0, 1, 1;
     1, 1, 0, 0;
     0, 0, 1, 0]

/-- The one-sided vertex shift `E0 = X_A⁺`: sequences following allowed transitions. -/
def E0 : Set (ℕ → Fin 4) := {x | ∀ i, A (x i) (x (i + 1)) = 1}

/-! ## The claims -/

/-- `E0` is a one-sided subshift. -/
def E0IsSubshift : Prop := IsSubshift E0

/-- `E0` is mixing: its transition matrix is primitive (`A⁶` has all entries positive). -/
def E0Mixing : Prop := ∀ i j : Fin 4, 0 < (A ^ 6) i j

/-- (H1) `h(E0) < log 2`. -/
def E0H1 : Prop := entropy E0 < Real.log 2

/-- (H2) Every point of `E0` has at most `2` preimages in `E0`. -/
def E0H2 : Prop := ∀ x ∈ E0, (preimages E0 x).encard ≤ 2

/-- (H3) For every `n ≥ 1`, `E0` has at most as many points (equivalently, orbits) of least
period `n` as the full 2-shift. -/
def E0H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (leastPeriodPoints E0 n).encard ≤ (leastPeriodPoints (fullShift 2) n).encard

/-- **Main theorem.** `E0` does not embed in the one-sided full 2-shift. -/
def E0NotEmbeds : Prop := ¬ Embeds E0 2

/-- **Negative answer to Boyle's Question 20.2 (with (H3) added), for `N = 2`.** -/
def BoyleQ20_2Answer : Prop :=
  E0IsSubshift ∧ E0Mixing ∧ E0H1 ∧ E0H2 ∧ E0H3 ∧ E0NotEmbeds

end BoyleEmb
