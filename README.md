# Boyle's Question 20.2: a one-sided shift that satisfies the hypotheses but does not embed in the one-sided 2-shift (Lean proof)

This repository contains a complete Lean 4 + Mathlib proof that an explicit mixing one-sided shift of finite type E0 on
four symbols satisfies the hypotheses of Boyle's Question 20.2 for N = 2 (plus Krieger's periodic-orbit condition) and
does not embed in the one-sided full 2-shift. With the question read as explained below, this answers it in the
negative.

## The question

M. Boyle, *Open problems in symbolic dynamics*, Contemp. Math. 469 (2008), §20:

> **Question 20.2.** Suppose S is a onesided subshift, T is the full onesided shift on N symbols, h(S) < h(T) = log N, and
> no point of S has more than N preimages. Must T be isomorphic to a subshift of S?

As printed, the question asks for T inside S. That cannot happen, because a subshift of S has entropy at most
h(S) < h(T). We read the question in the direction "S into T", as in Boyle's Problem 20.1 and in the paragraph after
the question ("a block code embedding S into T"). We also add Krieger's periodic-orbit condition (H3): for every n, S has at most as
many periodic orbits of least period n as T. Without (H3) the answer is no for a trivial reason: N + 1 fixed points
cannot go into the full N-shift.

**Theorem.** Let E0 be the one-sided vertex shift on the symbols 0, 1, 2, 3 with allowed transitions
0→3, 1→2, 1→3, 2→0, 2→1, 3→2. Then:
- E0 is a one-sided subshift of finite type, and it is mixing (A⁶ > 0);
- (H1) its entropy is less than log 2;
- (H2) every point of E0 has at most 2 preimages in E0;
- (H3) for every n ≥ 1, E0 has at most as many points (equivalently, orbits) of least period n as the one-sided full 2-shift;
- E0 does **not** embed in the one-sided full 2-shift. In other words, E0 is not isomorphic to any subshift of it.

So the answer to Question 20.2, read as above, is no.

## The statement

Everything the theorem depends on is in [`BoyleEmb/Statement.lean`](BoyleEmb/Statement.lean), which imports only Mathlib:

```lean
def shift {α : Type*} (x : ℕ → α) : ℕ → α := fun i => x (i + 1)

def IsSubshift {α : Type*} [TopologicalSpace α] (S : Set (ℕ → α)) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, shift x ∈ S

def fullShift (N : ℕ) : Set (ℕ → Fin N) := Set.univ

def Embeds {α : Type*} [TopologicalSpace α] (S : Set (ℕ → α)) (N : ℕ) : Prop :=
  ∃ φ : (ℕ → α) → (ℕ → Fin N),
    ContinuousOn φ S ∧ Set.InjOn φ S ∧ ∀ x ∈ S, φ (shift x) = shift (φ x)

def preimages {α : Type*} (S : Set (ℕ → α)) (x : ℕ → α) : Set (ℕ → α) :=
  {z | z ∈ S ∧ shift z = x}

def words {α : Type*} (S : Set (ℕ → α)) (n : ℕ) : Set (Fin n → α) :=
  {w | ∃ x ∈ S, ∀ i : Fin n, x i = w i}

noncomputable def entropy {α : Type*} (S : Set (ℕ → α)) : ℝ :=
  Filter.limsup (fun n : ℕ => Real.log ((words S n).ncard) / n) Filter.atTop

def leastPeriodPoints {α : Type*} (S : Set (ℕ → α)) (n : ℕ) : Set (ℕ → α) :=
  {x | x ∈ S ∧ Function.minimalPeriod shift x = n}

def A : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 0, 0, 1;
     0, 0, 1, 1;
     1, 1, 0, 0;
     0, 0, 1, 0]

def E0 : Set (ℕ → Fin 4) := {x | ∀ i, A (x i) (x (i + 1)) = 1}

def E0IsSubshift : Prop := IsSubshift E0
def E0Mixing : Prop := ∀ i j : Fin 4, 0 < (A ^ 6) i j
def E0H1 : Prop := entropy E0 < Real.log 2
def E0H2 : Prop := ∀ x ∈ E0, (preimages E0 x).encard ≤ 2
def E0H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (leastPeriodPoints E0 n).encard ≤ (leastPeriodPoints (fullShift 2) n).encard
def E0NotEmbeds : Prop := ¬ Embeds E0 2

def BoyleQ20_2Answer : Prop :=
  E0IsSubshift ∧ E0Mixing ∧ E0H1 ∧ E0H2 ∧ E0H3 ∧ E0NotEmbeds
```

The proof is `theorem boyleQ20_2Answer : BoyleQ20_2Answer` in [`BoyleEmb/Main.lean`](BoyleEmb/Main.lean).

**What the definitions say, in plain words.**
- A point of a one-sided shift is a sequence x₀ x₁ x₂ … indexed by ℕ. The alphabet is finite and discrete, and sequences
  carry the product topology. `shift` deletes the first symbol.
- `Embeds S N` says there is a map from S into the full N-shift that is continuous on S, injective on S, and commutes
  with the shift. Its image is then a subshift of the full shift. Since S is compact, the map is a conjugacy of S onto
  that image. Conversely, every conjugacy of S onto a subshift of the full N-shift is such a map: this is
  `embeds_of_conj` in [`BoyleEmb/Sanity.lean`](BoyleEmb/Sanity.lean) (stated for N ≥ 1, which covers N = 2). So `¬ Embeds E0 2` says exactly that E0 is not
  isomorphic to any subshift of the one-sided full 2-shift.
- Preimages and periodic points are counted with `Set.encard`, which gives ∞ for infinite sets. So the bounds are not
  vacuous.
- Entropy is lim sup (1/n) log #(words of length n). For a subshift the limit exists, so this is the usual topological
  entropy, and a bound on the lim sup is the strongest form of an upper bound. As a check, `Sanity.lean` proves that the
  full 2-shift has entropy exactly log 2.
- Each periodic orbit of least period n has exactly n points. So for n ≥ 1, comparing the numbers of points of least
  period n is the same as comparing the numbers |O_n| of orbits of least period n.
- Krieger's theorem speaks of a *proper* subshift. `Embeds` allows the image to be the whole full shift, so
  `¬ Embeds E0 2` is the stronger statement. Also, `¬ Embeds E0 2` already implies that E0 is nonempty, since the
  empty set embeds trivially.
- Mixing is stated as primitivity of the transition matrix: every entry of A⁶ is positive. For a vertex shift this
  is the standard equivalent of topological mixing; that equivalence is not formalised. The non-embedding proof
  does not use mixing.

**Hypotheses.** None. No published theorem is assumed, and nothing is added as an axiom.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'BoyleEmb.boyleQ20_2Answer' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BoyleEmb.e0NotEmbeds' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BoyleEmb.entropy_fullShift_two' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BoyleEmb.embeds_of_conj' depends on axioms: [propext, Classical.choice, Quot.sound]

These are only Lean's three standard axioms. There is no `sorry`, no `native_decide` and no added axiom.

## The proof in plain words

**Non-embedding.** Sort the points of E0 into three *types* by their first symbol: U (first symbol 0 or 1), 2 and 3.
Reading off the columns of A:
- a point of type U has exactly one preimage, of type 2;
- a point of type 2 has two preimages, of types U and 3;
- a point of type 3 has two preimages, both of type U.

Suppose φ embeds E0 in the 2-shift. Let P(j) be the statement: "if φ(x) and φ(x′) agree in their first j symbols,
then x and x′ have the same type."
1. *A finite window.* P(m) holds for some m. Consider the pairs (x, x′) in E0 × E0 of different types whose images
   agree in the first m symbols. These sets are closed and decrease as m grows. Their intersection is empty, because
   φ is injective. By compactness, one of them is already empty.
2. *Shrinking the window.* P(j + 1) implies P(j). Preimages in the 2-shift are 0·y and 1·y. So if the images of x and
   x′ agree in j symbols, a preimage of x and a preimage of x′ whose images start with the same symbol have images that
   agree in j + 1 symbols. Hence they have the same type. If x has two preimages, their images start with different
   symbols, so one of them is matched with any chosen preimage of x′. Going through the three pairs of distinct types
   with the list above gives a contradiction in each case.
3. *Contradiction.* Then P(0) holds, so all points of E0 have the same type. But (032)^∞ has type U and (203)^∞ has
   type 2.

**(H2) and mixing.** The column sums of A are at most 2. Mixing is a finite computation of A⁶.

**(H1) and (H3).** The vector v = (43, 109, 100, 66) satisfies A v ≤ 1.6 v entrywise. From this, the number of
paths of length n from i to j, weighted by v, grows at most like 1.6ⁿ.
- (H1): E0 has at most (436/43) · 1.6ⁿ⁻¹ words of length n, hence at most 1.9ⁿ words for n ≥ 11. So h(E0) ≤ log 1.9 < log 2.
- (H3): a point of least period n is fixed by σⁿ, so it is a closed path of length n. There are at most
  tr Aⁿ ≤ 4 · 1.6ⁿ of these. In the 2-shift there are 2ⁿ points fixed by σⁿ, and those of smaller least period
  number at most Σ_{1 ≤ d ≤ n/2} 2ᵈ. For n ≥ 8 the inequality follows from these bounds. For n ≤ 7 it is checked by
  exact computation of tr Aⁿ (kernel `decide`).

| File | Content |
|---|---|
| `Statement.lean` | definitions and the frozen claims |
| `Basic.lean` | E0 is a closed, shift-invariant set; mixing; (H2); a periodic point |
| `NotEmbeds.lean` | types, the window-shrinking step, compactness, the main theorem |
| `Paths.lean` | path counts c n i j (the recursion for (Aⁿ)ᵢⱼ; the identity with Mathlib's matrix power is neither proved nor needed, since c is used only as an upper bound on numbers of paths), the weight bound with v |
| `Entropy.lean` | word counts and (H1) |
| `Periodic.lean` | periodic points, counting in E0 and in the 2-shift, (H3) |
| `Main.lean` | the combined theorem |
| `Sanity.lean` | `Embeds` is satisfiable; conjugacies give embeddings; entropy of the 2-shift is log 2 |

## Deviations from the note

- The note bounds (H1) and (H3) using the eigenvalues of A (spectral radius ρ ≈ 1.5214). The Lean proof uses an
  explicit vector v with A v ≤ 1.6 v instead, together with exact computation for n ≤ 7. It does not compute the
  entropy exactly; it proves only h(E0) ≤ log 1.9 < log 2.
- The note works with the inverse map φ⁻¹ on the image and its uniform continuity. The Lean proof gets the same finite
  window directly, from a compactness argument on E0 × E0. The mathematics is the same.
- (H3) is stated with point counts instead of orbit counts. As explained above, the two are equivalent.

## What is not formalised

- The reading of the question: the direction S into T, and the added hypothesis (H3). These are interpretations of
  Boyle's text, explained in the note; they are not mathematical claims. E0 satisfies all hypotheses of every reading
  with the direction S into T (with or without (H3), subshift or proper subshift), so the theorem answers each of
  them. Without (H3) the answer is already no for a trivial reason.
- The general necessary condition in the note (the relation R∞ on the vertices of a graph: if a one-sided edge shift
  embeds in the full N-shift, then R∞ = V × V). Only the example E0 is formalised.
- The exact table of orbit counts and the exact value of the entropy.

## Credits and context

The example E0 and the non-embedding proof are from the note "A mixing one-sided shift of finite type on four symbols
that satisfies the hypotheses of Boyle's Question 20.2 but does not embed in the one-sided 2-shift" (December 2026).
Proved by Claude agents (in a human-designed research program); this repository formalizes the main result. The
formalization checks the statement above (E0 satisfies the hypotheses and does not embed); it does not check
the note's other results, and it is not itself a claim of novelty. To our knowledge no answer to
Question 20.2 has appeared in print, but the literature search (AI-run) did not cover every source.

## Use of generative AI

The example and its proof were found by AI agents (Anthropic Claude models, run in Claude Code) in December 2026. They
were checked by AI referee passes; the referees were given the example and the claim. This Lean formalization was written by an AI agent on 7 December 2026.
Literature searches were also AI-run. The author directed the research and is responsible for the content. Trust in the
theorem rests on the Lean check above, which anyone can rerun.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
