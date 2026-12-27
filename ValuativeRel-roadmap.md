# Road map: use more `ValuativeRel`

## Background

The valuation theory typically starts with a `Valuation` on a `Ring`, then talk about the induced topology on the ring, which is what `Valued` does. However, this approach has drawback: each `Valuation` carries its own value group `Γ₀`, and is neither necessarily surjective, nor necessarily canonical. Different `Valuation` can induce the same topology.

To mitigate the problem, Mathlib introduced `ValuativeRel` and `IsValuativeTopology`. `ValuativeRel` is exactly `Valuation` mod equivalence, and `IsValuativeTopology` is a predicate that says the topology is induced by the `ValuativeRel`. `ValuativeRel` no longer carries the value group, and all related theory in principal can be stated without the value group, either.

The migration to `ValuativeRel` is halfway done:
 - Basic theory of `ValuativeRel` has set up
 - A lot of theory still goes through `ValuativeRel.valuation`, which unnecessarily creates a valuation. This includes the definition of `IsValuativeTopology`, which can be redefined to remove valuation.
 - `IsValuativeTopology` is widely used to avoid the `Valued` problem, but `Valued` is not fully deprecated yet.

This roadmap aims continue and complete the migration to `ValuativeRel`. The overall goals are
 - Enrich the theory of `ValuativeRel` so it is at least as easy to use as `Valuation`.
 - Make `ValuativeRel` the main object underlying the definition of topology, as well as other objects such as residue field.
 - Remove `Valuation` from theory that don't need them. `Valuation` is only needed when a specific value group is of interest.
 - Get rid of `Valued`.

## Migrate `IsValuativeTopology`

The current definition of `IsValuativeTopology` uses `ValuativeRel.valuation`, but it is equivalent to the following `Valuation`-less definition
```lean
variable (R : Type*) [Ring R] [ValuativeRel R] [TopologicalSpace R]
example : IsValuativeTopology R ↔ ∀ {s : Set R} {x : R},
  s ∈ 𝓝 x ↔ ∃ (a b : posSubmonoid R), {z | (z - x) * a <ᵥ b} ⊆ s := sorry
```
At the beginning, we can introduce this characterization only as lemma, and change the definition later.

There are many other lemma in `Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology` that can be stated without `Valuation`. For example, the following existing lemma
```lean
variable [IsValuativeTopology R]

-- (we will still keep this lemma after refactoring)
theorem Valuation.isClopen_ball {Γ₀ : Type u_3} [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation R Γ₀} [v.Compatible] (r : (↑v).ValueGroup₀) :
  IsClopen {x : R | v.restrict x < r} := sorry
```
can be equivalently stated without valuation:
```lean
theorem isClopen_mul_vlt (a b : R) : IsClopen {x | x * a <ᵥ b} := sorry
```
(note that because we only assume `Ring R` and division is not available, here we allow parameter `a` and `b` on boths sides of `<ᵥ` to get all possible balls)

## `ValuativeRel.integer` (`𝒪[K]`), `ValuativeRel.valuationSubring`, `𝓂[K]` and `𝓀[K]`
`Valuation.integer` and `Valuation.valuationSubring` can be cleanly redefined in terms of `ValuativeRel` without using a valuation. In fact, we can proof the stronger result that the type of `ValuativeRel` and the type of `ValuationSubring` on a field are equivalent. The maximal ideal `𝓂[K]` and the residule field `𝓀[K]` are currently notation already defined on `ValuativeRel`, but they go through `ValuativeRel.valuation`. With the new definition, they can be redefined.

To make the refactoring easier, there will be a period of time we need to keep both notation active. The new definition will temporarily use `𝒪'[K]`, `𝓂'[K]`, `𝓀'[K]`

Confusingly, there are another set of notations `𝒪[K]`, `𝓂[K]` and `𝓀[K]` coming from `Valued`. These are also in the scope of migration.

## What to do with `Valuation.extension`?

I intend to keep `Valuation.extension` and its usage, because it does state an important fact about the value group itself: the completion preserves the value group. The definition of `UniformSpace.Completion.valuativeRel := ValuativeRel.ofValuation (ValuativeRel.valuation K).extension` can be also kept.

## Refactor impacted downstream

With the new definitions and notations, the following downstream files need to be refactored
 - `Mathlib.Topology.Algebra.Valued.LocallyCompact`: Main theory here is stated for `Valued`. needs new file `Mathlib.Topology.Algebra.ValuativeRel.LocallyCompact` to develop corresponding theory for `ValuativeRel`. This is needed for the next file.
 - `Mathlib.NumberTheory.LocalField.Basic`: re-prove `CompleteSpace 𝒪[K]`
 - `Mathlib.NumberTheory.Padics.WithVal`: re-prove `𝒪[(Rat.padicValuation p).Completion] ≃+* ℤ_[p]`

(This list is incomplete)

## Getting rid of `Valued`

The following file needs to be hugely refactored
 - `Mathlib/RingTheory/DedekindDomain/AdicValuation/Completion.lean`
 - `Mathlib/RingTheory/LaurentSeries.lean`
 - `Mathlib/FieldTheory/RatFunc/Valuation.lean`
 - `Mathlib/NumberTheory/Padics/Complex.lean`
 - `Mathlib/FieldTheory/RatFunc/AsPolynomial.lean`
