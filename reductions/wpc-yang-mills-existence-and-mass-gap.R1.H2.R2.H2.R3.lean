import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2 of wpc-yang-mills-existence-and-mass-gap
-- Credit: @JingyuanZhao

/-!
# Wightman-Reconstruction / Field-Content / Mass-Gap Split of
# wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2

The reduced open leaf `R2.H2` asks, *given* a regular Wilson family `C`, to
build a continuum `Hierarchy T` with all of:

- `T.Properties order` (Wilson convergence, full Wightman reconstruction,
  operator-product expansion, and the non-free short-distance `TraceTest`),
- `HasCurvatureFieldContent T` (local gauge-invariant curvature-polynomial
  field content),
- `HasTranslationStressTensor T` (a local stress tensor generating
  translations by its Ward identity),
- a discrete positive finite spectral mass gap.

This reduction separates those four conjuncts along the three genuinely
open pillars of the Yang-Mills problem, and proves that the three smaller
leaves reassemble `R2.H2` by pure composition:

- **`H1` (reconstruction leaf).** From the existence of some regular Wilson
  family, obtain `∃ C` regular, a strict-monotone order, and a `Hierarchy T`
  with `T.Properties order` (Wilson convergence, Wightman reconstruction,
  OPE, and the non-free `TraceTest`).

- **`H2` (field-content leaf).** On top of a `T` already satisfying
  `T.Properties order`, add `HasCurvatureFieldContent T` and
  `HasTranslationStressTensor T`.

- **`H3` (mass-gap leaf).** On top of a `T` with `Properties`, curvature
  content, and the translation stress tensor, add the discrete positive
  finite mass-gap condition.

The theorem `main` is provable by the kernel: it is a composition of the
three leaves into `R2.H2`, with no `sorry`. The three leaves `H1`/`H2`/`H3`
are left open, matching the genuinely open content of the Clay problem; the
reduction merely reorganizes the frontier into three independently
attackable pillars with a fixed dependency order.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R3

/-- The target reassembled by `main`, restated for readability: a regular
    Wilson family together with an order and a `Hierarchy` carrying all four
    conjuncts. -/
abbrev FullHierarchyTarget (g : GaugeGroup) : Prop :=
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      ∃ k m : ℕ,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

/-- Reconstruction leaf: from a regular Wilson family, build a `Hierarchy`
    satisfying `T.Properties order` (Wilson convergence, Wightman
    reconstruction, OPE, and the non-free `TraceTest`). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order

/-- Field-content leaf: on a `T` already satisfying `T.Properties order`,
    add the curvature-field content and the translation stress tensor. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C, T.Properties order) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T

/-- Mass-gap leaf: on a `T` with `Properties`, curvature content, and the
    translation stress tensor, add the discrete positive finite mass gap. -/
def H3 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T) →
    FullHierarchyTarget g

/-- The three leaves reassemble the reduced open leaf `R2.H2` by pure
    composition. Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → H3 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H2 := by
  intro h1 h2 h3 g hn hg hreg
  have A1 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, T.Properties order :=
    h1 g hn hg hreg
  have A2 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
          HasTranslationStressTensor T :=
    h2 g hn hg A1
  -- `h3 g hn hg A2` is exactly `FullHierarchyTarget g`, which is definitionally
  -- the target of `R2.H2` after the premise `hreg` is discharged.
  exact h3 g hn hg A2

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R3
