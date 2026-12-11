import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1_H1_R1
import Mathlib
open MeasureTheory Set Function
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped BigOperators Topology

-- Credit: @JingyuanZhao

/-!
# Refutation of the Wilson continuum-limit step R2.H1.R1.H1.R1.H2

Every Wilson family C satisfying the four local properties admits a
continuum hierarchy T : Hierarchy C with full Properties.  FALSE.

On the trivial gauge group g0 (trivial subgroup of U(1)), the trivial
family C0 (Token = PUnit, insertion = 0) satisfies all four local
properties.  But T.Properties forces
    T.Reconstructed.represents : Surjective T.project
with T.project : PUnit -> Sigma d, T.Field d.  The sigma type contains
the two distinct elements (0,0) and (1,0); PUnit is a singleton.  No
surjection exists, so no T exists.

Purely algebraic counterexample; complement of review report #245951.
-/

noncomputable section

namespace YMWilsonH2Refute

/-- If `exp((t : C) * z) = 1` for every real `t`, then `z = 0`.
    `exp z = 1` forces `z = n * 2 * pi * I`.  For `n != 0` take
    `t = 1 / (2 * n)`:  `(t : C) * z = pi * I`, and
    `exp(pi * I) = -1 != 1`, contradicting `h t`.  Hence `n = 0`, `z = 0`. -/
lemma exp_tz_one_all_t (z : ℂ)
    (h : ∀ t : ℝ, Complex.exp ((t : ℂ) * z) = 1) : z = 0 := by
  have h1 : Complex.exp z = 1 := by
    simpa [one_mul] using h 1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, z = n * (2 * Real.pi * Complex.I) :=
    Complex.exp_eq_one_iff.1 h1
  by_contra hnz
  have hnz' : n ≠ 0 := by
    intro hn0
    have hnz0 : z = 0 := by
      rw [hn0] at hn
      simpa [Int.cast_zero, mul_zero] using hn
    exact hnz hnz0
  set t := 1 / (2 * (n : ℝ)) with ht
  have hprod : (t : ℂ) * z = Real.pi * Complex.I := by
    rw [ht, hn, Complex.ext_iff]
    constructor
    · simp [Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im]
    · simp [Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im]
      ring_nf
      field_simp [Int.cast_ne_zero.2 hnz']
  have hexp : Complex.exp (Real.pi * Complex.I) = -1 := by
    rw [Complex.exp_mul_I]
    norm_num [Complex.ofReal_cos, Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]
  have hcontra : Complex.exp ((t : ℂ) * z) = -1 := by
    rw [hprod, hexp]
  have hcontra2 : Complex.exp ((t : ℂ) * z) = 1 := h t
  rw [hcontra] at hcontra2
  norm_num at hcontra2

/-- For a 1×1 complex matrix `Y`, the `(0,0)` entry of
    `NormedSpace.exp Y` equals `Complex.exp (Y 0 0)`.
    A 1×1 matrix is its diagonal, and `exp` commutes with diagonals. -/
theorem exp1x1_entry (Y : Matrix (Fin 1) (Fin 1) ℂ) :
    (NormedSpace.exp Y : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      Complex.exp (Y 0 0 : ℂ) := by
  have hdiag : Y = Matrix.diagonal (fun _ : Fin 1 => (Y 0 0 : ℂ)) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hi, hj, Matrix.diagonal_apply]
    simp
  rw [hdiag, Matrix.exp_diagonal]
  simp [Complex.exp_eq_exp_ℂ]

/-- The trivial gauge group: `n = 0`, `image` the trivial subgroup `{1}` of
    `U(1)`, Lie algebra `{0}`.  Built from explicit local pieces so that
    every type is concrete (`Fin 1`), avoiding self-reference in proofs. -/
noncomputable def g0 : GaugeGroup := by
  let img : Subgroup (UnitaryRepresentation 0) := ⊥
  let hc : IsClosed (img : Set (UnitaryRepresentation 0)) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  let la : Submodule ℝ (Matrix (Fin 1) (Fin 1) ℂ) := ⊥
  let hg : ∀ (X : Matrix (Fin 1) (Fin 1) ℂ),
      X ∈ la ↔
        ∀ t : ℝ, NormedSpace.exp (t • X) ∈
          Set.range (fun u : img => (u.1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    intro X
    constructor
    · -- Forward: X ∈ la (= ⊥) → X = 0, so exp(t•X) = 1 ∈ range(img).
      intro hX
      have hzero : X = 0 := by
        rw [← Submodule.mem_bot (R := ℝ)]
        exact hX
      intro t
      have hex : NormedSpace.exp (t • X) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        rw [hzero, smul_zero, NormedSpace.exp_zero]
      use ⟨1, Subgroup.one_mem img⟩
      simp [hex]
    · -- Backward: ∀ t, exp(t•X) ∈ range(img) = {1} → X = 0.
      intro hforall
      have hexp_entry : ∀ t : ℝ, Complex.exp ((t : ℂ) * (X 0 0 : ℂ)) = 1 := by
        intro t
        -- Step 1: exp(t•X) = 1 (as a matrix), since range(img) = {1}.
        have hmat : NormedSpace.exp (t • X) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          have hx : NormedSpace.exp (t • X) ∈
              Set.range (fun u : img => (u.1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
            hforall t
          have hrange :
              Set.range (fun u : img => (u.1 : Matrix (Fin 1) (Fin 1) ℂ)) =
                ({(1 : Matrix (Fin 1) (Fin 1) ℂ)} :
                  Set (Matrix (Fin 1) (Fin 1) ℂ)) := by
            ext m
            simp only [Set.mem_range, Set.mem_singleton_iff]
            constructor
            · rintro ⟨u, rfl⟩
              have hu : u.1 = (1 : UnitaryRepresentation 0) :=
                Subgroup.mem_bot (G := UnitaryRepresentation 0).mp u.prop
              simp [hu]
            · intro hu
              use ⟨1, Subgroup.one_mem img⟩
              simp [hu.symm]
          have hx1 : NormedSpace.exp (t • X) ∈
              ({(1 : Matrix (Fin 1) (Fin 1) ℂ)} :
                Set (Matrix (Fin 1) (Fin 1) ℂ)) :=
            by simpa [hrange] using hx
          rw [Set.mem_singleton_iff] at hx1
          exact hx1
        -- Step 2: entry (0,0) of exp(t•X) = Complex.exp((t•X) 0 0).
        have hexq : Complex.exp ((t • X) 0 0 : ℂ) =
            (NormedSpace.exp (t • X) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 :=
          (exp1x1_entry (t • X)).symm
        -- Step 3: (t•X) 0 0 = (t : C) * (X 0 0 : C).
        have hsmul : (t • X) 0 0 = (t : ℂ) * (X 0 0 : ℂ) := by
          simp [Algebra.smul_def]
        -- Step 4: entry (0,0) of the identity matrix is 1.
        have hentry :
            (NormedSpace.exp (t • X) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
              (1 : ℂ) := by
          rw [hmat]
          simp
        -- Combine.
        calc
          Complex.exp ((t : ℂ) * (X 0 0 : ℂ)) =
              Complex.exp ((t • X) 0 0 : ℂ) := by rw [← hsmul]
          _ = (NormedSpace.exp (t • X) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := hexq
          _ = 1 := by simpa using hentry
      -- z = X 0 0 = 0.
      have hzero_z : (X 0 0 : ℂ) = 0 :=
        exp_tz_one_all_t (X 0 0 : ℂ) hexp_entry
      -- X = 0: the only entry (0,0) is zero.
      exact Submodule.mem_bot (R := ℝ).mpr (by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        rw [hi, hj]
        simpa using hzero_z)
  exact ⟨0, img, hc, la, hg⟩

/-- `g0.image` is the singleton `{1}`. -/
instance g0image_Subsingleton : Subsingleton g0.image := by
  constructor
  intro a b
  have ha : a.1 = (1 : UnitaryRepresentation 0) :=
    Subgroup.mem_bot (G := UnitaryRepresentation 0).mp a.prop
  have hb : b.1 = (1 : UnitaryRepresentation 0) :=
    Subgroup.mem_bot (G := UnitaryRepresentation 0).mp b.prop
  have hab : a.1 = b.1 := by
    rw [ha, hb]
  exact Subtype.ext hab

instance g0image_CompactSpace : CompactSpace g0.image := Subsingleton.compactSpace

instance g0image_Nonempty : Nonempty g0.image :=
  ⟨⟨1, Subgroup.one_mem (⊥ : Subgroup (UnitaryRepresentation 0))⟩⟩

noncomputable def C0 : WilsonFamily g0 where
  period := fun p => ⟨p + 1, Nat.succ_pos p⟩
  denominator := fun N => ⟨N + 1, Nat.succ_pos N⟩
  periodStrict := by
    intro p q h
    exact Nat.add_lt_add_right h 1
  denominatorStrict := by
    intro N M h
    exact Nat.add_lt_add_right h 1
  beta := fun N _ => 2 * Real.log ((N + 1 : ℕ) : ℝ)
  haar := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts g0.image)
  probability := by
    refine ⟨?_⟩
    have htop : (⊤ : Set g0.image) = univ :=
      TopologicalSpace.PositiveCompacts.coe_top
    rw [htop.symm]
    exact Measure.haarMeasure_self
  invariantHaar :=
    Measure.isHaarMeasure_haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts g0.image)
  Token := PUnit
  insertion := fun _ _ _ _ _ => 0

/-- The four local Wilson properties hold for `C0`. -/
theorem C0_fourProps :
    (∃ (β₀ M_rem : ℝ) (R_rem : ℕ → ℕ → ℝ),
      0 < β₀ ∧ 0 ≤ M_rem ∧
      (∀ N p, C0.beta N p =
        2 * β₀ * Real.log ((C0.denominator N).val : ℝ) + R_rem N p) ∧
      (∀ N p, |R_rem N p| ≤ M_rem)) ∧
    (∀ N p v x, Continuous (C0.insertion N p v x)) ∧
    (∀ N p v x (t : Site (C0.period p * C0.denominator N) -> g0.image) (U),
      C0.insertion N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
        C0.insertion N p v x U) ∧
    (∀ v : C0.Token, ∃ stencil : Finset (Axis -> ℤ), ∀ N p
      (x : Site (C0.period p * C0.denominator N)),
      let sites := stencil.image fun z =>
        (fun i => (z i : ZMod (C0.period p * C0.denominator N).val)) + x
      ∀ U V, (∀ e, e.1 ∈ sites -> e.1 + Pi.single e.2 1 ∈ sites -> U e = V e) ->
        C0.insertion N p v x U = C0.insertion N p v x V) := by
  dsimp only [C0]
  constructor
  · refine ⟨(1 : ℝ), (0 : ℝ), fun _ _ => 0, ?_⟩
    constructor
    · norm_num
    · constructor
      · norm_num
      · constructor
        · intro N p
          simp
        · intro N p
          norm_num
  · constructor
    · intro N p v x
      exact continuous_const
    · constructor
      · intro N p v x t U
        rfl
      · intro v
        use ∅
        intro N p x U V _
        rfl

/-- `PUnit` cannot surject onto `Sigma d, T.Field d`.
    The sigma type contains at least two distinct elements.
    Each T.Field d is a NormedAddCommGroup, hence has a zero element.
    Since 0 and 1 are distinct, the two elements are distinct.
    But PUnit is a singleton (Subsingleton). -/
theorem punit_cannot_surject (T : Hierarchy C0)
    (hrep : Surjective T.project) : False := by
  let a := (⟨0, (0 : T.Field 0)⟩ : Σ d, T.Field d)
  let b := (⟨1, (0 : T.Field 1)⟩ : Σ d, T.Field d)
  have h0 : ∃ v : PUnit, T.project v = a := hrep a
  have h1 : ∃ v : PUnit, T.project v = b := hrep b
  obtain ⟨v0, hv0⟩ := h0
  obtain ⟨v1, hv1⟩ := h1
  have heq : v0 = v1 := Subsingleton.elim v0 v1
  have hab : a = b := by
    calc
      a = T.project v0 := hv0.symm
      _ = T.project v1 := congr_arg T.project heq
      _ = b := hv1
  have hne : a ≠ b := by
    intro hnn
    have h01 : (0 : ℕ) = 1 := by
      calc
        0 = a.1 := by rfl
        _ = b.1 := congr_arg Sigma.fst hnn
        _ = 1 := by rfl
    omega
  exact hne hab

/-- The Wilson continuum-limit step H2 is false.
    Take the trivial gauge group g0 and the trivial Wilson family C0.
    C0 satisfies all four local properties (C0_fourProps).
    But no T : Hierarchy C0 can satisfy T.Properties,
    because Properties.reconstruction.represents
    requires Surjective T.project : PUnit -> Sigma d, T.Field d,
    which is impossible (punit_cannot_surject). -/
theorem not_H2 :
    ¬ OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1_H1_R1.H2 := by
  intro h
  have hinst := h g0 C0 C0_fourProps
  obtain ⟨order, hord, T, hprop, hcurv, hstr⟩ := hinst
  have hrep : Surjective T.project := hprop.reconstruction.represents
  exact punit_cannot_surject T hrep

end YMWilsonH2Refute

open YMWilsonH2Refute

theorem OMA.disproof :
    ¬ (OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1_H1_R1.H2) :=
  not_H2

end
