import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1
import Mathlib

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set

-- Credit: @JingyuanZhao

/-! One-loop UV scaling implies `WilsonRegularity` (step `R2.H1.R1.H2` of the
    competing QCD-coupling reduction `R2` for Yang–Mills).

    The `running` field of `WilsonRegularity` is obtained by taking
    `slope = 2 * β₀`.  From the one-loop law
    `C.beta N p = 2 * β₀ * log ((C.denominator N).val : ℝ) + R_rem N p`
    with `|R_rem N p| ≤ M_rem`, one gets
    `C.beta N p / log (mesh N)⁻¹ - 2 * β₀ = R_rem N p / log ((C.denominator N).val : ℝ)`,
    and since `denominatorStrict` makes `log ((C.denominator N).val : ℝ) → ∞`,
    the bounded remainder vanishes in the UV limit, yielding slope `2 * β₀`.
    The `continuous`, `invariant`, and `localSupport` fields are read directly
    from the hypothesis. -/

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1.H2 := by
  intro g C h
  rcases h with ⟨⟨β₀, M_rem, R_rem, hβ₀, hM, hEq, hBound⟩, hCont, hInv, hLoc⟩
  refine ⟨⟨2 * β₀, by linarith [hβ₀], ?_⟩, hCont, hInv, hLoc⟩
  intro ε hε

  -- Archimedean helper: for every real `a` there is a natural `n` with `a < n`.
  have nat_gt (a : ℝ) : ∃ n : ℕ, a < (n : ℝ) := by
    have hle : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
    use Nat.ceil a + 1
    have hcast : ((Nat.ceil a + 1 : ℕ) : ℝ) = (Nat.ceil a : ℝ) + 1 := by
      rw [Nat.cast_add]
    linarith [hle, hcast]

  -- (i) 1 + n ≤ (C.denominator n).val : denominatorStrict makes val a
  --     strictly-increasing ℕ-sequence, and each term is a positive natural.
  have hValGE : ∀ n : ℕ, 1 + n ≤ (C.denominator n).val := by
    intro n
    induction n with
    | zero =>
      have h₀ : 1 ≤ (C.denominator 0).val := NatPos.one_le (C.denominator 0)
      omega
    | succ n ih =>
      have hs : (C.denominator n).val < (C.denominator (n + 1)).val :=
        C.denominatorStrict n (n + 1) (Nat.lt_succ_self n)
      omega

  -- (ii) 0 < ((C.denominator N).val : ℝ) for all N  (PosNat ⇒ val ≥ 1).
  have hValPos (N : ℕ) : 0 < ((C.denominator N).val : ℝ) := by
    have h₁ : 1 ≤ (C.denominator N).val := NatPos.one_le (C.denominator N)
    exact Nat.cast_pos.mpr (by linarith)

  -- (iii) L N := Real.log ((C.denominator N).val : ℝ)  tends to +∞.
  set L := fun (N : ℕ) => Real.log ((C.denominator N).val : ℝ) with hLdef
  have hLTend : Tendsto L atTop atTop := by
    rw [tendsto_atTop_iff]
    intro M
    -- Pick N₀ with exp M - 1 < N₀; then for N ≥ N₀, exp M < 1 + N₀ ≤ val N,
    -- hence M = log(exp M) < log(val N) = L N.
    have hexpM : 0 < Real.exp M := Real.exp_pos M
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, Real.exp M - 1 < (N₀ : ℝ) := nat_gt (Real.exp M - 1)
    use N₀
    intro N hN
    have h1N : (1 + N₀ : ℕ) ≤ (1 + N : ℕ) := by
      have h : N₀ ≤ N := hN
      omega
    have hval : (1 + N₀ : ℕ) ≤ (C.denominator N).val := by
      have hmid : (1 + N₀ : ℕ) ≤ (1 + N : ℕ) := h1N
      have hend : (1 + N : ℕ) ≤ (C.denominator N).val := hValGE N
      exact Nat.le_trans hmid hend
    have hexpLT : Real.exp M < ((C.denominator N).val : ℝ) := by
      have hlt : Real.exp M - 1 < (N₀ : ℝ) := hN₀
      have hlt2 : Real.exp M < (N₀ : ℝ) + 1 := by linarith
      have hcast : (N₀ : ℝ) + 1 = ((1 + N₀ : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have hvalcast : ((1 + N₀ : ℕ) : ℝ) ≤ ((C.denominator N).val : ℝ) :=
        Nat.cast_le.mpr hval
      calc Real.exp M < (N₀ : ℝ) + 1 := hlt2
        _ = ((1 + N₀ : ℕ) : ℝ) := by rw [hcast]
        _ ≤ ((C.denominator N).val : ℝ) := hvalcast
    have hexpMpos : 0 < Real.exp M := hexpM
    have hvalNpos : 0 < ((C.denominator N).val : ℝ) := hValPos N
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ < Real.log ((C.denominator N).val : ℝ) := Real.log_lt_log hexpMpos hexpLT
      _ = L N := by rw [hLdef]

  -- (iv) For large N, M_rem / L N < ε  (bounded over divergent → vanishing).
  have hSmall : ∀ᶠ N in atTop, M_rem / L N < ε := by
    filter_upwards [show ∀ᶠ N in atTop, M_rem / ε < L N from by
      rw [Filter.eventually_atTop]
      have hexpM' : 0 < Real.exp (M_rem / ε) := Real.exp_pos (M_rem / ε)
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, Real.exp (M_rem / ε) - 1 < (N₀ : ℝ) :=
        nat_gt (Real.exp (M_rem / ε) - 1)
      use N₀
      intro N hN
      have h1N : (1 + N₀ : ℕ) ≤ (1 + N : ℕ) := by
        have h : N₀ ≤ N := hN
        omega
      have hval : (1 + N₀ : ℕ) ≤ (C.denominator N).val := by
        have hmid : (1 + N₀ : ℕ) ≤ (1 + N : ℕ) := h1N
        have hend : (1 + N : ℕ) ≤ (C.denominator N).val := hValGE N
        exact Nat.le_trans hmid hend
      have hexpLT : Real.exp (M_rem / ε) < ((C.denominator N).val : ℝ) := by
        have hlt : Real.exp (M_rem / ε) - 1 < (N₀ : ℝ) := hN₀
        have hlt2 : Real.exp (M_rem / ε) < (N₀ : ℝ) + 1 := by linarith
        have hcast : (N₀ : ℝ) + 1 = ((1 + N₀ : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        have hvalcast : ((1 + N₀ : ℕ) : ℝ) ≤ ((C.denominator N).val : ℝ) :=
          Nat.cast_le.mpr hval
        calc Real.exp (M_rem / ε) < (N₀ : ℝ) + 1 := hlt2
          _ = ((1 + N₀ : ℕ) : ℝ) := by rw [hcast]
          _ ≤ ((C.denominator N).val : ℝ) := hvalcast
      have hexpM'pos : 0 < Real.exp (M_rem / ε) := hexpM'
      have hvalNpos : 0 < ((C.denominator N).val : ℝ) := hValPos N
      calc M_rem / ε = Real.log (Real.exp (M_rem / ε)) := (Real.log_exp (M_rem / ε)).symm
        _ < Real.log ((C.denominator N).val : ℝ) := Real.log_lt_log hexpM'pos hexpLT
        _ = L N := by rw [hLdef]
    ] with N hLT
    by_cases hMz : M_rem = 0
    · rw [hMz]
      simp
      exact hε
    have hMpos : 0 < M_rem := by
      apply lt_of_le_of_ne
      · exact hM
      · intro h; contradiction
    have hLNpos : 0 < L N := by
      have h : 0 < M_rem / ε := div_pos hMpos hε
      linarith [h, hLT]
    rw [div_lt_iff hLNpos]
    calc M_rem = M_rem / ε * ε := by field_simp [hε.ne']
      _ < L N * ε := by
        gcongr
        · exact hLT
        · exact hε
      _ = ε * L N := by ring

  -- (v) the running field.
  filter_upwards [hSmall] with N hSmall
  intro p
  have hEqN : C.beta N p = 2 * β₀ * Real.log ((C.denominator N).val : ℝ) + R_rem N p :=
    hEq N p
  have hLpos : 0 < L N := by
    have hnn : 0 ≤ M_rem / ε := by
      apply div_nonneg
      · exact hM
      · exact Nat.zero_le M_rem
    by_cases hMz : M_rem = 0
    · have hlt : (0 : ℝ) < L N := by
        rw [hMz] at hLT
        simp at hLT
        exact hLT
      exact hlt
    · have hpos : 0 < M_rem := by
        apply lt_of_le_of_ne
        · exact hM
        · intro h; contradiction
      have hLTpos : 0 < L N := by linarith [hLT, hpos, hε]
      exact hLTpos
  have hLogEq : Real.log (C.mesh N)⁻¹ = L N := by
    dsimp [L, WilsonFamily.mesh]
    field_simp [hValPos N]
    ring_nf
  have hFinal : |C.beta N p / Real.log (C.mesh N)⁻¹ - 2 * β₀| < ε := by
    rw [hLogEq]
    have hDiff : C.beta N p / L N - 2 * β₀ = R_rem N p / L N := by
      rw [hEqN]
      field_simp [show L N ≠ 0 from ne_of_lt hLpos]
      ring
    rw [hDiff]
    have hAbsL : |R_rem N p / L N| ≤ M_rem / L N := by
      rw [abs_div]
      have habsL : |L N| = L N := abs_of_pos hLpos
      rw [habsL]
      apply div_le_of_nonneg_right
      · exact hBound N p
      · exact hLpos.le
    exact lt_of_le_of_lt hAbsL hSmall
  exact hFinal
