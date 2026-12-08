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
    with `|R_rem N p| ≤ M_rem`, and since `denominatorStrict` makes
    `log ((C.denominator N).val : ℝ) → ∞`, the bounded remainder vanishes
    in the UV limit, giving the asymptotic-freedom slope `2 * β₀`.
    The `continuous`, `invariant`, and `localSupport` fields are read
    directly from the hypothesis. -/

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1.H2 := by
  intro g C h
  rcases h with ⟨hA, hCont, hInv, hLoc⟩
  rcases hA with ⟨β₀, M_rem, R_rem, hh⟩
  rcases hh with ⟨hβ₀, hM, hEq, hBound⟩
  -- WilsonRegularity C = ⟨running, continuous, invariant, localSupport⟩
  -- running = ∃ slope, 0 < slope ∧ (∀ ε > 0, ∀ᶠ N, ∀ p, |…| < ε)
  refine ⟨⟨2 * β₀, ⟨by linarith [hβ₀], ?_⟩⟩, hCont, hInv, hLoc⟩
  intro ε hε
  -- L N := Real.log ((C.denominator N).val : ℝ)
  set L := fun (N : ℕ) => Real.log ((C.denominator N).val : ℝ) with hLdef
  -- 0 < ((C.denominator N).val : ℝ) for all N (each denominator is a positive natural)
  have hValPos (N : ℕ) : 0 < ((C.denominator N).val : ℝ) :=
    Nat.cast_pos.mpr (PNat.pos (C.denominator N))
  -- 1 + n ≤ (C.denominator n).val : denominatorStrict makes val a strictly
  -- increasing ℕ-sequence and every term is a positive natural (≥ 1).
  have hValGE : ∀ n : ℕ, 1 + n ≤ (C.denominator n).val := by
    intro n
    induction n with
    | zero =>
      have h₀ : 0 < (C.denominator 0).val := PNat.pos (C.denominator 0)
      omega
    | succ n ih =>
      have hs : (C.denominator n).val < (C.denominator (n + 1)).val :=
        C.denominatorStrict (Nat.lt_succ_self n)
      omega
  -- For large N, M_rem / ε < L N  (since L N = log (val N) and val N ≥ N + 1 → ∞)
  have hLT : ∀ᶠ N in atTop, M_rem / ε < L N := by
    rw [Filter.eventually_atTop]
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, Real.exp (M_rem / ε) - 1 < (N₀ : ℝ) :=
      exists_nat_gt (Real.exp (M_rem / ε) - 1)
    use N₀
    intro N hN
    have h1N : (1 + N₀ : ℕ) ≤ (1 + N : ℕ) := by
      have h : N₀ ≤ N := hN
      omega
    have hval : (1 + N₀ : ℕ) ≤ (C.denominator N).val := by
      have hend : (1 + N : ℕ) ≤ (C.denominator N).val := hValGE N
      exact Nat.le_trans h1N hend
    have hexpLT : Real.exp (M_rem / ε) < ((C.denominator N).val : ℝ) := by
      have hlt2 : Real.exp (M_rem / ε) < (N₀ : ℝ) + 1 := by linarith [hN₀]
      have hcast : (N₀ : ℝ) + 1 = ((1 + N₀ : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring_nf
      have hvalcast : ((1 + N₀ : ℕ) : ℝ) ≤ ((C.denominator N).val : ℝ) :=
        Nat.cast_le.mpr hval
      calc Real.exp (M_rem / ε) < (N₀ : ℝ) + 1 := hlt2
        _ = ((1 + N₀ : ℕ) : ℝ) := by rw [hcast]
        _ ≤ ((C.denominator N).val : ℝ) := hvalcast
    have hexpPos : 0 < Real.exp (M_rem / ε) := Real.exp_pos (M_rem / ε)
    calc M_rem / ε = Real.log (Real.exp (M_rem / ε)) := (Real.log_exp (M_rem / ε)).symm
      _ < Real.log ((C.denominator N).val : ℝ) := Real.log_lt_log hexpPos hexpLT
      _ = L N := by rw [hLdef]
  -- 0 ≤ M_rem / ε
  have hMε : 0 ≤ M_rem / ε := div_nonneg hM (le_of_lt hε)
  -- the running field: ∀ᶠ N, ∀ p, |C.beta N p / log (mesh N)⁻¹ - 2 β₀| < ε
  filter_upwards [hLT] with N hLT'
  intro p
  have hLposN : 0 < L N := by linarith [hMε, hLT']
  have hEqN : C.beta N p = 2 * β₀ * Real.log ((C.denominator N).val : ℝ) + R_rem N p :=
    hEq N p
  -- Real.log (C.mesh N)⁻¹ = L N, since C.mesh N = (val : ℝ)⁻¹ and (a⁻¹)⁻¹ = a.
  have hLogMesh : Real.log (C.mesh N)⁻¹ = L N := by
    dsimp only [WilsonFamily.mesh, L]
    field_simp [hValPos N]
  -- C.beta N p / L N - 2 β₀ = R_rem N p / L N
  have hDiff : C.beta N p / L N - 2 * β₀ = R_rem N p / L N := by
    have hL : Real.log ((C.denominator N).val : ℝ) = L N := by dsimp [L]
    rw [hEqN, hL]
    have hNz0 : L N ≠ 0 := by linarith [hLposN]
    field_simp [hNz0]
    ring
  have hFinal : |C.beta N p / Real.log (C.mesh N)⁻¹ - 2 * β₀| < ε := by
    rw [hLogMesh]
    rw [hDiff]
    have hAbs : |R_rem N p / L N| = |R_rem N p| / L N := by
      rw [abs_div]
      rw [abs_of_pos hLposN]
    rw [hAbs]
    -- M_rem / ε < L N  ⇒  M_rem < L N * ε  (multiply both sides by ε > 0)
    have hMrem : M_rem < L N * ε := by
      field_simp [ne_of_lt hε] at hLT'
      linarith [hLT']
    -- |R_rem N p| ≤ M_rem and M_rem < L N * ε, with L N > 0, give |R_rem N p| / L N < ε
    field_simp [ne_of_lt hLposN]
    nlinarith [hBound N p, hMrem, hM]
  exact hFinal
