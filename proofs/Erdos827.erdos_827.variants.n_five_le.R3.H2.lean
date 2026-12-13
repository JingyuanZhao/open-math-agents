import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R3
import Mathlib

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

namespace OMA.Erdos827R3H2Disproof

set_option maxRecDepth 10000 in

/-- The parameter set as an explicit list: -19, …, -2, 2, …, 19, 20 (37 values). -/
def T37 : Finset ℤ :=
  {-19, -18, -17, -16, -15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2,
    2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20}

/-- The hyperbola point with parameter t. -/
noncomputable def pt (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, t⁻¹]

lemma pt_injective : Function.Injective pt := by
  intro a b h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simpa [pt] using h0

lemma pt_coord (t : ℝ) : (pt t) 0 = t ∧ (pt t) 1 = t⁻¹ := by simp [pt]

lemma lin_indep_pair_det {u v : EuclideanSpace ℝ (Fin 2)}
    (h : u 0 * v 1 - u 1 * v 0 ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun (congrArg WithLp.ofLp hg) 0
  have h1 := congrFun (congrArg WithLp.ofLp hg) 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
  have hg0 : g 0 = 0 := by
    by_contra hne
    apply h
    have key : (u 0 * v 1 - u 1 * v 0) * g 0 = 0 := by
      linear_combination v 1 * h0 - v 0 * h1
    rcases mul_eq_zero.mp key with h' | h'
    · exact h'
    · exact absurd h' hne
  have hg1 : g 1 = 0 := by
    by_contra hne
    apply h
    have key : (u 0 * v 1 - u 1 * v 0) * g 1 = 0 := by
      linear_combination -u 1 * h0 + u 0 * h1
    rcases mul_eq_zero.mp key with h' | h'
    · exact h'
    · exact absurd h' hne
  fin_cases i
  · exact hg0
  · exact hg1

lemma det_ne (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((pt b -ᵥ pt a) 0) * ((pt c -ᵥ pt a) 1)
      - ((pt b -ᵥ pt a) 1) * ((pt c -ᵥ pt a) 0) ≠ 0 := by
  have e : ((pt b -ᵥ pt a) 0) * ((pt c -ᵥ pt a) 1)
        - ((pt b -ᵥ pt a) 1) * ((pt c -ᵥ pt a) 0)
      = -((a - b) * (a - c) * (b - c)) / (a * b * c) := by
    simp only [pt, vsub_eq_sub, PiLp.sub_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  rw [e]
  have h1 : (a - b) ≠ 0 := sub_ne_zero.mpr hab
  have h2 : (a - c) ≠ 0 := sub_ne_zero.mpr hac
  have h3 : (b - c) ≠ 0 := sub_ne_zero.mpr hbc
  have hnum : -((a - b) * (a - c) * (b - c)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3)
  exact div_ne_zero hnum (mul_ne_zero (mul_ne_zero ha hb) hc)

/-- Equivalence between Fin 2 and the nonzero indices of Fin 3. -/
def fin2EquivNeZero : Fin 2 ≃ {j : Fin 3 // j ≠ 0} where
  toFun i := ⟨i.succ, by simp⟩
  invFun j := ⟨j.1.val - 1, by have hj := j.2; simp at hj ⊢; omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl

lemma affineIndep_of_pair {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![y -ᵥ x, z -ᵥ x]) :
    AffineIndependent ℝ ![x, y, z] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![x, y, z] 0]
  have hcomp : (fun i : {j : Fin 3 // j ≠ 0} =>
        ![x, y, z] (i : Fin 3) -ᵥ ![x, y, z] (0 : Fin 3))
      = ![y -ᵥ x, z -ᵥ x] ∘ (fun i : {j : Fin 3 // j ≠ 0} => fin2EquivNeZero.symm i) := by
    funext i
    obtain ⟨i, hi⟩ := i
    fin_cases i
    · exact absurd rfl hi
    · simp [fin2EquivNeZero]
    · simp [fin2EquivNeZero]
  rw [hcomp]
  exact (linearIndependent_equiv fin2EquivNeZero.symm).mpr h

lemma not_collinear_three (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({pt a, pt b, pt c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← affineIndependent_iff_not_collinear_set]
  exact affineIndep_of_pair (lin_indep_pair_det (det_ne a b c ha hb hc hab hac hbc))

lemma dist_sq_euclid (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two]
  rw [Real.sq_sqrt (by positivity)]
  simp [dist_eq_norm, Real.norm_eq_abs, sq_abs]

/-- Circumcenter of the three hyperbola points with parameters a, b, c. -/
noncomputable def cc (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2 + 1) / (2 * a * b * c),
    (a ^ 2 * b ^ 2 * c ^ 2 + a * b + a * c + b * c) / (2 * a * b * c)]

lemma cc_dist_sq (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    dist (pt a) (cc a b c) ^ 2 = dist (pt b) (cc a b c) ^ 2
      ∧ dist (pt a) (cc a b c) ^ 2 = dist (pt c) (cc a b c) ^ 2 := by
  rw [dist_sq_euclid, dist_sq_euclid, dist_sq_euclid]
  simp only [pt, cc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> field_simp <;> ring

lemma radius_sq_formula (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    dist (pt a) (cc a b c) ^ 2
      = ((a ^ 2 * b ^ 2 + 1) * (b ^ 2 * c ^ 2 + 1) * (c ^ 2 * a ^ 2 + 1)) / (4 * a ^ 2 * b ^ 2 * c ^ 2) := by
  rw [dist_sq_euclid]
  simp only [pt, cc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The common circumradius of the two triangles sharing edge pt a, pt b with
third vertices pt c and pt (-c). Depends only on squares, hence sign-invariant. -/
lemma shared_edge_radius (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hc2 : -c ≠ 0) :
    dist (pt a) (cc a b c) ^ 2 = dist (pt a) (cc a b (-c)) ^ 2 := by
  rw [radius_sq_formula a b c ha hb hc, radius_sq_formula a b (-c) ha hb hc2]
  ring_nf

/-- Equal distances from the circumcenter: from squared equality and nonnegativity. -/
lemma dist_eq_of_sq_eq {x y : EuclideanSpace ℝ (Fin 2)}
    (h : dist x y ^ 2 = dist x y ^ 2) : dist x y = dist x y := rfl

/-- Two triples sharing edge pt a, pt b have a common circumradius. -/
lemma shared_edge_witness (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ r : ℝ, Erdos827.OnCircleOfRadius ({pt a, pt b, pt c} : Finset (EuclideanSpace ℝ (Fin 2))) r
      ∧ Erdos827.OnCircleOfRadius ({pt a, pt b, pt (-c)} : Finset (EuclideanSpace ℝ (Fin 2))) r := by
  have hc2 : -c ≠ 0 := neg_ne_zero.mpr hc
  refine ⟨dist (pt a) (cc a b c), ⟨cc a b c, ?_⟩, ⟨cc a b (-c), ?_⟩⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hsq := cc_dist_sq a b c ha hb hc
    rcases hp with rfl | rfl | rfl
    · rfl
    · have : dist (pt b) (cc a b c) ^ 2 = dist (pt a) (cc a b c) ^ 2 := hsq.1.symm
      have hnn1 : (0 : ℝ) ≤ dist (pt b) (cc a b c) := dist_nonneg
      have hnn2 : (0 : ℝ) ≤ dist (pt a) (cc a b c) := dist_nonneg
      nlinarith [this, hnn1, hnn2, sq_nonneg (dist (pt b) (cc a b c) - dist (pt a) (cc a b c))]
    · have : dist (pt c) (cc a b c) ^ 2 = dist (pt a) (cc a b c) ^ 2 := hsq.2.symm
      have hnn1 : (0 : ℝ) ≤ dist (pt c) (cc a b c) := dist_nonneg
      have hnn2 : (0 : ℝ) ≤ dist (pt a) (cc a b c) := dist_nonneg
      nlinarith [this, hnn1, hnn2, sq_nonneg (dist (pt c) (cc a b c) - dist (pt a) (cc a b c))]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hsq := cc_dist_sq a b (-c) ha hb hc2
    have hrad : dist (pt a) (cc a b (-c)) = dist (pt a) (cc a b c) := by
      have h := shared_edge_radius a b c ha hb hc hc2
      have hnn1 : (0 : ℝ) ≤ dist (pt a) (cc a b (-c)) := dist_nonneg
      have hnn2 : (0 : ℝ) ≤ dist (pt a) (cc a b c) := dist_nonneg
      nlinarith [h, hnn1, hnn2, sq_nonneg (dist (pt a) (cc a b (-c)) - dist (pt a) (cc a b c))]
    rcases hp with rfl | rfl | rfl
    · exact hrad
    · have h2 : dist (pt b) (cc a b (-c)) ^ 2 = dist (pt a) (cc a b (-c)) ^ 2 := hsq.1.symm
      have hnn1 : (0 : ℝ) ≤ dist (pt b) (cc a b (-c)) := dist_nonneg
      have hnn2 : (0 : ℝ) ≤ dist (pt a) (cc a b (-c)) := dist_nonneg
      have h3 : dist (pt b) (cc a b (-c)) = dist (pt a) (cc a b (-c)) := by
        nlinarith [h2, hnn1, hnn2, sq_nonneg (dist (pt b) (cc a b (-c)) - dist (pt a) (cc a b (-c)))]
      rw [h3, hrad]
    · have h2 : dist (pt (-c)) (cc a b (-c)) ^ 2 = dist (pt a) (cc a b (-c)) ^ 2 := hsq.2.symm
      have hnn1 : (0 : ℝ) ≤ dist (pt (-c)) (cc a b (-c)) := dist_nonneg
      have hnn2 : (0 : ℝ) ≤ dist (pt a) (cc a b (-c)) := dist_nonneg
      have h3 : dist (pt (-c)) (cc a b (-c)) = dist (pt a) (cc a b (-c)) := by
        nlinarith [h2, hnn1, hnn2, sq_nonneg (dist (pt (-c)) (cc a b (-c)) - dist (pt a) (cc a b (-c)))]
      rw [h3, hrad]

/-- First divided difference of the circle quartic (general quadratic coefficient). -/
lemma dd1 (a b u v K : ℝ) (hab : a ≠ b)
    (ea : a ^ 4 - 2 * u * a ^ 3 + (2 - K) * a ^ 2 - 2 * v * a + 1 = 0)
    (eb : b ^ 4 - 2 * u * b ^ 3 + (2 - K) * b ^ 2 - 2 * v * b + 1 = 0) :
    a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3
      - 2 * u * (a ^ 2 + a * b + b ^ 2) + (2 - K) * (a + b) - 2 * v = 0 := by
  have hdiff : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3
      - 2 * u * (a ^ 2 + a * b + b ^ 2) + (2 - K) * (a + b) - 2 * v) = 0 := by
    linear_combination ea - eb
  rcases mul_eq_zero.mp hdiff with h | h
  · exact absurd (sub_eq_zero.mp h) hab
  · exact h

/-- Four distinct roots of the circle quartic force the Vieta relations. -/
lemma four_concyc_algebra (a b c d u v K : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ea : a ^ 4 - 2 * u * a ^ 3 + (2 - K) * a ^ 2 - 2 * v * a + 1 = 0)
    (eb : b ^ 4 - 2 * u * b ^ 3 + (2 - K) * b ^ 2 - 2 * v * b + 1 = 0)
    (ec : c ^ 4 - 2 * u * c ^ 3 + (2 - K) * c ^ 2 - 2 * v * c + 1 = 0)
    (ed : d ^ 4 - 2 * u * d ^ 3 + (2 - K) * d ^ 2 - 2 * v * d + 1 = 0) :
    a + b + c + d = 2 * u ∧ a * b + a * c + a * d + b * c + b * d + c * d = 2 - K := by
  have qab := dd1 a b u v K hab ea eb
  have qac := dd1 a c u v K hac ea ec
  have qad := dd1 a d u v K had ea ed
  have dd2 : a ^ 2 + a * b + a * c - 2 * a * u + b ^ 2 + b * c - 2 * b * u
      + c ^ 2 - 2 * c * u + (2 - K) = 0 := by
    have hdiff : (b - c) * (a ^ 2 + a * b + a * c - 2 * a * u + b ^ 2 + b * c
        - 2 * b * u + c ^ 2 - 2 * c * u + (2 - K)) = 0 := by
      linear_combination qab - qac
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd (sub_eq_zero.mp h) hbc
    · exact h
  have dd2d : a ^ 2 + a * b + a * d - 2 * a * u + b ^ 2 + b * d - 2 * b * u
      + d ^ 2 - 2 * d * u + (2 - K) = 0 := by
    have hdiff : (b - d) * (a ^ 2 + a * b + a * d - 2 * a * u + b ^ 2 + b * d
        - 2 * b * u + d ^ 2 - 2 * d * u + (2 - K)) = 0 := by
      linear_combination qab - qad
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd (sub_eq_zero.mp h) hbd
    · exact h
  have hsum : a + b + c + d = 2 * u := by
    have hdiff : (c - d) * (a + b + c + d - 2 * u) = 0 := by
      linear_combination dd2 - dd2d
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd (sub_eq_zero.mp h) hcd
    · linarith [h]
  constructor
  · exact hsum
  · have hu : u = (a + b + c + d) / 2 := by linarith [hsum]
    rw [hu] at dd2
    linarith [dd2]

/-- Product of the four distinct roots of the circle quartic is one. -/
lemma quartic_roots_prod (a b c d u v K : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ea : a ^ 4 - 2 * u * a ^ 3 + (2 - K) * a ^ 2 - 2 * v * a + 1 = 0)
    (eb : b ^ 4 - 2 * u * b ^ 3 + (2 - K) * b ^ 2 - 2 * v * b + 1 = 0)
    (ec : c ^ 4 - 2 * u * c ^ 3 + (2 - K) * c ^ 2 - 2 * v * c + 1 = 0)
    (ed : d ^ 4 - 2 * u * d ^ 3 + (2 - K) * d ^ 2 - 2 * v * d + 1 = 0) :
    a * b * c * d = 1 := by
  let p : Polynomial ℝ := Polynomial.X ^ 4 - Polynomial.C (2 * u) * Polynomial.X ^ 3
    + Polynomial.C (2 - K) * Polynomial.X ^ 2 - Polynomial.C (2 * v) * Polynomial.X + 1
  have hmonic : p.Monic := by
    show (Polynomial.X ^ 4 - Polynomial.C (2 * u) * Polynomial.X ^ 3
      + Polynomial.C (2 - K) * Polynomial.X ^ 2 - Polynomial.C (2 * v) * Polynomial.X + 1 : Polynomial ℝ).Monic
    monicity!
  have hdeg : p.natDegree = 4 := by
    show (Polynomial.X ^ 4 - Polynomial.C (2 * u) * Polynomial.X ^ 3
      + Polynomial.C (2 - K) * Polynomial.X ^ 2 - Polynomial.C (2 * v) * Polynomial.X + 1 : Polynomial ℝ).natDegree = 4
    compute_degree!
  have hp0 : p ≠ 0 := hmonic.ne_zero
  have hroot : ∀ t ∈ ({a, b, c, d} : Finset ℝ), p.IsRoot t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [p, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rcases ht with rfl | rfl | rfl | rfl
    · linarith [ea]
    · linarith [eb]
    · linarith [ec]
    · linarith [ed]
  have hcard4 : ({a, b, c, d} : Finset ℝ).card = 4 := by
    have h1 : a ∉ ({b, c, d} : Finset ℝ) := by simp [hab, hac, had]
    have h2 : b ∉ ({c, d} : Finset ℝ) := by simp [hbc, hbd]
    have h3 : c ∉ ({d} : Finset ℝ) := by simp [hcd]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3]
    simp
  have hsub : ({a, b, c, d} : Finset ℝ).val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ ({a, b, c, d} : Finset ℝ)
    · have hmem : x ∈ p.roots := (Polynomial.mem_roots hp0).mpr (hroot x hx)
      have hc1 : Multiset.count x ({a, b, c, d} : Finset ℝ).val = 1 :=
        Multiset.count_eq_one_of_mem (Finset.nodup _) hx
      have hc2 : 0 < Multiset.count x p.roots := Multiset.count_pos.mpr hmem
      rw [hc1]
      exact hc2
    · have hne : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
      have hc1 : Multiset.count x ({a, b, c, d} : Finset ℝ).val = 0 := by
        simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
      rw [hc1]
      exact Nat.zero_le _
  have hcard_le : p.roots.card ≤ 4 := by
    have h := Polynomial.card_roots hp0
    have hdeg' : p.degree = 4 := by
      rw [Polynomial.degree_eq_natDegree hp0, hdeg]
      norm_num
    rw [hdeg'] at h
    exact_mod_cast h
  have hcard_ge : 4 ≤ p.roots.card := by
    have hc := Multiset.card_le_card hsub
    rw [Finset.card_val, hcard4] at hc
    exact hc
  have hcard_eq : p.roots.card = 4 := le_antisymm hcard_le hcard_ge
  have hroots_eq : ({a, b, c, d} : Finset ℝ).val = p.roots :=
    Multiset.eq_of_le_of_card_le hsub (by rw [hcard_eq, Finset.card_val, hcard4])
  have hsplits : p.Splits := by
    rw [Polynomial.splits_iff_card_roots, hcard_eq, hdeg]
  have hprod := hsplits.eq_prod_roots
  rw [← hroots_eq, hmonic] at hprod
  have hc0 := congrArg (fun q : Polynomial ℝ => q.coeff 0) hprod
  have hprod4 : ∏ x ∈ ({a, b, c, d} : Finset ℝ), (Polynomial.X - Polynomial.C x)
      = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)
        * (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C d) := by
    rw [Finset.prod_insert (by simp [hab, hac, had]), Finset.prod_insert (by simp [hbc, hbd]),
      Finset.prod_insert (by simp [hcd]), Finset.prod_singleton]
    ring
  have hmk : (Multiset.map (fun x => Polynomial.X - Polynomial.C x) ({a, b, c, d} : Finset ℝ).val).prod
      = ∏ x ∈ ({a, b, c, d} : Finset ℝ), (Polynomial.X - Polynomial.C x) := by
    rw [Finset.prod]
  rw [hmk, hprod4] at hc0
  simp only [p, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at hc0
  linarith [hc0]

/-- The 37 hyperbola points. -/
noncomputable def X37 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.image (fun t : ℤ => pt (t : ℝ)) T37

lemma mem_T37 {t : ℤ} (ht : t ∈ T37) : 2 ≤ t.natAbs ∧ t ≠ 0 ∧ (-20 ≤ t ∧ t ≤ 20) := by
  simp only [T37, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma card_T37 : T37.card = 37 := by decide

lemma card_X37 : X37.card = 37 := by
  have hinj : Function.Injective (fun t : ℤ => pt (t : ℝ)) := by
    intro a b h
    have h2 := pt_injective h
    exact_mod_cast h2
  show (Finset.image (fun t : ℤ => pt (t : ℝ)) T37).card = 37
  rw [Finset.card_image_of_injective _ hinj]
  exact card_T37

lemma mem_X37 {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ X37 ↔ ∃ t : ℤ, t ∈ T37 ∧ p = pt (t : ℝ) := by
  constructor
  · intro hp
    simp only [X37, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    simp only [X37, Finset.mem_image]
    exact ⟨t, ht, rfl⟩

/-- No four distinct hyperbola parameters with all absolute values at least two
can be concyclic: the Vieta relations contradict the size bounds. -/
lemma no_four_concyc_params (a b c d : ℝ)
    (ha2 : 2 ≤ |a|) (hb2 : 2 ≤ |b|) (hc2 : 2 ≤ |c|) (hd2 : 2 ≤ |d|)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (u v K : ℝ)
    (ea : a ^ 4 - 2 * u * a ^ 3 + (2 - K) * a ^ 2 - 2 * v * a + 1 = 0)
    (eb : b ^ 4 - 2 * u * b ^ 3 + (2 - K) * b ^ 2 - 2 * v * b + 1 = 0)
    (ec : c ^ 4 - 2 * u * c ^ 3 + (2 - K) * c ^ 2 - 2 * v * c + 1 = 0)
    (ed : d ^ 4 - 2 * u * d ^ 3 + (2 - K) * d ^ 2 - 2 * v * d + 1 = 0)
    (hKge : 2 - u ^ 2 - v ^ 2 ≤ K) : False := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha2
    norm_num at ha2
  have hb0 : b ≠ 0 := by
    intro h
    rw [h] at hb2
    norm_num at hb2
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc2
    norm_num at hc2
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at hd2
    norm_num at hd2
  obtain ⟨hS1, hS2⟩ := four_concyc_algebra a b c d u v K hab hac had hbc hbd hcd ea eb ec ed
  have hprod : a * b * c * d = 1 := quartic_roots_prod a b c d u v K hab hac had hbc hbd hcd ea eb ec ed
  -- integer parameters: |abcd| ≥ 16 contradicts abcd = 1 (used in X37_general via integer variant below)
  have habs : |a * b * c * d| ≥ 16 := by
    rw [abs_mul, abs_mul, abs_mul]
    have step1 : (4 : ℝ) ≤ |a| * |b| := by
      have h := mul_le_mul ha2 hb2 (by norm_num) (le_trans (by norm_num) ha2)
      norm_num at h ⊢
      exact h
    have step2 : (8 : ℝ) ≤ |a| * |b| * |c| := by
      have h := mul_le_mul step1 hc2 (by norm_num) (le_trans (by norm_num) step1)
      norm_num at h ⊢
      exact h
    have step3 : (16 : ℝ) ≤ |a| * |b| * |c| * |d| := by
      have h := mul_le_mul step2 hd2 (by norm_num) (le_trans (by norm_num) step2)
      norm_num at h ⊢
      exact h
    exact step3
  rw [hprod] at habs
  norm_num at habs

/-- The 37 hyperbola points are in general position. -/
lemma X37_general : InGeneralPosition (X37 : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · -- NonTrilinear via three-point determinant
    intro x hx y hy z hz hxy hyz hxz
    rw [Finset.mem_coe] at hx hy hz
    rw [mem_X37] at hx hy hz
    obtain ⟨ta, hta, rfl⟩ := hx
    obtain ⟨tb, htb, rfl⟩ := hy
    obtain ⟨tc, htc, rfl⟩ := hz
    have hpa := (mem_T37 hta)
    have hpb := (mem_T37 htb)
    have hpc := (mem_T37 htc)
    have ha0 : (ta : ℝ) ≠ 0 := by exact_mod_cast hpa.2.1
    have hb0 : (tb : ℝ) ≠ 0 := by exact_mod_cast hpb.2.1
    have hc0 : (tc : ℝ) ≠ 0 := by exact_mod_cast hpc.2.1
    have hab : (ta : ℝ) ≠ (tb : ℝ) := by
      intro h
      apply hxy
      rw [show pt (ta : ℝ) = pt (tb : ℝ) from by rw [h]]
    have hac : (ta : ℝ) ≠ (tc : ℝ) := by
      intro h
      apply hxz
      rw [show pt (ta : ℝ) = pt (tc : ℝ) from by rw [h]]
    have hbc : (tb : ℝ) ≠ (tc : ℝ) := by
      intro h
      apply hyz
      rw [show pt (tb : ℝ) = pt (tc : ℝ) from by rw [h]]
    exact not_collinear_three (ta : ℝ) (tb : ℝ) (tc : ℝ) ha0 hb0 hc0 hab hac hbc
  · -- NoFourConcyclic via quartic Vieta
    intro T hTsub hTcard hcos
    obtain ⟨center, radius, hdist⟩ := hcos
    -- T has four distinct points, each pt of integer parameter; lift to parameters a b c d
    have hT4 : ∃ a b c d : ℤ, a ∈ T37 ∧ b ∈ T37 ∧ c ∈ T37 ∧ d ∈ T37 ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ({pt (a : ℝ), pt (b : ℝ), pt (c : ℝ), pt (d : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T ∧
        T ⊆ {pt (a : ℝ), pt (b : ℝ), pt (c : ℝ), pt (d : ℝ)} := by
      -- T.ncard = 4 gives four distinct elements x y z w; each is pt of an integer parameter in T37
      obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ := Set.ncard_eq_four.mp hTcard
      have hxX : x ∈ X37 := hTsub (by simp)
      have hyX : y ∈ X37 := hTsub (by simp)
      have hzX : z ∈ X37 := hTsub (by simp)
      have hwX : w ∈ X37 := hTsub (by simp)
      rw [mem_X37] at hxX hyX hzX hwX
      obtain ⟨ta, hta, hxeq⟩ := hxX
      obtain ⟨tb, htb, hyeq⟩ := hyX
      obtain ⟨tc, htc, hzeq⟩ := hzX
      obtain ⟨td, htd, hweq⟩ := hwX
      subst hxeq; subst hyeq; subst hzeq; subst hweq
      have hinj : Function.Injective (fun t : ℤ => pt (t : ℝ)) := by
        intro a b h
        have h2 := pt_injective h
        exact_mod_cast h2
      refine ⟨ta, tb, tc, td, hta, htb, htc, htd, ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp⟩
      · intro h; apply hxy; rw [h]
      · intro h; apply hxz; rw [h]
      · intro h; apply hxw; rw [h]
      · intro h; apply hyz; rw [h]
      · intro h; apply hyw; rw [h]
      · intro h; apply hzw; rw [h]
    obtain ⟨ta, tb, tc, td, hta, htb, htc, htd, htab, htac, htad, htbc, htbd, htcd, hsub1, hsub2⟩ := hT4
    -- center coordinates u = center 0, v = center 1; radius^2 expands to quartic eqs
    set u := center 0 with hu
    set v := center 1 with hv
    set Kglob : ℝ := radius ^ 2 - u ^ 2 - v ^ 2 + 2 with hKdef
    have hKge : 2 - u ^ 2 - v ^ 2 ≤ Kglob := by
      rw [hKdef]
      have : (0 : ℝ) ≤ radius ^ 2 := sq_nonneg radius
      linarith [this]
    -- each of the four parameters satisfies quartic with same u v Kglob (from hdist + dist_sq)
    have key : ∀ t : ℤ, t ∈ T37 → pt (t : ℝ) ∈ T →
        (t : ℝ) ^ 4 - 2 * u * (t : ℝ) ^ 3 + (2 - Kglob) * (t : ℝ) ^ 2 - 2 * v * (t : ℝ) + 1 = 0 := by
      intro t ht hpt
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (mem_T37 ht).2.1
      have hd : dist (pt (t : ℝ)) center = radius := hdist _ hpt
      have hd2 := dist_sq_euclid (pt (t : ℝ)) center
      rw [hd] at hd2
      have hcoord := pt_coord (t : ℝ)
      rw [hcoord.1, hcoord.2] at hd2
      have h2 : radius ^ 2 = ((t : ℝ) - u) ^ 2 + ((t : ℝ)⁻¹ - v) ^ 2 := hd2
      have hmul : (t : ℝ) ^ 2 * (radius ^ 2)
          = (t : ℝ) ^ 2 * ((t : ℝ) - u) ^ 2 + (1 - (t : ℝ) * v) ^ 2 := by
        have h1 : (t : ℝ) ^ 2 * ((t : ℝ)⁻¹ - v) ^ 2 = (1 - (t : ℝ) * v) ^ 2 := by
          field_simp
        calc (t : ℝ) ^ 2 * (radius ^ 2)
            = (t : ℝ) ^ 2 * (((t : ℝ) - u) ^ 2 + ((t : ℝ)⁻¹ - v) ^ 2) := by rw [h2]
          _ = (t : ℝ) ^ 2 * ((t : ℝ) - u) ^ 2 + (t : ℝ) ^ 2 * ((t : ℝ)⁻¹ - v) ^ 2 := by ring
          _ = (t : ℝ) ^ 2 * ((t : ℝ) - u) ^ 2 + (1 - (t : ℝ) * v) ^ 2 := by rw [h1]
      have htarget : (t : ℝ) ^ 4 - 2 * u * (t : ℝ) ^ 3 + (2 - Kglob) * (t : ℝ) ^ 2
          - 2 * v * (t : ℝ) + 1 = 0 := by
        have hKeq : (2 - Kglob) = 2 - (radius ^ 2 - u ^ 2 - v ^ 2 + 2) := by rw [hKdef]
        rw [hKeq]
        linear_combination -hmul
      exact htarget
    have ea := key ta hta (hsub1 (by simp))
    have eb := key tb htb (hsub1 (by simp))
    have ec := key tc htc (hsub1 (by simp))
    have ed := key td htd (hsub1 (by simp))
    have hab2 : |(ta : ℝ)| ≥ 2 := by
      have h := (mem_T37 hta).1
      have : |(ta : ℝ)| = (ta.natAbs : ℝ) := by simp [abs_div]
      rw [this]
      exact_mod_cast h
    have hbb2 : |(tb : ℝ)| ≥ 2 := by
      have h := (mem_T37 htb).1
      have : |(tb : ℝ)| = (tb.natAbs : ℝ) := by simp [abs_div]
      rw [this]
      exact_mod_cast h
    have hcc2 : |(tc : ℝ)| ≥ 2 := by
      have h := (mem_T37 htc).1
      have : |(tc : ℝ)| = (tc.natAbs : ℝ) := by simp [abs_div]
      rw [this]
      exact_mod_cast h
    have hdd2 : |(td : ℝ)| ≥ 2 := by
      have h := (mem_T37 htd).1
      have : |(td : ℝ)| = (td.natAbs : ℝ) := by simp [abs_div]
      rw [this]
      exact_mod_cast h
    exact no_four_concyc_params (ta : ℝ) (tb : ℝ) (tc : ℝ) (td : ℝ) hab2 hbb2 hcc2 hdd2
      (by exact_mod_cast htab) (by exact_mod_cast htac) (by exact_mod_cast htad)
      (by exact_mod_cast htbc) (by exact_mod_cast htbd) (by exact_mod_cast htcd) u v Kglob ea eb ec ed hKge


lemma pair_five_card (S : Finset ℤ) (hS : S.card = 37) (c : ℤ) (hc1 : c ∈ S) (hc2 : -c ∈ S)
    (hcc : c ≠ -c) :
    ((S.powersetCard 5).filter (fun Y => ({c, -c} : Finset ℤ) ⊆ Y)).card = 6545 := by
  have hpair_sub : ({c, -c} : Finset ℤ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hc1
    · exact hc2
  have hpair_card : ({c, -c} : Finset ℤ).card = 2 := Finset.card_pair hcc
  have hsdiff_card : (S \ {c, -c}).card = 35 := by
    have h3 := Finset.card_sdiff_of_subset hpair_sub
    rw [hS, hpair_card] at h3
    omega
  have hbij_card : ((S.powersetCard 5).filter (fun Y => ({c, -c} : Finset ℤ) ⊆ Y)).card
      = ((S \ {c, -c}).powersetCard 3).card := by
    apply Finset.card_bij (fun Y _ => Y \ {c, -c})
    · intro Y hY
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hY
      obtain ⟨⟨hsub, hcard⟩, hpair⟩ := hY
      rw [Finset.mem_powersetCard]
      constructor
      · exact Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl _)
      · have h3 := Finset.card_sdiff_of_subset hpair
        rw [hcard, hpair_card] at h3
        omega
    · intro Y1 hY1 Y2 hY2 h
      rw [Finset.mem_filter] at hY1 hY2
      have hp1 : ({c, -c} : Finset ℤ) ⊆ Y1 := hY1.2
      have hp2 : ({c, -c} : Finset ℤ) ⊆ Y2 := hY2.2
      ext x
      by_cases hxpair : x ∈ ({c, -c} : Finset ℤ)
      · simp [hp1 hxpair, hp2 hxpair]
      · have e1 : (Y1 \ {c, -c}) = (Y2 \ {c, -c}) := h
        have hx1 : x ∈ Y1 \ {c, -c} ↔ x ∈ Y2 \ {c, -c} := by rw [e1]
        simp only [Finset.mem_sdiff] at hx1 ⊢
        constructor
        · intro hxY1
          have := hx1.mp ⟨hxY1, hxpair⟩
          exact this.1
        · intro hxY2
          have := hx1.mpr ⟨hxY2, hxpair⟩
          exact this.1
    · intro Z hZ
      rw [Finset.mem_powersetCard] at hZ
      obtain ⟨hsub, hcard⟩ := hZ
      have hdisj : Disjoint ({c, -c} : Finset ℤ) Z := by
        rw [Finset.disjoint_left]
        intro x hx hxZ
        have hxS := (Finset.mem_sdiff.mp (hsub hxZ)).2 hx
        exact hxS
      refine ⟨insert c (insert (-c) Z), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · constructor
          · intro x hx
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx
            · exact hc1
            · exact hc2
            · exact (Finset.mem_sdiff.mp (hsub hx)).1
          · have hdisj2 : c ∉ insert (-c) Z := by
              simp only [Finset.mem_insert]
              push_neg
              constructor
              · exact hcc
              · intro hxZ
                exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
            have hdisj3 : -c ∉ Z := by
              intro hxZ
              exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
            rw [Finset.card_insert_of_notMem hdisj2, Finset.card_insert_of_notMem hdisj3, hcard]
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp
      · ext x
        constructor
        · intro hx
          have hxpair : x ∉ ({c, -c} : Finset ℤ) := (Finset.mem_sdiff.mp hx).2
          have hxmem : x ∈ insert c (insert (-c) Z) := (Finset.mem_sdiff.mp hx).1
          simp only [Finset.mem_insert] at hxmem
          rcases hxmem with rfl | rfl | hmem
          · exact absurd (by simp) hxpair
          · exact absurd (by simp) hxpair
          · exact hmem
        · intro hxZ
          rw [Finset.mem_sdiff]
          refine ⟨by simp [hxZ], ?_⟩
          intro hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
          · exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
  rw [hbij_card, Finset.card_powersetCard, hsdiff_card]
  decide

lemma pair_pair_card (S : Finset ℤ) (hS : S.card = 37) (c d : ℤ)
    (hc1 : c ∈ S) (hc2 : -c ∈ S) (hd1 : d ∈ S) (hd2 : -d ∈ S)
    (hcc : c ≠ -c) (hdd : d ≠ -d) (hcd : c ≠ d) (hcd2 : c ≠ -d) (hcd3 : -c ≠ d) (hcd4 : -c ≠ -d) :
    ((S.powersetCard 5).filter (fun Y => ({c, -c} : Finset ℤ) ⊆ Y ∧ ({d, -d} : Finset ℤ) ⊆ Y)).card = 33 := by
  have h4sub : ({c, -c, d, -d} : Finset ℤ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hc1
    · exact hc2
    · exact hd1
    · exact hd2
  have h4card : ({c, -c, d, -d} : Finset ℤ).card = 4 := by
    have h1 : c ∉ ({-c, d, -d} : Finset ℤ) := by simp [hcc, hcd, hcd2]
    have h2 : -c ∉ ({d, -d} : Finset ℤ) := by simp [hcd3, hcd4]
    have h3 : d ∉ ({-d} : Finset ℤ) := by simp [hdd]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3]
    simp
  have hsdiff_card : (S \ {c, -c, d, -d}).card = 33 := by
    have h3 := Finset.card_sdiff_of_subset h4sub
    rw [hS, h4card] at h3
    omega
  have hbij_card : ((S.powersetCard 5).filter (fun Y => ({c, -c} : Finset ℤ) ⊆ Y ∧ ({d, -d} : Finset ℤ) ⊆ Y)).card
      = ((S \ {c, -c, d, -d}).powersetCard 1).card := by
    apply Finset.card_bij (fun Y _ => Y \ {c, -c, d, -d})
    · intro Y hY
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hY
      obtain ⟨⟨hsub, hcard⟩, hp1, hp2⟩ := hY
      rw [Finset.mem_powersetCard]
      constructor
      · exact Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl _)
      · have hpair : ({c, -c, d, -d} : Finset ℤ) ⊆ Y := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hp1 (by simp)
          · exact hp1 (by simp)
          · exact hp2 (by simp)
          · exact hp2 (by simp)
        have h3 := Finset.card_sdiff_of_subset hpair
        rw [hcard, h4card] at h3
        omega
    · intro Y1 hY1 Y2 hY2 h
      rw [Finset.mem_filter] at hY1 hY2
      have hp1 : ({c, -c, d, -d} : Finset ℤ) ⊆ Y1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hY1.2.1 (by simp)
        · exact hY1.2.1 (by simp)
        · exact hY1.2.2 (by simp)
        · exact hY1.2.2 (by simp)
      have hp2 : ({c, -c, d, -d} : Finset ℤ) ⊆ Y2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hY2.2.1 (by simp)
        · exact hY2.2.1 (by simp)
        · exact hY2.2.2 (by simp)
        · exact hY2.2.2 (by simp)
      ext x
      by_cases hx4 : x ∈ ({c, -c, d, -d} : Finset ℤ)
      · simp [hp1 hx4, hp2 hx4]
      · have e1 : (Y1 \ {c, -c, d, -d}) = (Y2 \ {c, -c, d, -d}) := h
        have hx1 : x ∈ Y1 \ {c, -c, d, -d} ↔ x ∈ Y2 \ {c, -c, d, -d} := by rw [e1]
        simp only [Finset.mem_sdiff] at hx1 ⊢
        constructor
        · intro hxY1
          exact (hx1.mp ⟨hxY1, hx4⟩).1
        · intro hxY2
          exact (hx1.mpr ⟨hxY2, hx4⟩).1
    · intro Z hZ
      rw [Finset.mem_powersetCard] at hZ
      obtain ⟨hsub, hcard⟩ := hZ
      have hdisj : Disjoint ({c, -c, d, -d} : Finset ℤ) Z := by
        rw [Finset.disjoint_left]
        intro x hx hxZ
        exact (Finset.mem_sdiff.mp (hsub hxZ)).2 hx
      refine ⟨insert c (insert (-c) (insert d (insert (-d) Z))), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · constructor
          · intro x hx
            simp only [Finset.mem_insert, not_or] at hx
            rcases hx with rfl | rfl | rfl | rfl | hx
            · exact hc1
            · exact hc2
            · exact hd1
            · exact hd2
            · exact (Finset.mem_sdiff.mp (hsub hx)).1
          · have hn1 : c ∉ insert (-c) (insert d (insert (-d) Z)) := by
              simp only [Finset.mem_insert, not_or]
              refine ⟨hcc, hcd, hcd2, ?_⟩
              intro hxZ
              exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
            have hn2 : -c ∉ insert d (insert (-d) Z) := by
              simp only [Finset.mem_insert, not_or]
              refine ⟨hcd3, hcd4, ?_⟩
              intro hxZ
              exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
            have hn3 : d ∉ insert (-d) Z := by
              simp only [Finset.mem_insert, not_or]
              refine ⟨hdd, ?_⟩
              intro hxZ
              exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
            have hn4 : -d ∉ Z := by
              intro hxZ
              exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
            rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
              Finset.card_insert_of_notMem hn3, Finset.card_insert_of_notMem hn4, hcard]
        · constructor
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp
            · simp
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp
            · simp
      · ext x
        constructor
        · intro hx
          have hx4 : x ∉ ({c, -c, d, -d} : Finset ℤ) := (Finset.mem_sdiff.mp hx).2
          have hxmem : x ∈ insert c (insert (-c) (insert d (insert (-d) Z))) := (Finset.mem_sdiff.mp hx).1
          simp only [Finset.mem_insert, not_or] at hxmem
          rcases hxmem with rfl | rfl | rfl | rfl | hmem
          · exact absurd (by simp) hx4
          · exact absurd (by simp) hx4
          · exact absurd (by simp) hx4
          · exact absurd (by simp) hx4
          · exact hmem
        · intro hxZ
          rw [Finset.mem_sdiff]
          refine ⟨by simp [hxZ], ?_⟩
          intro hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
          · exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
          · exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
          · exact (Finset.disjoint_left.mp hdisj (by simp) hxZ).elim
  rw [hbij_card, Finset.card_powersetCard, hsdiff_card]
  decide

lemma triple_empty_imp_disjoint {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : A ∩ B ∩ C = ∅) : Disjoint (C ∩ A) (C ∩ B) := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  simp only [Finset.mem_inter] at hx
  obtain ⟨⟨hxC, hxA⟩, hxCB⟩ := hx
  have hxABC : x ∈ A ∩ B ∩ C := by
    simp only [Finset.mem_inter]
    exact ⟨⟨hxA, hxCB.2⟩, hxC⟩
  rw [h] at hxABC
  exact absurd hxABC (by simp)

lemma union_card_four (E2 E3 E4 E5 : Finset (Finset ℤ))
    (h2 : E2.card = 6545) (h3 : E3.card = 6545) (h4 : E4.card = 6545) (h5 : E5.card = 6545)
    (h23 : (E2 ∩ E3).card = 33) (h24 : (E2 ∩ E4).card = 33) (h25 : (E2 ∩ E5).card = 33)
    (h34 : (E3 ∩ E4).card = 33) (h35 : (E3 ∩ E5).card = 33) (h45 : (E4 ∩ E5).card = 33)
    (ht234 : E2 ∩ E3 ∩ E4 = ∅) (ht235 : E2 ∩ E3 ∩ E5 = ∅)
    (ht245 : E2 ∩ E4 ∩ E5 = ∅) (ht345 : E3 ∩ E4 ∩ E5 = ∅) :
    (E2 ∪ E3 ∪ E4 ∪ E5).card = 25982 := by
  have hP2 : (E3 \ E2).card = 6512 := by
    have h := Finset.card_sdiff_add_card_inter E3 E2
    rw [Finset.inter_comm E3 E2, h23, h3] at h
    omega
  have hE4sub : (E4 ∩ (E2 ∪ E3)).card = 66 := by
    rw [Finset.inter_union_distrib_left]
    have hdisj : Disjoint (E4 ∩ E2) (E4 ∩ E3) := triple_empty_imp_disjoint ht234
    rw [Finset.card_union_of_disjoint hdisj, Finset.inter_comm E4 E2, Finset.inter_comm E4 E3,
      h24, h34]
  have hP3 : (E4 \ (E2 ∪ E3)).card = 6479 := by
    have h := Finset.card_sdiff_add_card_inter E4 (E2 ∪ E3)
    rw [h4, hE4sub] at h
    omega
  have hE5sub : (E5 ∩ (E2 ∪ E3 ∪ E4)).card = 99 := by
    have step1 : (E5 ∩ (E2 ∪ E3 ∪ E4)) = (E5 ∩ E2) ∪ (E5 ∩ (E3 ∪ E4)) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    rw [step1]
    have hd1 : Disjoint (E5 ∩ E2) (E5 ∩ (E3 ∪ E4)) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_union] at hx
      obtain ⟨⟨hx5, hx2⟩, -, hx34⟩ := hx
      rcases hx34 with h3 | h4
      · have hx235 : x ∈ E2 ∩ E3 ∩ E5 := by
          simp only [Finset.mem_inter]
          exact ⟨⟨hx2, h3⟩, hx5⟩
        rw [ht235] at hx235
        exact absurd hx235 (by simp)
      · have hx245 : x ∈ E2 ∩ E4 ∩ E5 := by
          simp only [Finset.mem_inter]
          exact ⟨⟨hx2, h4⟩, hx5⟩
        rw [ht245] at hx245
        exact absurd hx245 (by simp)
    have h34card : (E5 ∩ (E3 ∪ E4)).card = 66 := by
      rw [Finset.inter_union_distrib_left]
      have hd2 : Disjoint (E5 ∩ E3) (E5 ∩ E4) := triple_empty_imp_disjoint ht345
      rw [Finset.card_union_of_disjoint hd2, Finset.inter_comm E5 E3, Finset.inter_comm E5 E4,
        h35, h45]
    rw [Finset.card_union_of_disjoint hd1, Finset.inter_comm E5 E2, h25, h34card]
  have hP4 : (E5 \ (E2 ∪ E3 ∪ E4)).card = 6446 := by
    have h := Finset.card_sdiff_add_card_inter E5 (E2 ∪ E3 ∪ E4)
    rw [h5, hE5sub] at h
    omega
  -- assemble disjoint union card
  have hunion : (E2 ∪ E3 ∪ E4 ∪ E5)
      = E2 ∪ (E3 \ E2) ∪ (E4 \ (E2 ∪ E3)) ∪ (E5 \ (E2 ∪ E3 ∪ E4)) := by
    ext x
    by_cases h2 : x ∈ E2 <;> by_cases h3 : x ∈ E3 <;> by_cases h4 : x ∈ E4 <;> by_cases h5 : x ∈ E5 <;>
      simp [Finset.mem_union, Finset.mem_sdiff, h2, h3, h4, h5]
  rw [hunion]
  have hd_a : Disjoint (E2 ∪ (E3 \ E2) ∪ (E4 \ (E2 ∪ E3))) (E5 \ (E2 ∪ E3 ∪ E4)) := by
    rw [Finset.disjoint_left]
    intro x hx hx5
    have hx5not := (Finset.mem_sdiff.mp hx5).2
    apply hx5not
    rcases Finset.mem_union.mp hx with hx' | hx'
    · rcases Finset.mem_union.mp hx' with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hx').1
  have hd_b : Disjoint (E2 ∪ (E3 \ E2)) (E4 \ (E2 ∪ E3)) := by
    rw [Finset.disjoint_left]
    intro x hx hx4
    have hx4not := (Finset.mem_sdiff.mp hx4).2
    apply hx4not
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
  have hd_c : Disjoint E2 (E3 \ E2) := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    exact (Finset.mem_sdiff.mp hx3).2 hx2
  rw [Finset.card_union_of_disjoint hd_a, Finset.card_union_of_disjoint hd_b,
    Finset.card_union_of_disjoint hd_c, h2, hP2, hP3, hP4]


/-- Bad parameter 5-sets: those containing a symmetric pair for c = 2,3,4,5. Count is 25982. -/
lemma bad_param_card :
    ((T37.powersetCard 5).filter (fun Y =>
      ({2, -2} : Finset ℤ) ⊆ Y ∨ ({3, -3} : Finset ℤ) ⊆ Y ∨
      ({4, -4} : Finset ℤ) ⊆ Y ∨ ({5, -5} : Finset ℤ) ⊆ Y)).card = 25982 := by
  -- families E_c
  set E2 : Finset (Finset ℤ) := (T37.powersetCard 5).filter (fun Y => ({2, -2} : Finset ℤ) ⊆ Y) with hE2
  set E3 : Finset (Finset ℤ) := (T37.powersetCard 5).filter (fun Y => ({3, -3} : Finset ℤ) ⊆ Y) with hE3
  set E4 : Finset (Finset ℤ) := (T37.powersetCard 5).filter (fun Y => ({4, -4} : Finset ℤ) ⊆ Y) with hE4
  set E5 : Finset (Finset ℤ) := (T37.powersetCard 5).filter (fun Y => ({5, -5} : Finset ℤ) ⊆ Y) with hE5
  have hT : T37.card = 37 := card_T37
  have hm2 : (2 : ℤ) ∈ T37 := by decide
  have hm2n : (-2 : ℤ) ∈ T37 := by decide
  have hm3 : (3 : ℤ) ∈ T37 := by decide
  have hm3n : (-3 : ℤ) ∈ T37 := by decide
  have hm4 : (4 : ℤ) ∈ T37 := by decide
  have hm4n : (-4 : ℤ) ∈ T37 := by decide
  have hm5 : (5 : ℤ) ∈ T37 := by decide
  have hm5n : (-5 : ℤ) ∈ T37 := by decide
  have h2c : E2.card = 6545 := pair_five_card T37 hT 2 hm2 hm2n (by norm_num)
  have h3c : E3.card = 6545 := pair_five_card T37 hT 3 hm3 hm3n (by norm_num)
  have h4c : E4.card = 6545 := pair_five_card T37 hT 4 hm4 hm4n (by norm_num)
  have h5c : E5.card = 6545 := pair_five_card T37 hT 5 hm5 hm5n (by norm_num)
  have hinter : ∀ c d : ℤ, c ∈ T37 → -c ∈ T37 → d ∈ T37 → -d ∈ T37 →
      c ≠ -c → d ≠ -d → c ≠ d → c ≠ -d → -c ≠ d → -c ≠ -d →
      (((T37.powersetCard 5).filter (fun Y => ({c, -c} : Finset ℤ) ⊆ Y)) ∩
        ((T37.powersetCard 5).filter (fun Y => ({d, -d} : Finset ℤ) ⊆ Y))).card = 33 := by
    intro c d hc1 hc2 hd1 hd2 hcc hdd hcd hcd2 hcd3 hcd4
    have heq : ((T37.powersetCard 5).filter (fun Y => ({c, -c} : Finset ℤ) ⊆ Y)) ∩
        ((T37.powersetCard 5).filter (fun Y => ({d, -d} : Finset ℤ) ⊆ Y))
        = (T37.powersetCard 5).filter (fun Y => ({c, -c} : Finset ℤ) ⊆ Y ∧ ({d, -d} : Finset ℤ) ⊆ Y) := by
      apply Finset.Subset.antisymm
      · intro Y hY
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hY
        rw [Finset.mem_filter]
        exact ⟨hY.1.1, hY.1.2, hY.2.2⟩
      · intro Y hY
        rw [Finset.mem_filter] at hY
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨hY.1, hY.2.1⟩, hY.1, hY.2.2⟩
    rw [heq]
    exact pair_pair_card T37 hT c d hc1 hc2 hd1 hd2 hcc hdd hcd hcd2 hcd3 hcd4
  have h23 : (E2 ∩ E3).card = 33 := hinter 2 3 hm2 hm2n hm3 hm3n (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : (E2 ∩ E4).card = 33 := hinter 2 4 hm2 hm2n hm4 hm4n (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : (E2 ∩ E5).card = 33 := hinter 2 5 hm2 hm2n hm5 hm5n (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h34 : (E3 ∩ E4).card = 33 := hinter 3 4 hm3 hm3n hm4 hm4n (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 : (E3 ∩ E5).card = 33 := hinter 3 5 hm3 hm3n hm5 hm5n (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h45 : (E4 ∩ E5).card = 33 := hinter 4 5 hm4 hm4n hm5 hm5n (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htriple : ∀ c d e : ℤ, c ∈ T37 → -c ∈ T37 → d ∈ T37 → -d ∈ T37 → e ∈ T37 → -e ∈ T37 →
      c ≠ -c → d ≠ -d → e ≠ -e → c ≠ d → c ≠ -d → -c ≠ d → -c ≠ -d → c ≠ e → c ≠ -e → -c ≠ e → -c ≠ -e → d ≠ e → d ≠ -e → -d ≠ e → -d ≠ -e →
      (((T37.powersetCard 5).filter (fun Y => ({c, -c} : Finset ℤ) ⊆ Y)) ∩
        (((T37.powersetCard 5).filter (fun Y => ({d, -d} : Finset ℤ) ⊆ Y)) ∩
          ((T37.powersetCard 5).filter (fun Y => ({e, -e} : Finset ℤ) ⊆ Y)))) = ∅ := by
    intro c d e hc1 hc2 hd1 hd2 he1 he2 hcc hdd hee hcd hcd2 hcd3 hcd4 hce hce2 hce3 hce4 hde hde2 hde3 hde4
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Y hY
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_powersetCard] at hY
    obtain ⟨⟨⟨hsub, hcard⟩, hp1⟩, ⟨-, hp2⟩, ⟨-, hp3⟩⟩ := hY
    -- Y has card 5 but contains 6 distinct elements ±c,±d,±e
    have h6sub : ({c, -c, d, -d, e, -e} : Finset ℤ) ⊆ Y := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp1 (by simp)
      · exact hp1 (by simp)
      · exact hp2 (by simp)
      · exact hp2 (by simp)
      · exact hp3 (by simp)
      · exact hp3 (by simp)
    have h6card : ({c, -c, d, -d, e, -e} : Finset ℤ).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hcc, hcd, hcd2, hce, hce2]),
        Finset.card_insert_of_notMem (by simp [hcd3, hcd4, hce3, hce4]),
        Finset.card_insert_of_notMem (by simp [hdd, hde, hde2]),
        Finset.card_insert_of_notMem (by simp [hde3, hde4]),
        Finset.card_insert_of_notMem (by simp [hee]),
        Finset.card_singleton]
    have hle := Finset.card_le_card h6sub
    rw [h6card, hcard] at hle
    omega
  have ht234 : E2 ∩ E3 ∩ E4 = ∅ := by
    have h := htriple 2 3 4 hm2 hm2n hm3 hm3n hm4 hm4n
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [Finset.inter_assoc]
    exact h
  have ht235 : E2 ∩ E3 ∩ E5 = ∅ := by
    have h := htriple 2 3 5 hm2 hm2n hm3 hm3n hm5 hm5n
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [Finset.inter_assoc]
    exact h
  have ht245 : E2 ∩ E4 ∩ E5 = ∅ := by
    have h := htriple 2 4 5 hm2 hm2n hm4 hm4n hm5 hm5n
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [Finset.inter_assoc]
    exact h
  have ht345 : E3 ∩ E4 ∩ E5 = ∅ := by
    have h := htriple 3 4 5 hm3 hm3n hm4 hm4n hm5 hm5n
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [Finset.inter_assoc]
    exact h
  have hunion_eq : (T37.powersetCard 5).filter (fun Y =>
      ({2, -2} : Finset ℤ) ⊆ Y ∨ ({3, -3} : Finset ℤ) ⊆ Y ∨
      ({4, -4} : Finset ℤ) ⊆ Y ∨ ({5, -5} : Finset ℤ) ⊆ Y) = E2 ∪ E3 ∪ E4 ∪ E5 := by
    apply Finset.Subset.antisymm
    · intro Y hY
      rw [Finset.mem_filter] at hY
      obtain ⟨hmem, hdisj⟩ := hY
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      rcases hdisj with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hmem, h⟩)))
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hmem, h⟩)))
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hmem, h⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, h⟩)
    · intro Y hY
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp hY with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · have hm := (Finset.mem_filter.mp h).1
            have hd := (Finset.mem_filter.mp h).2
            exact ⟨hm, Or.inl hd⟩
          · have hm := (Finset.mem_filter.mp h).1
            have hd := (Finset.mem_filter.mp h).2
            exact ⟨hm, Or.inr (Or.inl hd)⟩
        · have hm := (Finset.mem_filter.mp h).1
          have hd := (Finset.mem_filter.mp h).2
          exact ⟨hm, Or.inr (Or.inr (Or.inl hd))⟩
      · have hm := (Finset.mem_filter.mp h).1
        have hd := (Finset.mem_filter.mp h).2
        exact ⟨hm, Or.inr (Or.inr (Or.inr hd))⟩
  rw [hunion_eq]
  exact union_card_four E2 E3 E4 E5 h2c h3c h4c h5c h23 h24 h25 h34 h35 h45 ht234 ht235 ht245 ht345

/-- Injectivity of the parameter-to-point map on integers. -/
lemma pt_int_injective : Function.Injective (fun t : ℤ => pt (t : ℝ)) := by
  intro a b h
  have h2 := pt_injective h
  exact_mod_cast h2

/-- Image of a finset under pt has the same card. -/
lemma card_image_pt (S : Finset ℤ) : (S.image (fun t : ℤ => pt (t : ℝ))).card = S.card :=
  Finset.card_image_of_injective _ pt_int_injective

/-- The image map on finite sets is injective. -/
lemma image5_injective : Function.Injective (fun Y : Finset ℤ => Y.image (fun t : ℤ => pt (t : ℝ))) := by
  intro Y1 Y2 h
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have hximg : pt (x : ℝ) ∈ Y2.image (fun t : ℤ => pt (t : ℝ)) := by
      have hmem : pt (x : ℝ) ∈ Y1.image (fun t : ℤ => pt (t : ℝ)) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have heq : Y1.image (fun t : ℤ => pt (t : ℝ)) = Y2.image (fun t : ℤ => pt (t : ℝ)) := h
      rw [heq] at hmem
      exact hmem
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hximg
    have hxy : (x : ℝ) = (y : ℝ) := pt_injective hyx.symm
    have hxy2 : x = y := by exact_mod_cast hxy
    subst hxy2
    exact hy
  · have hcard : Y1.card = Y2.card := by
      have hc := congrArg Finset.card h
      rwa [card_image_pt, card_image_pt] at hc
    exact le_of_eq hcard.symm

lemma mem_T37_of_mem {S : Finset ℤ} (hS : S ⊆ T37) {t : ℤ} (ht : t ∈ S) : t ∈ T37 := hS ht

lemma two_mem_T37 : (2 : ℤ) ∈ T37 := by
  simp only [T37, Finset.mem_insert, Finset.mem_singleton]
  tauto
lemma three_mem_T37 : (3 : ℤ) ∈ T37 := by
  simp only [T37, Finset.mem_insert, Finset.mem_singleton]
  tauto
lemma four_mem_T37 : (4 : ℤ) ∈ T37 := by
  simp only [T37, Finset.mem_insert, Finset.mem_singleton]
  tauto
lemma five_mem_T37 : (5 : ℤ) ∈ T37 := by
  simp only [T37, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Bad point 5-sets contain the images of bad parameter 5-sets, preserving count. -/
lemma bad_point_card_ge :
    25982 ≤ ((X37.powersetCard 5).filter (fun Y =>
      ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)).card := by
  -- Step 1: every bad parameter 5-set gives a bad point 5-set via image.
  have hsubset : ((T37.powersetCard 5).filter (fun Y =>
      ({2, -2} : Finset ℤ) ⊆ Y ∨ ({3, -3} : Finset ℤ) ⊆ Y ∨
      ({4, -4} : Finset ℤ) ⊆ Y ∨ ({5, -5} : Finset ℤ) ⊆ Y)).image
        (fun Y : Finset ℤ => Y.image (fun t : ℤ => pt (t : ℝ)))
      ⊆ (X37.powersetCard 5).filter (fun Y =>
        ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
          T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
            Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r) := by
    intro Z hZ
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hZ
    have hYf := Finset.mem_filter.mp hY
    have hYpc := Finset.mem_powersetCard.mp hYf.1
    have hYsub : Y ⊆ T37 := hYpc.1
    have hYcard : Y.card = 5 := hYpc.2
    have hbad := hYf.2
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      constructor
      · intro p hp
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
        rw [mem_X37]
        exact ⟨t, hYsub ht, rfl⟩
      · rw [card_image_pt, hYcard]
    · -- witness triples: from the symmetric pair ±c0 in Y pick c0, then two further distinct params from Y
      obtain ⟨c0, hc0mem, hc0pair, hc0ne0⟩ : ∃ c0 : ℤ, c0 ∈ Y ∧ ({c0, -c0} : Finset ℤ) ⊆ Y ∧ (c0 : ℝ) ≠ 0 := by
        rcases hbad with h | h | h | h
        · exact ⟨2, h (by simp), h, by norm_num⟩
        · exact ⟨3, h (by simp), h, by norm_num⟩
        · exact ⟨4, h (by simp), h, by norm_num⟩
        · exact ⟨5, h (by simp), h, by norm_num⟩
      have hpaircard : ({c0, -c0} : Finset ℤ).card = 2 := by
        rw [Finset.card_pair]
        intro hcc
        have hccR : (c0 : ℝ) = -(c0 : ℝ) := by exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) hcc
        have : (c0 : ℝ) = 0 := by linarith [hccR]
        exact hc0ne0 this
      have hremcard : (Y \ {c0, -c0}).card = 3 := by
        have h3 := Finset.card_sdiff_of_subset hc0pair
        rw [hYcard, hpaircard] at h3
        omega
      obtain ⟨a, b, c, hab, hac, hbc, hs3⟩ := Finset.card_eq_three.mp hremcard
      have haY : a ∈ Y \ {c0, -c0} := by rw [hs3]; simp
      have hbY : b ∈ Y \ {c0, -c0} := by rw [hs3]; simp
      have haY' : a ∈ Y := (Finset.mem_sdiff.mp haY).1
      have hbY' : b ∈ Y := (Finset.mem_sdiff.mp hbY).1
      have ha_not : a ≠ c0 ∧ a ≠ -c0 := by
        have h := (Finset.mem_sdiff.mp haY).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact h
      have hb_not : b ≠ c0 ∧ b ≠ -c0 := by
        have h := (Finset.mem_sdiff.mp hbY).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact h
      have ha0 : (a : ℝ) ≠ 0 := by
        have ht := hYsub haY'
        have h2 := (mem_T37 ht).2.1
        exact_mod_cast h2
      have hb0 : (b : ℝ) ≠ 0 := by
        have ht := hYsub hbY'
        have h2 := (mem_T37 ht).2.1
        exact_mod_cast h2
      have hc0ne : (-c0 : ℝ) ≠ 0 := neg_ne_zero.mpr hc0ne0
      -- triples in point image: T = {pt a, pt b, pt c0}, T' = {pt a, pt b, pt (-c0)}
      obtain ⟨r, hr1, hr2⟩ := shared_edge_witness (a : ℝ) (b : ℝ) (c0 : ℝ) ha0 hb0 hc0ne0
      refine ⟨{pt (a : ℝ), pt (b : ℝ), pt (c0 : ℝ)}, ?_, {pt (a : ℝ), pt (b : ℝ), pt ((-c0 : ℤ) : ℝ)}, ?_, ?_, ?_, r, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        constructor
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨a, haY', rfl⟩
          · exact Finset.mem_image.mpr ⟨b, hbY', rfl⟩
          · exact Finset.mem_image.mpr ⟨c0, hc0mem, rfl⟩
        · have hcard3 : ({pt (a : ℝ), pt (b : ℝ), pt (c0 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
            have e1 : pt (a : ℝ) ∉ ({pt (b : ℝ), pt (c0 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_⟩
              · intro h; apply hab; exact pt_int_injective h
              · intro h; apply ha_not.1; exact pt_int_injective h
            have e2 : pt (b : ℝ) ∉ ({pt (c0 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
              simp only [Finset.mem_singleton]
              intro h; apply hb_not.1; exact pt_int_injective h
            rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2, Finset.card_singleton]
          exact hcard3
      · rw [Finset.mem_powersetCard]
        constructor
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨a, haY', rfl⟩
          · exact Finset.mem_image.mpr ⟨b, hbY', rfl⟩
          · have hnegmem : -c0 ∈ Y := hc0pair (by simp)
            have hcast : pt (((-c0 : ℤ) : ℝ)) = pt ((-c0 : ℤ) : ℝ) := rfl
            rw [hcast]
            exact Finset.mem_image.mpr ⟨-c0, hnegmem, rfl⟩
        · have hcard3 : ({pt (a : ℝ), pt (b : ℝ), pt ((-c0 : ℤ) : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
            have e1 : pt (a : ℝ) ∉ ({pt (b : ℝ), pt ((-c0 : ℤ) : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_⟩
              · intro h; apply hab; exact pt_int_injective h
              · intro h
                have h2 : a = -c0 := pt_int_injective h
                exact ha_not.2 h2
            have e2 : pt (b : ℝ) ∉ ({pt ((-c0 : ℤ) : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
              simp only [Finset.mem_singleton]
              intro h
              have h2 : b = -c0 := pt_int_injective h
              exact hb_not.2 h2
            rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2, Finset.card_singleton]
          exact hcard3
      · intro hEq
        have hpt : pt (c0 : ℝ) ∈ ({pt (a : ℝ), pt (b : ℝ), pt ((-c0 : ℤ) : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
          rw [← hEq]
          simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
        rcases hpt with h | h | h
        · have : c0 = a := pt_int_injective h
          exact ha_not.1 this.symm
        · have : c0 = b := pt_int_injective h
          exact hb_not.1 this.symm
        · have h2 : c0 = -c0 := pt_int_injective h
          have hccR : (c0 : ℝ) = -(c0 : ℝ) := by exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) h2
          have : (c0 : ℝ) = 0 := by linarith [hccR]
          exact hc0ne0 this
      · have hinter : ({pt (a : ℝ), pt (b : ℝ), pt (c0 : ℝ)} ∩ {pt (a : ℝ), pt (b : ℝ), pt ((-c0 : ℤ) : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2)))
            = {pt (a : ℝ), pt (b : ℝ)} := by
          ext p
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            rcases h1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rcases h2 with h | h | h
              · have : c0 = a := pt_int_injective h
                exact absurd this.symm ha_not.1
              · have : c0 = b := pt_int_injective h
                exact absurd this.symm hb_not.1
              · have h2 : c0 = -c0 := pt_int_injective h
                have hccR : (c0 : ℝ) = -(c0 : ℝ) := by exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) h2
                have : (c0 : ℝ) = 0 := by linarith [hccR]
                exact absurd this hc0ne0
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        rw [hinter]
        have e1 : pt (a : ℝ) ∉ ({pt (b : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
          simp only [Finset.mem_singleton]
          intro h; apply hab; exact pt_int_injective h
        rw [Finset.card_insert_of_notMem e1, Finset.card_singleton]
      · exact hr1
      · have hcast : ((-c0 : ℤ) : ℝ) = -(c0 : ℝ) := by simp
        rw [hcast]
        exact hr2
  have hcard_image : (((T37.powersetCard 5).filter (fun Y =>
      ({2, -2} : Finset ℤ) ⊆ Y ∨ ({3, -3} : Finset ℤ) ⊆ Y ∨
      ({4, -4} : Finset ℤ) ⊆ Y ∨ ({5, -5} : Finset ℤ) ⊆ Y)).image
        (fun Y : Finset ℤ => Y.image (fun t : ℤ => pt (t : ℝ)))).card = 25982 := by
    rw [Finset.card_image_of_injective _ image5_injective, bad_param_card]
  have hle := Finset.card_le_card hsubset
  rw [hcard_image] at hle
  exact hle

end OMA.Erdos827R3H2Disproof

/-- Final disproof of the shared-edge counting hypothesis H2. -/
theorem OMA.disproof : ¬ (OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.H2) := by
  intro hH2
  have hle := hH2 OMA.Erdos827R3H2Disproof.X37 OMA.Erdos827R3H2Disproof.card_X37
    OMA.Erdos827R3H2Disproof.X37_general
  have hge := OMA.Erdos827R3H2Disproof.bad_point_card_ge
  omega
