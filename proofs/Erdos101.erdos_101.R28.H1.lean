import OMAReductions.R_Erdos101_erdos_101_R28

/-!
# Step Erdos101.erdos_101.R28.H1

There is a linear functional `p ↦ p 0 + c * p 1` that is injective on `S`; ordering the four
points of every four-point line by this functional gives the canonical betweenness quadruple
`q₀ < q₁ < q₂ < q₃` with `q₁`, `q₂` strictly between `q₀` and `q₃`.

The generic `c` is chosen larger than the sum of the absolute values of the finitely many
collinear-blocking slopes, so no two points of `S` share a functional value.
-/

namespace OMA.Erdos101R28

open scoped Classical Finset BigOperators EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R28 (four_points line_through)

noncomputable section

/-- Coordinate formula for the affine line map. -/
lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

/-- The linear functional used for the ordering. -/
def fun_ (c : ℝ) (p : ℝ²) : ℝ := p 0 + c * p 1

/-- The finite set of values of `c` that would make the functional collide on two points of `S`. -/
def badSet (S : Finset ℝ²) : Finset ℝ :=
  (S.product S).filter (fun pq : ℝ² × ℝ² => pq.1 ≠ pq.2 ∧ pq.1 1 ≠ pq.2 1) |>.image
    (fun pq : ℝ² × ℝ² => -((pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))

/-- A value of `c` that is larger in absolute value than every bad value. -/
def goodC (S : Finset ℝ²) : ℝ := 1 + (badSet S).sum (fun t => |t|)

lemma abs_lt_goodC {S : Finset ℝ²} {t : ℝ} (ht : t ∈ badSet S) : |t| < goodC S := by
  have hle : |t| ≤ (badSet S).sum (fun u => |u|) :=
    Finset.single_le_sum (f := fun u => |u|) (fun i _ => abs_nonneg i) ht
  unfold goodC
  linarith

/-- The functional `fun_ c` is injective on `S` for the generic `c`. -/
lemma fun_injOn (S : Finset ℝ²) :
    Set.InjOn (fun_ (goodC S)) (S : Set ℝ²) := by
  intro p hp q hq he
  by_contra hne
  have h1 : p 1 ≠ q 1 := by
    intro h
    apply hne
    have hp0 : p 0 + goodC S * p 1 = q 0 + goodC S * p 1 := by
      simpa [fun_, h] using he
    have h0 : p 0 = q 0 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h
  have ht : -((p 0 - q 0) / (p 1 - q 1)) ∈ badSet S := by
    have hmem : (p, q) ∈ S.product S := Finset.mem_product.mpr ⟨hp, hq⟩
    have hpred : (p, q).1 ≠ (p, q).2 ∧ (p, q).1 1 ≠ (p, q).2 1 := ⟨hne, h1⟩
    have hfil : (p, q) ∈ (S.product S).filter
        (fun pq : ℝ² × ℝ² => pq.1 ≠ pq.2 ∧ pq.1 1 ≠ pq.2 1) :=
      Finset.mem_filter.mpr ⟨hmem, hpred⟩
    exact Finset.mem_image.mpr ⟨(p, q), hfil, rfl⟩
  have hlt : |(-((p 0 - q 0) / (p 1 - q 1)))| < goodC S := abs_lt_goodC ht
  have htc : -((p 0 - q 0) / (p 1 - q 1)) < goodC S := by
    have h2 : |((p 0 - q 0) / (p 1 - q 1))| < goodC S := by simpa using hlt
    exact lt_of_le_of_lt (neg_le_abs _) h2
  have hnec : goodC S - (-((p 0 - q 0) / (p 1 - q 1))) ≠ 0 := by linarith
  simp only [fun_] at he
  have heq : (p 0 - q 0) + goodC S * (p 1 - q 1) = 0 := by nlinarith [he]
  have hdiv : ((p 0 - q 0) / (p 1 - q 1)) * (p 1 - q 1) = p 0 - q 0 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr h1)
  have hmul : (goodC S - (-((p 0 - q 0) / (p 1 - q 1)))) * (p 1 - q 1) = 0 := by
    nlinarith [heq, hdiv]
  exact (mul_ne_zero hnec (sub_ne_zero.mpr h1)) hmul

/-- Affineness of the functional along a line. -/
lemma fun_lineMap (c : ℝ) (a b : ℝ²) (t : ℝ) :
    fun_ c (AffineMap.lineMap a b t) = (1 - t) * fun_ c a + t * fun_ c b := by
  simp only [fun_, lineMap_coord]
  ring

end

end OMA.Erdos101R28

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R28.H1 := by
  classical
  intro S B hB
  have hkey := OMA.Erdos101R28.fun_injOn S
  -- For every line pick the four points of `S ∩ L` ordered by the functional.
  have exists_tuple : ∀ L : AffineSubspace ℝ ℝ², ∃ p : Fin 4 → ℝ²,
      (L ∈ B →
        S.filter (fun q => q ∈ L) = {p 0, p 1, p 2, p 3} ∧
        OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0) <
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 1) ∧
        OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 1) <
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 2) ∧
        OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 2) <
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 3) ∧
        ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
          AffineMap.lineMap (p 0) (p 3) t₁ = p 1 ∧
          AffineMap.lineMap (p 0) (p 3) t₂ = p 2) := by
    intro L
    by_cases hL : L ∈ B
    · let Fl : Finset ℝ² := S.filter (fun q => q ∈ L)
      have hFl : Fl.card = 4 := OMA.R_Erdos101_erdos_101_R28.four_points (hB L hL)
      let Gl : Finset ℝ := Fl.image (OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S))
      have hinj : Set.InjOn (OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S)) (Fl : Set ℝ²) :=
        Set.InjOn.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1) hkey
      have hGl : Gl.card = 4 := by
        rw [Finset.card_image_of_injOn hinj, hFl]
      let e : Fin 4 → ℝ := fun i => Gl.orderEmbOfFin hGl i
      have he_mem : ∀ i : Fin 4, e i ∈ Gl := fun i =>
        Finset.orderEmbOfFin_mem Gl hGl i
      have hex : ∀ i : Fin 4, ∃ q : ℝ², q ∈ Fl ∧
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) q = e i := fun i =>
        Finset.mem_image.mp (he_mem i)
      choose p hp using hex
      -- the four chosen points are the four points of the line
      have hinjp : Function.Injective p := by
        intro i j hij
        have heij : e i = e j := by rw [← (hp i).2, ← (hp j).2, hij]
        exact (Gl.orderEmbOfFin hGl).injective heij
      have himgcard : (Finset.univ.image p).card = 4 := by
        rw [Finset.card_image_of_injective _ hinjp]
        simp
      have hsub : Finset.univ.image p ⊆ Fl := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact (hp i).1
      have himg : Fl = Finset.univ.image p := by
        symm
        exact Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hFl, himgcard]))
      have hlit : (Finset.univ.image p : Finset ℝ²) = {p 0, p 1, p 2, p 3} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      have h01 : e 0 < e 1 := (Gl.orderEmbOfFin hGl).lt_iff_lt.mpr (by decide)
      have h12 : e 1 < e 2 := (Gl.orderEmbOfFin hGl).lt_iff_lt.mpr (by decide)
      have h23 : e 2 < e 3 := (Gl.orderEmbOfFin hGl).lt_iff_lt.mpr (by decide)
      have hF01 : OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0) <
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 1) := by
        rw [(hp 0).2, (hp 1).2]; exact h01
      have hF12 : OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 1) <
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 2) := by
        rw [(hp 1).2, (hp 2).2]; exact h12
      have hF23 : OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 2) <
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 3) := by
        rw [(hp 2).2, (hp 3).2]; exact h23
      have hF13 : OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 1) <
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 3) := lt_trans hF12 hF23
      -- the points lie on the same line and `p 0 ≠ p 3`
      have hp3ne : p 0 ≠ p 3 := by
        intro h
        have : e 0 = e 3 := by rw [← (hp 0).2, ← (hp 3).2, h]
        exact (ne_of_lt (lt_trans h01 (lt_trans h12 h23))) this
      have hm0L : p 0 ∈ L := (Finset.mem_filter.mp (hp 0).1).2
      have hm1L : p 1 ∈ L := (Finset.mem_filter.mp (hp 1).1).2
      have hm2L : p 2 ∈ L := (Finset.mem_filter.mp (hp 2).1).2
      have hm3L : p 3 ∈ L := (Finset.mem_filter.mp (hp 3).1).2
      have hline : L = line[ℝ, p 0, p 3] :=
        (OMA.R_Erdos101_erdos_101_R28.line_through (hB L hL) hm0L hm3L hp3ne).symm
      have h1line : p 1 ∈ line[ℝ, p 0, p 3] := by
        rwa [hline] at hm1L
      have h2line : p 2 ∈ line[ℝ, p 0, p 3] := by
        rwa [hline] at hm2L
      obtain ⟨t₁, ht₁⟩ :=
        (mem_affineSpan_pair_iff_exists_lineMap_eq (p₁ := p 0) (p₂ := p 3)).mp h1line
      obtain ⟨t₂, ht₂⟩ :=
        (mem_affineSpan_pair_iff_exists_lineMap_eq (p₁ := p 0) (p₂ := p 3)).mp h2line
      have hf1 : (1 - t₁) * OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0) +
          t₁ * OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 3) =
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 1) := by
        rw [← ht₁, OMA.Erdos101R28.fun_lineMap]
      have hf2 : (1 - t₂) * OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0) +
          t₂ * OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 3) =
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 2) := by
        rw [← ht₂, OMA.Erdos101R28.fun_lineMap]
      have hden : 0 < OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 3) -
          OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0) := by linarith
      have ht₁eq : t₁ = (OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 1) -
            OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0)) /
          (OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 3) -
            OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0)) := by
        apply (eq_div_iff hden.ne').mpr
        nlinarith [hf1]
      have ht₂eq : t₂ = (OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 2) -
            OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0)) /
          (OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 3) -
            OMA.Erdos101R28.fun_ (OMA.Erdos101R28.goodC S) (p 0)) := by
        apply (eq_div_iff hden.ne').mpr
        nlinarith [hf2]
      have hpos1 : 0 < t₁ := by
        rw [ht₁eq]
        exact div_pos (by linarith) hden
      have hpos2 : 0 < t₂ := by
        rw [ht₂eq]
        exact div_pos (by linarith) hden
      have hlt12 : t₁ < t₂ := by
        rw [ht₁eq, ht₂eq]
        exact div_lt_div_of_pos_right (by linarith) hden
      have hlt23 : t₂ < 1 := by
        rw [ht₂eq]
        exact (div_lt_one hden).mpr (by linarith)
      refine ⟨p, fun _ => ⟨?_, hF01, hF12, hF23, ?_⟩⟩
      · change Fl = {p 0, p 1, p 2, p 3}
        rw [himg, hlit]
      · exact ⟨t₁, t₂, hpos1, hlt12, hlt23, ht₁, ht₂⟩
    · exact ⟨fun _ => 0, fun h => absurd h hL⟩
  choose p hp using exists_tuple
  refine ⟨OMA.Erdos101R28.goodC S, (fun L => p L 0), (fun L => p L 1),
    (fun L => p L 2), (fun L => p L 3), hkey, ?_⟩
  intro L hL
  simpa [OMA.Erdos101R28.fun_] using hp L hL
