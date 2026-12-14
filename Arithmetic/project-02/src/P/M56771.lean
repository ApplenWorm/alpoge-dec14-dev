import Mathlib

namespace w439130.w705092.v262492.w051322

private lemma w173262 (i : Fin 3) (t : ℝ) : ‖(Pi.single i t : Fin 3 → ℝ)‖ = |t| := by
  rw [← Real.norm_eq_abs]
  exact Pi.norm_single (G := fun _ : Fin 3 => ℝ) t

private lemma w951091 (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z + Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← w173262 i t]
  exact norm_add_le z _

private lemma w901180 (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z - Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← w173262 i t]
  exact norm_sub_le z _

private lemma w874753 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem w724810 {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {D : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {δ r l : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hl : 1 ≤ l) (w381090 : 1 ≤ min r 1 / 2 * l * δ)
    (w573582 : 2 * (1 + c) ≤ r * l)
    (hE : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    {y : Fin 3 → ℝ} (hy : ‖y - l • x‖ ≤ 1) {h h' b' : ℝ} {b : Fin 3 → ℝ}
    (h1 : v (y - Pi.single 0 l⁻¹) ≤ h') (h2 : ∀ t, h' + t * b' ≤ v (y + Pi.single 0 t))
    (h3 : h' + c * b' ≤ h) (h4 : ∀ i t, h + t * b i ≤ v (y + Pi.single 0 (c : ℝ) + Pi.single i t)) :
    l ^ n * (c * D (Pi.single 0 1) - (1 + c) * (‖D‖ + 4) * δ) ≤
        h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ∧
      h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ≤ l ^ n * (c * D (Pi.single 0 1) + (1 + c) * δ) ∧
      ∀ i, |b i - l ^ n * D (Pi.single i 1)| ≤ l ^ n * ((2 + c + (1 + c) * (‖D‖ + 4)) * δ) := by
  set τ := min r 1 / 2 with w357142
  set e := y - l • x with w768611
  set G := ‖D‖ with w281082
  set L := l ^ n with w842274
  set P := l ^ (n + 1) with w799076
  set V := v x with w885043
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have w308160 : 0 < l := by linarith
  have w262360 : 0 < L := pow_pos w308160 n
  have w736210 : 0 ≤ G := norm_nonneg D
  have w551961 : 0 < τ := by
    have : 0 < min r 1 := lt_min hr one_pos
    linarith
  have w709234 : τ ≤ r / 2 := by
    have : min r 1 ≤ r := min_le_left r 1
    linarith
  have hτ1 : τ ≤ 1 / 2 := by
    have : min r 1 ≤ 1 := min_le_right r 1
    linarith
  set u := τ * l with w657862
  have hu0 : 0 < u := mul_pos w551961 w308160
  have w971281 : 1 ≤ u * δ := by rw [w657862]; linarith
  have hu1 : 1 ≤ u := by nlinarith
  have w682870 : 2 ≤ r * l := by nlinarith
  have w860678 : u ≤ r * l / 2 := by
    rw [w657862]
    have := mul_le_mul_of_nonneg_right w709234 w308160.le
    linarith
  have w186590 : 0 < l⁻¹ := inv_pos.mpr w308160
  have w463250 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have w568199 : l⁻¹ ≤ δ := by
    have h' : l⁻¹ ≤ τ * δ := by
      rw [inv_le_iff_one_le_mul₀ w308160]
      nlinarith
    nlinarith
  have hbound : ∀ z, |D z| ≤ G * ‖z‖ := fun z => by
    simpa [Real.norm_eq_abs] using D.le_opNorm z
  have hgi : ∀ i, |D (Pi.single i 1)| ≤ G := fun i => by
    have := hbound (Pi.single i 1)
    rwa [w173262, abs_one, mul_one] at this
  have w112245 : |D e| ≤ G := by
    have := hbound e
    nlinarith [norm_nonneg e]
  have w800715 : ∀ z, ‖z‖ ≤ r * l → P * V + L * D z - δ * L * ‖z‖ ≤ v (l • x + z) := fun z hz => by
    have := (abs_le.mp (hE z hz)).1
    linarith
  have w324326 : ∀ z, ‖z‖ ≤ r * l → v (l • x + z) ≤ P * V + L * D z + δ * L * ‖z‖ := fun z hz => by
    have := (abs_le.mp (hE z hz)).2
    linarith
  have hy' : y = l • x + e := by rw [w768611]; abel
  set w586492 := D (Pi.single 0 1) with w627961
  have hv1 : P * V + L * D e - L * (l⁻¹ * w586492) - 2 * δ * L ≤ v (y - Pi.single 0 l⁻¹) := by
    have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
      have := w901180 e 0 l⁻¹
      rw [abs_of_pos w186590] at this
      linarith
    have := w800715 (e - Pi.single 0 l⁻¹) (by linarith)
    rw [map_sub, w874753] at this
    have w167635 : l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ := by rw [hy']; abel
    rw [w167635] at this
    have : δ * L * ‖e - Pi.single 0 l⁻¹‖ ≤ δ * L * 2 :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have w291978 : v (y + Pi.single 0 (-u)) ≤ P * V + L * D e - L * (u * w586492) + δ * L * (1 + u) := by
    have hz : ‖e + Pi.single 0 (-u)‖ ≤ 1 + u := by
      have := w951091 e 0 (-u)
      rw [abs_neg, abs_of_pos hu0] at this
      linarith
    have := w324326 (e + Pi.single 0 (-u)) (by linarith)
    rw [map_add, w874753] at this
    have w167635 : l • x + (e + Pi.single 0 (-u)) = y + Pi.single 0 (-u) := by rw [hy']; abel
    rw [w167635] at this
    have : δ * L * ‖e + Pi.single 0 (-u)‖ ≤ δ * L * (1 + u) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    nlinarith
  have hb' : L * (w586492 - (G + 4) * δ) ≤ b' := by
    have h2' := h2 (-u)
    have key : u * (L * (w586492 - (G + 4) * δ)) ≤ u * b' := by
      have hg0 : l⁻¹ * w586492 ≤ G := by
        have h' : l⁻¹ * w586492 ≤ l⁻¹ * |w586492| := mul_le_mul_of_nonneg_left (le_abs_self w586492) w186590.le
        have h'' : l⁻¹ * |w586492| ≤ 1 * G := mul_le_mul w463250 (hgi 0) (abs_nonneg _) zero_le_one
        linarith
      have w137697 : L * (u * w586492) - L * (l⁻¹ * w586492) - δ * L * (3 + u) ≤ u * b' := by linarith
      have w626430 : L * (G + 3) ≤ L * ((G + 3) * (u * δ)) := by
        apply mul_le_mul_of_nonneg_left _ w262360.le
        exact le_mul_of_one_le_right (by linarith) w971281
      have w859586 : L * (l⁻¹ * w586492) ≤ L * G := mul_le_mul_of_nonneg_left hg0 w262360.le
      have w191601 : δ * L ≤ 1 * L := mul_le_mul_of_nonneg_right hδ1 w262360.le
      linarith
    exact le_of_mul_le_mul_left key hu0
  have w965036 : L * (c * w586492 - (1 + c) * (G + 4) * δ) ≤ h - P * V - L * D e := by
    have hg0 : l⁻¹ * w586492 ≤ G * δ := by
      have := hgi 0
      have : l⁻¹ * w586492 ≤ l⁻¹ * |w586492| := mul_le_mul_of_nonneg_left (le_abs_self w586492) w186590.le
      have : l⁻¹ * |w586492| ≤ δ * G := mul_le_mul w568199 (hgi 0) (abs_nonneg _) hδ.le
      linarith
    have hcb : c * (L * (w586492 - (G + 4) * δ)) ≤ c * b' := mul_le_mul_of_nonneg_left hb' hc0
    have : L * (l⁻¹ * w586492) ≤ L * (G * δ) := mul_le_mul_of_nonneg_left hg0 w262360.le
    have : 0 ≤ δ * L := by positivity
    linarith
  refine ⟨w965036, ?_, ?_⟩
  ·
    have w560937 := h4 0 0
    rw [Pi.single_zero, add_zero, zero_mul, add_zero] at w560937
    have hz : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
      have := w951091 e 0 (c : ℝ)
      rw [abs_of_nonneg hc0] at this
      linarith
    have := w324326 (e + Pi.single 0 (c : ℝ)) (by linarith)
    rw [map_add, w874753] at this
    have w167635 : l • x + (e + Pi.single 0 (c : ℝ)) = y + Pi.single 0 (c : ℝ) := by rw [hy']; abel
    rw [w167635] at this
    have : δ * L * ‖e + Pi.single 0 (c : ℝ)‖ ≤ δ * L * (1 + c) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  ·
    intro i
    set gi := D (Pi.single i 1) with w367019
    set C1 := (1 + c) * (G + 4) with w821773
    have w821773 : 0 ≤ C1 := by positivity
    have w910240 : ∀ s : ℝ, |s| = u →
        v (y + Pi.single 0 (c : ℝ) + Pi.single i s) ≤ P * V + L * D e + L * (c * w586492) + L * (s * gi)
          + δ * L * (1 + c + u) := by
      intro s hs
      have hz : ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ 1 + c + u := by
        have w860464 := w951091 (e + Pi.single 0 (c : ℝ)) i s
        have h2' := w951091 e 0 (c : ℝ)
        rw [abs_of_nonneg hc0] at h2'
        rw [hs] at w860464
        linarith
      have := w324326 (e + Pi.single 0 (c : ℝ) + Pi.single i s) (by linarith)
      rw [map_add, map_add, w874753 D 0, w874753 D i] at this
      have w167635 : l • x + (e + Pi.single 0 (c : ℝ) + Pi.single i s) =
          y + Pi.single 0 (c : ℝ) + Pi.single i s := by rw [hy']; abel
      rw [w167635] at this
      have : δ * L * ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ δ * L * (1 + c + u) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      linarith
    have w243587 := w910240 u (abs_of_pos hu0)
    have w298152 := w910240 (-u) (by rw [abs_neg, abs_of_pos hu0])
    have w424334 := h4 i u
    have w944681 := h4 i (-u)
    have w974735 : u * (b i - L * gi) ≤ L * δ * (1 + c + C1 + u) := by linarith
    have hdn : -(L * δ * (1 + c + C1 + u)) ≤ u * (b i - L * gi) := by linarith
    have hfin : L * δ * (1 + c + C1 + u) ≤ u * (L * ((2 + c + C1) * δ)) := by
      have h' : (1 + c + C1) * 1 ≤ (1 + c + C1) * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
      have w520765 : 0 ≤ L * δ := by positivity
      have := mul_le_mul_of_nonneg_left h' w520765
      linarith
    rw [abs_le]
    constructor
    · have : u * (-(L * ((2 + c + C1) * δ))) ≤ u * (b i - L * gi) := by linarith
      exact le_of_mul_le_mul_left this hu0
    · exact le_of_mul_le_mul_left (by linarith) hu0

end w439130.w705092.v262492.w051322
