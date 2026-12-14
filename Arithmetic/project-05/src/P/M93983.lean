module
public import P.M62941

@[expose] public section

noncomputable section

namespace w387988.w206840

open ComplexConjugate w387988.w533159 w439130.V.w618655

private def w141317 (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma w415356 (O z : ℂ) : w141317 O (w141317 O z) = z := by
  simp [w141317]

private lemma w378611 (O : ℂ) : Function.Injective (w141317 O) :=
  Function.LeftInverse.injective (w415356 O)

private lemma w434231 {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    dist (w141317 O z) (w141317 O w) = dist z w / (dist z O * dist w O) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  simp only [Complex.dist_eq]
  rw [w141317, w141317, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma w501673 (O z : ℂ) :
    dist (w141317 O z) O = (dist z O)⁻¹ := by
  rw [Complex.dist_eq, Complex.dist_eq, w141317, add_sub_cancel_left, norm_inv,
    Complex.norm_conj]

private lemma w202999 {O c z : ℂ} (hz : z ≠ O) :
    z ∈ Metric.sphere c ‖O - c‖ ↔ w141317 O z ∈ w900622 (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im)) := by
  have hn : (z.re - O.re) ^ 2 + (z.im - O.im) ^ 2 ≠ 0 := by
    have := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    nlinarith
  rw [Metric.mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [w900622, Set.mem_ofPred_eq, w141317, Complex.add_re, Complex.add_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_conj, Complex.conj_re, Complex.conj_im]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    field_simp at h
    linear_combination -h

private lemma w393035 {a b c : ℕ} {O z w : ℂ} (hzw : w024773 a z w)
    (hz : w024773 b z O) (hw : w024773 c w O) (w490566 : z ≠ O) (w322930 : w ≠ O) :
    w024773 (a * (b * c)) (w141317 O z) (w141317 O w) := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t / (s * s'), ht.v964276 (hs.mul hs'), ?_⟩
  rw [w434231 w490566 w322930, hzw, hz, hw]
  push_cast
  rfl

private lemma w893599 {a b c : ℕ} {O z w : ℂ}
    (hzw : w024773 a (w141317 O z) (w141317 O w)) (hz : w024773 b z O)
    (hw : w024773 c w O) (w490566 : z ≠ O) (w322930 : w ≠ O) : w024773 (a * b * c) z w := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t * s * s', (ht.mul hs).mul hs', ?_⟩
  have hz₀ : dist z O ≠ 0 := dist_ne_zero.mpr w490566
  have hw₀ : dist w O ≠ 0 := dist_ne_zero.mpr w322930
  rw [w434231 w490566 w322930] at hzw
  push_cast
  rw [← hzw, ← hz, ← hw]
  field_simp

private lemma w039782 {a : ℕ} {O z : ℂ} (h : w024773 a z O) :
    w024773 a (w141317 O z) O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t⁻¹, ht.v308409, by rw [w501673, h, Rat.cast_inv]⟩

theorem w281928 : w196385 := by
  intro G G' hGG' hT hL g S hS c r hr u w hu hw w945463 hwu z ⟨w055033, w100591⟩ i
  have hG := hGG'.1
  set O := u 2
  have w538962 : O ∈ S := (hu.2.1 2).1
  have w970075 : O ∈ Metric.sphere c r := (hu.2.1 2).2
  obtain rfl : r = ‖O - c‖ := by rw [Metric.mem_sphere, Complex.dist_eq] at w970075; exact w970075.symm
  have w839725 : g ≤ G' g := hGG'.le (hG.w016201 0 g) (by norm_num)
  by_cases w490566 : z = O
  · rw [w490566]
    exact (hu.2.2 2 i).mono w839725
  have w573381 : c - O ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hr
    exact lt_irrefl 0 hr
  have hab : 2 * (c - O).re ≠ 0 ∨ 2 * (c - O).im ≠ 0 := by
    by_contra h
    push Not at h
    exact w573381 (Complex.ext (by simpa using h.1) (by simpa using h.2))
  have hS' : w209991 (w141317 O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨w055033, w490566⟩, rfl⟩ _ ⟨w, ⟨w945463, w322930⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z w055033 w w945463
    obtain ⟨q₁, hq₁⟩ := hS z w055033 O w538962
    obtain ⟨q₂, hq₂⟩ := hS w w945463 O w538962
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [← Complex.dist_eq, w434231 w490566 w322930, Complex.dist_eq, Complex.dist_eq,
      Complex.dist_eq, hq, hq₁, hq₂]
    push_cast
    rfl
  have w713276 (j : Fin 2) : u j.castSucc ≠ O := fun h => Fin.castSucc_ne_last j (hu.1 h)
  have w322930 (j : Fin 5) : w j ≠ O := fun h => (w945463 j).2 (h ▸ w970075)
  set k := g * (g * g)
  set u' : Fin 2 → ℂ := fun j => w141317 O (u j.castSucc)
  have hbase : w118625 k (w141317 O '' (S \ {O}) ∩ w900622 (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im))) u' := by
    refine ⟨(w378611 O).comp (hu.1.comp (Fin.castSucc_injective 2)), fun j =>
      ⟨⟨_, ⟨(hu.2.1 _).1, w713276 j⟩, rfl⟩,
        (w202999 (w713276 j)).1 (hu.2.1 _).2⟩, fun j j' => ?_⟩
    exact w393035 (hu.2.2 _ _) (hu.2.2 _ 2) (hu.2.2 _ 2) (w713276 j) (w713276 j')
  have hb := hL k _ hS' _ _ _ hab u' (w141317 O ∘ w) hbase
    ((w378611 O).comp hw)
    (fun j => ⟨⟨w j, ⟨(w945463 j).1, w322930 j⟩, rfl⟩,
      fun h => (w945463 j).2 ((w202999 (w322930 j)).2 h)⟩)
    (by
      rintro _ ⟨j, rfl⟩ j'
      exact w393035 (hwu _ ⟨j, rfl⟩ _) (hwu _ ⟨j, rfl⟩ 2) (hu.2.2 _ 2) (w322930 j)
        (w713276 j'))
  have hzb := hb (w141317 O z)
    ⟨⟨z, ⟨w055033, w490566⟩, rfl⟩, (w202999 w490566).1 w100591⟩
  set m := G k + k + g
  have w221870 (j : Fin 2) : w024773 m O (u' j) :=
    (w039782 (hu.2.2 _ 2)).symm.mono (by omega)
  obtain ⟨q, hq⟩ := hS z w055033 O w538962
  have w251112 : w024773 (G m) z O := by
    have := hT m (u' 0) (u' 1) (w141317 O z) O ((hbase.1.ne (by decide)))
      ((hbase.2.2 0 1).mono (by omega)) ((hzb 0).mono (by omega)) ((hzb 1).mono (by omega))
      (w221870 0) (w221870 1)
      ⟨q⁻¹, by rw [w501673, Complex.dist_eq, hq, Rat.cast_inv]⟩
    simpa only [w415356] using w039782 this
  have hk : k ≤ G^[2] g := hG.v904578 (hG.w016201 1 g)
    (hG.v904578 (hG.w016201 0 g) (hG.w016201 0 g))
  have w051119 : G k ≤ G^[3] g := hG.v073861 hk
  have hm : m ≤ G^[5] g :=
    hG.v707039 (hG.v707039 w051119 (hG.up hk (by norm_num))) (hG.w016201 4 g)
  have w723505 : G m ≤ G^[6] g := hG.v073861 hm
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact w251112.mono (hGG'.le w723505 (by norm_num))
  · refine (w893599 (hzb j) w251112 (hu.2.2 _ 2) w490566 (w713276 j)).mono
      (hGG'.le (i := 8) ?_ (by norm_num))
    exact hG.v904578 (hG.v904578 (hG.up w051119 (by norm_num)) w723505) (hG.w016201 7 g)

end w387988.w206840
