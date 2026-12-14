module
public import P.M39924
import P.M24316
import P.M61590
import P.M30986
import P.M98902
import P.M90777
import P.M65979

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical
private lemma w710465 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : 0 ≤ w698702 w x) : w.valuation L x ≤ 1 := by
  have h' : WithZero.log (w.valuation L x) ≤ 0 := by
    unfold w698702 at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

private lemma w011581 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (hx : x ≠ 0) (h : w.valuation L x < 1) :
    0 < w698702 w x := by
  have w573381 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (w.valuation L x) < 0 :=
    (WithZero.log_lt_iff_lt_exp w573381).2 (by simpa using h)
  unfold w698702
  omega

private lemma v325032 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {x : F} (hx : IntermediateField.adjoin ℚ {x} = ⊤) {a b : F →+* L} (h : a x = b x) : a = b := by
  let e := (IntermediateField.topEquiv (F := ℚ) (E := F)).toAlgHom
  have key : a.toRatAlgHom.comp e = b.toRatAlgHom.comp e := by
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ hx.symm ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h
  ext y
  exact congrArg (fun φ => φ ⟨y, IntermediateField.mem_top⟩) key

private lemma w293099 {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l d : ℕ} (hl : l.Prime) (hE : finrank ℚ E ≤ d ^ 2) (hd : 0 < d)
    {y : L} (hy : y ∈ E) (hpos : 0 < w698702 w y) :
    (w698702 w (l : L) : ℝ) / d ^ 2 ≤ w698702 w y := by
  have h1 : (w698702 w (l : L) : ℝ) ≤ (finrank ℚ E : ℝ) * w698702 w y := by
    exact_mod_cast w395597 E hl hy hpos
  have h2 : (finrank ℚ E : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hE
  have h3 : (0 : ℝ) < w698702 w y := by exact_mod_cast hpos
  have w469865 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ w469865]
  nlinarith
theorem w605116 (w536993 : w227687) {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (f : Frame W p L) (hW : w146552 W p) (hd : finrank ℚ F ≤ d) (hp : 10 ^ 40 ≤ p)
    {a b : F →+* L} (hab : a ≠ b) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (w680730 : w081896 ψ (f.τ a) (f.τ b)) (Z : Finset (HeightOneSpectrum (𝓞 L)))
    (r : HeightOneSpectrum (𝓞 L) → ℕ)
    (w512847 : ∀ w ∈ Z, (r w).Prime ∧ w.valuation L (r w : L) < 1 ∧ w698702 w (6 * p : L) = 0 ∧
      0 ≤ w698702 w (a (w420111 W)) ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a = b ∧
          ((f.S s a).adjugate * ψ).trace = 0) :
    (∑ w ∈ Z, (w698702 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      16 * 10 ^ 30 * d ^ 2 * (2 * ht (w420111 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hΔ, w672386, hadj, -⟩ := hW
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have w579870 : 0 < d := hF.trans_le hd
  have w995398 : finrank ℚ F ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hj0 := w842179 hΔ w672386
  have w548562 := w718211 hΔ w672386
  have w768205 : a (w420111 W) ≠ 0 := (map_ne_zero a).2 hj0
  have w040733 : a (w420111 W) ≠ 1728 := by
    intro h
    apply w548562
    apply a.injective
    rw [h, map_ofNat]
  have w922378 : b (w420111 W) ≠ 0 := (map_ne_zero b).2 hj0
  have w602318 : b (w420111 W) ≠ 1728 := by
    intro h
    apply w548562
    apply b.injective
    rw [h, map_ofNat]
  have hab' : a (w420111 W) ≠ b (w420111 W) := fun h => hab (v325032 hadj h)
  have hG := w536993 L f.ι p ![f.τ a, f.τ b] ![a (w420111 W), b (w420111 W)] ![f.ξ a, f.ξ b] ψ Z
    (fun w => (w698702 w (r w : L) : ℝ) / d ^ 2) hp ?_ hab' hψ w680730 ?_
  rotate_left
  · intro i
    fin_cases i
    · exact ⟨f.invariant a, w768205, w040733, f.w766872 a⟩
    · exact ⟨f.invariant b, w922378, w602318, f.w766872 b⟩
  · intro w hw
    obtain ⟨hr, hrv, w911673, w462557, s, hs, hcomp, w592256⟩ := w512847 w hw
    obtain ⟨E, w931121, w639603, hE⟩ := w442478 a b (w420111 W)
    have w426862 : finrank ℚ E ≤ d ^ 2 := hE.trans w995398
    have hbs : b (w420111 W) = s (a (w420111 W)) := by rw [← hcomp]; rfl
    have hint : w.valuation L (a (w420111 W)) ≤ 1 := w710465 w462557
    have hpos : 0 < w698702 w (a (w420111 W) - b (w420111 W)) := by
      refine w011581 (sub_ne_zero.2 hab') ?_
      rw [← Valuation.map_neg, neg_sub, hbs]
      exact hs _ hint
    refine ⟨w911673, w462557, ?_, ?_, ?_, ⟨f.S s a, ?_, w592256, ?_⟩⟩
    · have := w726230 (L := L) hr.ne_zero hrv
      have : (0 : ℝ) < w698702 w (r w : L) := by exact_mod_cast this
      positivity
    · exact w293099 E hr w426862 w579870 (sub_mem w931121 w639603) hpos
    · intro c hc hcpos
      have w613851 : c ∈ E := by
        rcases hc with rfl | rfl
        · exact zero_mem E
        · simp
      exact w293099 E hr w426862 w579870 (sub_mem w931121 w613851) hcpos
    · exact w588251 f.root w911673 hs (f.det s a)
    · intro k v w573381
      have hact := f.w929870 s a k v
      rw [hcomp] at hact
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hact]
      exact hs _ (w723198 f.ι f.root w911673 (f.invariant a) w462557 w573381
        (f.w766872 a k v))
  have w630299 : ht (a (w420111 W)) = ht (w420111 W) := by
    let := a.toAlgebra
    exact w428660 (w420111 W)
  have w802162 : ht (b (w420111 W)) = ht (w420111 W) := by
    let := b.toAlgebra
    exact w428660 (w420111 W)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, w630299, w802162] at hG
  set w368492 := ∑ w ∈ Z, (w698702 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) with w257461
  have hsum : ∑ w ∈ Z, (w698702 w (r w : L) : ℝ) / d ^ 2 * log (Ideal.absNorm w.asIdeal) =
      w368492 / d ^ 2 := by
    rw [w257461, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsum] at hG
  have hP : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have key : w368492 / finrank ℚ L = (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (w368492 / d ^ 2) / finrank ℚ L *
      (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by
    field_simp
  rw [key]
  calc _ ≤ 4 * 10 ^ 30 * (ht (w420111 W) + ht (w420111 W) + log p ^ 3) *
        (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

end w387988.v622112
