module
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def w765317 {A : Type} [CommRing A] [Algebra ℤ A] (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ)
    (x : ι → A) :
    Matrix {i // i ∉ T} {i // i ∉ T} A :=
  Matrix.of fun i l => aeval x (pderiv l.1 (w528699 i.1))

private lemma w291260 {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (w : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (φ ∘ w) p = φ (aeval w p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private lemma w086782 {M : Type} [AddCommMonoid M] (T : Finset ι)
    (f : ι → M) (hf : ∀ l ∈ T, f l = 0) :
    ∑ l, f l = ∑ l : {l // l ∉ T}, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f,
    Finset.sum_eq_zero (fun l _ => hf l.1 l.2), zero_add]

private lemma w725636 {F : Type} [Field F] [Algebra ℤ F] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) :
    w991101 T w528699 x ↔ (∀ i ∉ T, aeval x (w528699 i) = 0) ∧ (w765317 T w528699 x).det ≠ 0 := by
  refine and_congr_right fun _ => ⟨fun h w557112 => ?_, fun w557112 v w573381 hs => ?_⟩
  · obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have w573381 : v = 0 := by
      refine h v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
      rw [w086782 T _ (fun l hl => by simp [v, hl])]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, w765317, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    exact hu0 (funext fun d => by simpa [v, d.2] using congrFun w573381 d.1)
  · by_contra w713276
    let u : {i // i ∉ T} → F := fun d => v d.1
    have hu : (w765317 T w528699 x).mulVec u = 0 := by
      funext i
      have := hs i.1 i.2
      rw [w086782 T _ (fun l hl => by simp [w573381 l hl])] at this
      simp only [Matrix.mulVec, dotProduct, w765317, Matrix.of_apply, Pi.zero_apply, u]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 : u ≠ 0 := by
      intro h0
      refine w713276 (funext fun l => ?_)
      by_cases hl : l ∈ T
      · exact w573381 l hl
      · exact congrFun h0 ⟨l, hl⟩
    exact w557112 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hu⟩)

theorem w206165 {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w991101 T w528699 x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) :
    w991101 T w528699
      (fun i => algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)) (w i)) := by
  classical
  set φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hW : (fun i => φ (w i)) = φ ∘ w := rfl
  have hx0 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) ∘ w = x := funext hw0
  rw [w725636] at hx ⊢
  refine ⟨fun i hi => by rw [hW, w291260, hw i hi, map_zero], ?_⟩
  have w436931 : w765317 T w528699 (φ ∘ w) = φ.mapMatrix (w765317 T w528699 w) := by
    ext i l
    simp [w765317, w291260]
  have w537968 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F).mapMatrix
      (w765317 T w528699 w) = w765317 T w528699 x := by
    ext i l
    simp [w765317, ← hx0, w291260]
  rw [hW, w436931, ← RingHom.map_det]
  intro h0
  apply hx.2
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  rw [← w537968, ← RingHom.map_det, hinj (h0.trans (map_zero φ).symm), map_zero]

end w387988.w607049.w782690
