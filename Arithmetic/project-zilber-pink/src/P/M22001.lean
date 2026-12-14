module
public import P.M95747
import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

private def w600501 [DecidableEq ι] (a : Fin d → ι → ℂ) (i₀ : ι) (c : Fin d → ℂ) :
    Fin d → ι → ℂ :=
  fun j i => if i = i₀ then c j else a j i

private theorem w410600 (R : MvPolynomial (Fin d) ℂ) :
    Differentiable ℂ fun z : Fin d → ℂ => eval z R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiable_const a
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, eval_X]
    exact hP.mul (differentiable_apply i)

private theorem w200982 {R : MvPolynomial (Fin d) ℂ} (hR : R ≠ 0) :
    volume {c : Fin d → ℂ | eval c R = 0} = 0 := by
  have hex : ∃ z, eval z R ≠ 0 := by
    by_contra w713276
    push Not at w713276
    exact hR (MvPolynomial.funext fun z => by simpa using w713276 z)
  have h := w429382.w803608
    (w410600 R) hex
  rw [ae_iff] at h
  simpa using h

private theorem w961769 [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {B : Set (Fin d → ι → ℂ)} (hB : MeasurableSet B)
    (h : ∀ a, volume {c : Fin d → ℂ | w600501 a i₀ c ∈ B} = 0) : volume B = 0 := by
  let e₁ : (ι → ℂ) ≃ᵐ ({i // i ≠ i₀} → ℂ) × ({i // ¬i ≠ i₀} → ℂ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℂ) (· ≠ i₀)
  let Ψ : (Fin d → ι → ℂ) ≃ᵐ (Fin d → {i // i ≠ i₀} → ℂ) × (Fin d → {i // ¬i ≠ i₀} → ℂ) :=
    (MeasurableEquiv.piCongrRight fun _ => e₁).trans
      (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have : SigmaFinite ((volume : Measure ({i // i ≠ i₀} → ℂ)).prod
      (volume : Measure ({i // ¬i ≠ i₀} → ℂ))) := inferInstance
  have hΨ : MeasurePreserving Ψ volume
      ((volume : Measure (Fin d → {i // i ≠ i₀} → ℂ)).prod
        (volume : Measure (Fin d → {i // ¬i ≠ i₀} → ℂ))) :=
    (measurePreserving_arrowProdEquivProdArrow ({i // i ≠ i₀} → ℂ) ({i // ¬i ≠ i₀} → ℂ) (Fin d)
      (fun _ => volume) (fun _ => volume)).comp
      (measurePreserving_pi (fun _ : Fin d => (volume : Measure (ι → ℂ)))
        (fun _ => (volume : Measure ({i // i ≠ i₀} → ℂ)).prod
          (volume : Measure ({i // ¬i ≠ i₀} → ℂ))) fun _ =>
        volume_preserving_piEquivPiSubtypeProd (fun _ => ℂ) (· ≠ i₀))
  have : Unique {i // ¬i ≠ i₀} :=
    ⟨⟨⟨i₀, not_not.2 rfl⟩⟩, fun ⟨i, hi⟩ => Subtype.ext (not_not.1 hi)⟩
  have hF₁ : MeasurePreserving (fun y : {i // ¬i ≠ i₀} → ℂ => y default) volume volume := by
    convert volume_preserving_funUnique {i // ¬i ≠ i₀} ℂ
    rfl
  have hF := measurePreserving_pi (fun _ : Fin d => (volume : Measure ({i // ¬i ≠ i₀} → ℂ)))
    (fun _ => (volume : Measure ℂ)) fun _ => hF₁
  have w544212 : B = Ψ ⁻¹' (Ψ.symm ⁻¹' B) := by
    ext a
    simp
  rw [w544212, hΨ.measure_preimage_equiv]
  refine Measure.measure_prod_null_of_ae_null (Ψ.symm.measurable hB) (Filter.Eventually.of_forall
    fun x => ?_)
  show volume (Prod.mk x ⁻¹' (Ψ.symm ⁻¹' B)) = 0
  refine measure_mono_null (fun y hy => ?_)
    (hF.quasiMeasurePreserving.preimage_null (h (Ψ.symm (x, 0))))
  have hy' : Ψ.symm (x, y) = w600501 (Ψ.symm (x, 0)) i₀ (fun j => y j default) := by
    funext j i
    by_cases hi : i = i₀
    · subst hi
      simp [Ψ, e₁, w600501, MeasurableEquiv.piEquivPiSubtypeProd,
        MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.piCongrRight]
      exact congrArg (y j) (Subsingleton.elim _ _)
    · simp [Ψ, e₁, w600501, hi, MeasurableEquiv.piEquivPiSubtypeProd,
        MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.piCongrRight]
  show w600501 (Ψ.symm (x, 0)) i₀ _ ∈ B
  have hy2 : Ψ.symm (x, y) ∈ B := hy
  rw [hy'] at hy2
  exact hy2

private theorem w080750 [Fintype ι] {S : Set (ι → ℂ)} (hS : IsClosed S)
    (p : ι → ℂ) (i₀ : ι) :
    MeasurableSet {a : Fin d → ι → ℂ | ∃ x ∈ S, x i₀ ≠ p i₀ ∧
      ∀ j, ∑ i, a j i * (x i - p i) = 0} := by
  let K : ℕ → Set ((Fin d → ι → ℂ) × (ι → ℂ)) := fun n =>
    ({q | q.2 ∈ S} ∩ {q | 1 / ((n : ℝ) + 1) ≤ ‖q.2 i₀ - p i₀‖}) ∩
      ⋂ j, {q | ∑ i, q.1 j i * (q.2 i - p i) = 0}
  have hK : ∀ n, IsClosed (K n) := fun n =>
    ((hS.preimage continuous_snd).inter (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)
  have heq : {a : Fin d → ι → ℂ | ∃ x ∈ S, x i₀ ≠ p i₀ ∧ ∀ j, ∑ i, a j i * (x i - p i) = 0} =
      ⋃ n : ℕ, ⋃ m : ℕ, Prod.fst '' (K n ∩ Metric.closedBall 0 m) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨x, hxS, hx, hsum⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 hx))
      obtain ⟨m, hm⟩ := exists_nat_ge ‖(a, x)‖
      exact ⟨n, m, (a, x), ⟨⟨⟨hxS, hn.le⟩, Set.mem_iInter.2 hsum⟩,
        mem_closedBall_zero_iff.2 hm⟩, rfl⟩
    · rintro ⟨n, m, ⟨a', x⟩, ⟨⟨⟨hxS, hn⟩, hsum⟩, -⟩, rfl⟩
      have hs := Set.mem_iInter.1 hsum
      refine ⟨x, hxS, fun h => ?_, fun j => hs j⟩
      have hn' : 1 / ((n : ℝ) + 1) ≤ ‖x i₀ - p i₀‖ := hn
      rw [h, sub_self, norm_zero] at hn'
      exact absurd hn' (not_le.2 (by positivity))
  rw [heq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
    (((isCompact_closedBall 0 (m : ℝ)).inter_left (hK n)).image continuous_fst).isClosed
      |>.measurableSet

theorem w599598 : w915568 := by
  intro ι _ d S p hS hrel
  classical
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ i₀, {a : Fin d → ι → ℂ | ∃ x ∈ S, x i₀ ≠ p i₀ ∧
      ∀ j, ∑ i, a j i * (x i - p i) = 0}) ?_ (measure_iUnion_null fun i₀ => ?_)
  · intro a ha
    simp only [Set.mem_ofPred_eq, not_forall] at ha
    obtain ⟨x, hxS, hx, w713276⟩ := ha
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 w713276
    refine Set.mem_iUnion.2 ⟨i₀, x, hxS, hi₀, fun j => ?_⟩
    have hj := hx j
    simp only [w316795, map_sum, map_mul, eval_C, eval_X] at hj
    simp only [mul_sub, Finset.sum_sub_distrib, hj, sub_self]
  · refine w961769 i₀ (w080750 hS p i₀) fun a => ?_
    obtain ⟨R, w221876, hR⟩ := hrel i₀ (w600501 a i₀ 0)
    refine measure_mono_null (fun c hc => ?_) (w200982 w221876)
    obtain ⟨x, hxS, hx, hsum⟩ := hc
    have hc' : c = w820649 (w600501 a i₀ 0) p i₀ x := by
      funext j
      have hj := hsum j
      have key : ∀ i, (if i = i₀ then c j else a j i) * (x i - p i) =
          (if i = i₀ then c j * (x i₀ - p i₀) else 0) +
            (if i = i₀ then 0 else a j i) * (x i - p i) := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp
        · simp [hi]
      simp only [w600501] at hj
      rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hj
      simp only [Finset.mem_univ, ↓reduceIte] at hj
      simp only [w820649, w600501, Pi.zero_apply]
      rw [eq_div_iff (sub_ne_zero.2 hx)]
      linear_combination hj
    show eval c R = 0
    rw [hc']
    exact hR x hxS hx

end w439130.w611278
