import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w992514

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open w772194 (v506607 w142498 v809484 w117638 w984732 w553128)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def w039128 (θ : v506607 n → ℂ) (j k : Fin n) (z : v506607 n) : v506607 n :=
  conj (w117638 θ z (w984732 j)) • w984732 k - conj (w117638 θ z (w984732 k)) • w984732 j

lemma w595114 (w : v506607 n) (θ : v506607 n → ℂ) (j k : Fin n) (z : v506607 n) :
    v908891 w (w039128 θ j k z) = w k * w117638 θ z (w984732 j) - w j * w117638 θ z (w984732 k) := by
  simp [v908891, w039128, w984732, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    apply_ite (starRingEnd ℂ), mul_ite]

def w410223 (C : w310941 Y n) : Set (Y → v506607 n) :=
  {t | ∃ (O : Set (v506607 n)) (σ : v506607 n → Y) (θ : v506607 n → ℂ) (j k : Fin n),
    C.w166675 O σ ∧ w553128 O θ ∧ t = C.lift O σ (w039128 θ j k)}

lemma w080854 (C : w310941 Y n) (hG : C.w767388) (hm : C.w370008) (hg : C.w265654) {O : Set (v506607 n)}
    {σ : v506607 n → Y} (hs : C.w166675 O σ) (f : v506607 n → v506607 n) (w : Y → v506607 n) :
    ∫ x, v908891 (w x) (C.lift O σ f x) ∂C.μ = ∫ y in O, v908891 (w (σ y)) (f y) := by
  have := hG.borel
  have hmeas : MeasurableSet (σ '' O) := (hg.w793227 O σ hs).1.measurableSet
  have w990265 : (fun x => v908891 (w x) (C.lift O σ f x)) =
      (σ '' O).indicator (fun x => v908891 (w x) (f (C.p x))) := by
    funext x
    by_cases hx : x ∈ σ '' O
    · simp [w310941.lift, Set.indicator_of_mem hx]
    · simp [w310941.lift, Set.indicator_of_notMem hx, v908891]
  rw [w990265, integral_indicator hmeas, (hm.w793227 ℂ O σ _ hs).1]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  simp [hs.2.2.2 y hy]


lemma w903187 (C : w310941 Y n) (hG : C.w767388) (hm : C.w370008) (hg : C.w265654) {O : Set (v506607 n)}
    {σ : v506607 n → Y} (hs : C.w166675 O σ) (θ : v506607 n → ℂ) (j k : Fin n) (w : Y → v506607 n) :
    ∫ x, v908891 (w x) (C.lift O σ (w039128 θ j k) x) ∂C.μ =
      ∫ y in O, (w (σ y) k * w117638 θ y (w984732 j) - w (σ y) j * w117638 θ y (w984732 k)) := by
  rw [w080854 C hG hm hg hs]
  simp only [w595114]

lemma w952770 (C : w310941 Y n) (hG : C.w767388) (hm : C.w370008) (hg : C.w265654) {v : Y → v506607 n}
    (w573381 : C.v556251 v) : ∀ t ∈ w410223 C, ∫ x, v908891 (v x) (t x) ∂C.μ = 0 := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [w903187 C hG hm hg hs]
  have h := w573381 O σ hs θ hθ j k
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero] at h
  exact neg_eq_zero.mp h.symm

lemma w825183 (C : w310941 Y n) (hG : C.w767388) (hm : C.w370008) (hg : C.w265654) {α : Y → v506607 n}
    (hα : ∀ t ∈ w410223 C, ∫ x, v908891 (α x) (t x) ∂C.μ = 0) : C.v556251 α := by
  intro O σ hs θ hθ j k
  have h := hα _ ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [w903187 C hG hm hg hs] at h
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero]
  rw [h, neg_zero]

lemma w541938 (w114966 : w183268) {O : Set (v506607 n)} (hO : IsOpen O) {θ : v506607 n → ℂ}
    (hθ : w553128 O θ) (j k : Fin n) :
    ContDiff ℝ ∞ (w039128 θ j k) ∧ HasCompactSupport (w039128 θ j k) ∧
      tsupport (w039128 θ j k) ⊆ O := by
  have hc : ∀ i : Fin n, w553128 O (fun z => conj (w117638 θ z (w984732 i))) := fun i =>
    (w114966.parts n O (fun _ => 1) (fun z => w117638 θ z (w984732 i)) 0 hO contDiffOn_const
      (w114966.parts n O (fun _ => 1) θ (w984732 i) hO contDiffOn_const hθ).2.2.2.1).2.1
  refine ⟨((hc j).1.smul contDiff_const).sub ((hc k).1.smul contDiff_const),
    ((hc j).2.1.smul_right (f' := fun _ => w984732 k)).sub
      ((hc k).2.1.smul_right (f' := fun _ => w984732 j)), ?_⟩
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · exact (tsupport_smul_subset_left _ _).trans (hc j).2.2
  · exact (tsupport_smul_subset_left _ _).trans (hc k).2.2

lemma w952666 (C : w310941 Y n) (w114966 : w183268) (hm : C.w370008) (hg : C.w265654) :
    ∀ t ∈ w410223 C, MemLp t 2 C.μ := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := w541938 w114966 hs.1 hθ j k
  have hl := hg.lift (v506607 n) O σ (w039128 θ j k) hs h1 h2 h3
  exact (hm.cont (v506607 n) _ (hg.smooth (v506607 n) _ hl.1).1).2.1 _ 2 hl.2.1

lemma w872859 {g g' : v506607 n → ℂ} {y : v506607 n} (h : g =ᶠ[𝓝 y] g') : w466165 g y = w466165 g' y := by
  funext j
  simp only [w466165, w117638, h.fderiv_eq]

lemma w649744 (w114966 : w183268) {O : Set (v506607 n)} (hO : IsOpen O) {θ : v506607 n → ℂ}
    (hθ : w553128 O θ) : w553128 O (fun z => conj (θ z)) :=
  (w114966.parts n O (fun _ => 1) θ 0 hO contDiffOn_const hθ).2.1

lemma w906313 (C : w310941 Y n) (hm : C.w370008) (hg : C.w265654) (w365541 : C.w738162) (w114966 : w183268)
    {O : Set (v506607 n)} {σ : v506607 n → Y} (hs : C.w166675 O σ) {θ : v506607 n → ℂ} (hθ : w553128 O θ) :
    MemLp (C.w454723 (C.lift O σ (fun z => conj (θ z)))) 2 C.μ ∧
      C.v556251 (C.w454723 (C.lift O σ (fun z => conj (θ z)))) := by
  have hc := w649744 w114966 hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hf := w365541.w454723 _ hl.1
  have hex := w365541.exact _ hf.1
  exact ⟨(hm.cont (v506607 n) _ (hg.smooth (v506607 n) _ hex.1).1).2.1 _ 2 (hf.2 _ hl.2.1), hex.2⟩

lemma w600658 (C : w310941 Y n) (hG : C.w767388) (hm : C.w370008) (hg : C.w265654) (w114966 : w183268)
    (w623877 : v825168) {O : Set (v506607 n)} {σ : v506607 n → Y} (hs : C.w166675 O σ)
    {θ : v506607 n → ℂ} (hθ : w553128 O θ) (w : Y → v506607 n) :
    ∫ x, v908891 (C.w454723 (C.lift O σ (fun z => conj (θ z))) x) (w x) ∂C.μ =
      conj (∫ y in O, ∑ j, w (σ y) j * v809484 θ y (w984732 j)) := by
  have := hG.borel
  have hc := w649744 w114966 hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hmeas : MeasurableSet (σ '' O) := (hg.w793227 O σ hs).1.measurableSet
  have hae : (fun x => v908891 (C.w454723 (C.lift O σ (fun z => conj (θ z))) x) (w x)) =ᵐ[C.μ]
      (σ '' O).indicator (fun x => v908891 (w466165 (fun z => conj (θ z)) (C.p x)) (w x)) := by
    filter_upwards [hm.w709814] with x hx
    by_cases w538510 : x ∈ σ '' O
    · rw [Set.indicator_of_mem w538510, w310941.w454723, w872859 ((hl.2.2 x hx).1 w538510)]
    · rw [Set.indicator_of_notMem w538510, w310941.w454723, w872859 ((hl.2.2 x hx).2 w538510)]
      simp [w466165, w117638, v908891]
  rw [integral_congr_ae hae, integral_indicator hmeas, (hm.w793227 ℂ O σ _ hs).1, ← integral_conj]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  have hst : ∀ v, w117638 (fun z => conj (θ z)) y v = conj (v809484 θ y v) :=
    fun v => (w623877.star n θ y v).2
  simp only [hs.2.2.2 y hy, v908891, w466165, hst, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end w992514

theorem w992514 : w035963 := by
  intro w537204 project n Y _ _ C ψ c a v b hG hψ w363611 ha w157548 w573381 hvc
  have hg : C.w265654 := w537204.germ n Y C hG
  have hm : C.w370008 := w537204.mass n Y C hG
  have w365541 : C.w738162 := w537204.form n Y C hG
  obtain ⟨α, w150875, w910092, w470264, w070626⟩ := project n Y C.μ ψ c (w992514.w410223 C)
    a (hm.cont ℝ ψ hψ).1 (hm.w709814.mono fun x hx => w363611 x hx)
    (w992514.w952666 C w537204.second hm hg) ha
  refine ⟨α, w150875, w992514.w825183 C hG hm hg w910092, ?_, w470264,
    w070626 v w573381 (w992514.w952770 C hG hm hg hvc)⟩
  intro O σ hs θ hθ
  obtain ⟨hL, w005232⟩ := w992514.w906313 C hm hg w365541 w537204.second hs hθ
  have key := w070626 _ hL (w992514.w952770 C hG hm hg w005232)
  rw [w992514.w600658 C hG hm hg w537204.second w537204.first hs hθ,
    w992514.w600658 C hG hm hg w537204.second w537204.first hs hθ] at key
  have w415429 := (starRingEnd ℂ).injective key
  rw [w157548 O σ hs θ hθ]
  simp only [Function.comp_apply] at w415429 ⊢
  rw [w415429]

end w439130.w705092.v651840
