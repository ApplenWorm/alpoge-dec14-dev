import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w381550

open MeasureTheory Set Complex Filter Topology
open scoped ComplexConjugate

variable {n : ℕ}

def field (b : Fin n → (Fin n → ℂ) → ℂ) (w : Fin n → ℂ) : Fin n → ℂ :=
  fun l => b l w / v926624 l w

lemma w072915 (c : ℂ) (v : Fin n → ℂ) :
    c • v = (c.re : ℝ) • v + (c.im : ℝ) • (I • v) := by
  ext l
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im c]
  ring

lemma w280088 (χ : (Fin n → ℂ) → ℝ) (w u v : Fin n → ℂ) :
    v809484 χ w (u + v) = v809484 χ w u + v809484 χ w v := by
  unfold v809484
  rw [smul_add, map_add, map_add]
  push_cast
  ring

lemma w859025 (χ : (Fin n → ℂ) → ℝ) (w v : Fin n → ℂ) (c : ℂ) :
    v809484 χ w (c • v) = c * v809484 χ w v := by
  unfold v809484
  have h1 : I • (c • v) = (-c.im : ℝ) • v + (c.re : ℝ) • (I • v) := by
    rw [smul_smul, w072915]
    simp [Complex.mul_re, Complex.mul_im]
  set L := fderiv ℝ χ w
  have hL : ∀ (r : ℝ) (x : Fin n → ℂ), L (r • x) = r * L x := fun r x => by
    rw [L.map_smul, smul_eq_mul]
  rw [h1, w072915 c v, map_add, map_add, hL, hL, hL, hL]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  linear_combination ((c.im : ℂ) * (L (I • v) : ℂ) / 2) * Complex.I_sq

def w556224 (χ : (Fin n → ℂ) → ℝ) (w : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun := v809484 χ w
  map_add' := w280088 χ w
  map_smul' c v := w859025 χ w v c

lemma w362054 (χ : (Fin n → ℂ) → ℝ) (w a : Fin n → ℂ) :
    v809484 χ w a = ∑ l, a l * v809484 χ w (Pi.single l 1) := by
  have ha : a = ∑ l, a l • (Pi.single l (1 : ℂ) : Fin n → ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have := map_sum (w556224 χ w) (fun l => a l • (Pi.single l (1 : ℂ) : Fin n → ℂ)) Finset.univ
  rw [← ha] at this
  change v809484 χ w a = _ at this
  rw [this]
  simp only [map_smul, smul_eq_mul]
  rfl

lemma w529755 {χ₁ χ₂ : (Fin n → ℂ) → ℝ} {T : (Fin n → ℂ) → Fin n → ℂ} {w : Fin n → ℂ}
    (he : χ₁ =ᶠ[𝓝 w] χ₂ ∘ T) (h₂ : DifferentiableAt ℝ χ₂ (T w))
    (hT : DifferentiableAt ℂ T w) (v : Fin n → ℂ) :
    v809484 χ₁ w v = v809484 χ₂ (T w) (fderiv ℂ T w v) := by
  unfold v809484
  have hT' : DifferentiableAt ℝ T w := hT.restrictScalars ℝ
  have hc := (h₂.hasFDerivAt.comp w hT'.hasFDerivAt).fderiv
  rw [he.fderiv_eq, hc, hT.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]

lemma w202518 {χ : (Fin n → ℂ) → ℝ} {U : Set (Fin n → ℂ)} {w : Fin n → ℂ} (hU : IsOpen U)
    (hw : w ∈ U) (h0 : ∀ x ∈ U, 0 ≤ χ x) (hχ : χ w = 0) (v : Fin n → ℂ) : v809484 χ w v = 0 := by
  have : IsLocalMin χ w :=
    Filter.eventually_of_mem (hU.mem_nhds hw) fun x hx => hχ ▸ h0 x hx
  simp [v809484, this.fderiv_eq_zero]

lemma w923832 {J : Type} [Fintype J] {χ : J → (Fin n → ℂ) → ℝ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hd : ∀ k, ∀ x ∈ U, DifferentiableAt ℝ (χ k) x)
    (h1 : ∀ x ∈ U, ∑ k, χ k x = 1) {w : Fin n → ℂ} (hw : w ∈ U) (v : Fin n → ℂ) :
    ∑ k, v809484 (χ k) w v = 0 := by
  have hs : fderiv ℝ (fun x => ∑ k, χ k x) w = ∑ k, fderiv ℝ (χ k) w :=
    fderiv_fun_sum (fun k _ => hd k w hw)
  have hc : fderiv ℝ (fun x => ∑ k, χ k x) w = 0 := by
    have : (fun x => ∑ k, χ k x) =ᶠ[𝓝 w] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hw) h1
    rw [this.fderiv_eq]
    exact fderiv_const_apply _
  rw [hs] at hc
  have e : ∀ u, ∑ k, fderiv ℝ (χ k) w u = 0 := fun u => by
    simpa using congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℝ => L u) hc
  unfold v809484
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, e, e]
  simp

lemma w062638 {χ : (Fin n → ℂ) → ℝ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hχ : ContDiffOn ℝ 1 χ U) (v : Fin n → ℂ) : ContinuousOn (fun w => v809484 χ w v) U := by
  have hc := hχ.continuousOn_fderiv_of_isOpen hU le_rfl
  have h1 : ContinuousOn (fun w => fderiv ℝ χ w v) U := hc.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun w => fderiv ℝ χ w (I • v)) U := hc.clm_apply continuousOn_const
  unfold v809484
  exact ((continuous_ofReal.comp_continuousOn h1).sub
    (continuousOn_const.mul (continuous_ofReal.comp_continuousOn h2))).div_const 2

lemma w054161 {g : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hg : ContDiffOn ℂ 1 g U) (v : Fin n → ℂ) : ContinuousOn (fun w => fderiv ℂ g w v) U :=
  (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

lemma w605307 (l : Fin n) : volume {w : Fin n → ℂ | w l = 0} = 0 := by
  let L : (Fin n → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj (R := ℝ) (φ := fun _ => ℂ) l
  have : {w : Fin n → ℂ | w l = 0} = (LinearMap.ker L : Set (Fin n → ℂ)) := by
    ext w
    simp [L]
  rw [this]
  apply Measure.addHaar_submodule
  intro htop
  have : (Pi.single l 1 : Fin n → ℂ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  simp [L] at this

lemma w906696 : volume {w : Fin n → ℂ | ∃ l, w l = 0} = 0 := by
  have : {w : Fin n → ℂ | ∃ l, w l = 0} = ⋃ l, {w | w l = 0} := by
    ext
    simp
  rw [this]
  exact measure_iUnion_null fun l => w605307 l

lemma w954780 : ∀ᵐ w : Fin n → ℂ, ∀ l, w l ≠ 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 w906696] with w hw l hl
  exact hw ⟨l, hl⟩

lemma w060453 (w024272 : w337106) {U C : Set (Fin n → ℂ)} (hU : IsOpen U) (hC : IsCompact C)
    (w768911 : C ⊆ U) (g : Fin n → (Fin n → ℂ) → ℂ) (hg : ∀ l, ContinuousOn (g l) U)
    (h0 : ∀ l, ∀ w ∈ U \ C, g l w = 0) : IntegrableOn (fun w => ∑ l, g l w / v926624 l w) U :=
  integrable_finsetSum _ fun l _ => w024272 n U C (g l) l hU hC w768911 (hg l) (h0 l)

section atlas

variable {J : Type} [Fintype J] {U : J → Set (Fin n → ℂ)} {V : J → J → Set (Fin n → ℂ)}
  {T : J → J → (Fin n → ℂ) → Fin n → ℂ} {χ : J → J → (Fin n → ℂ) → ℝ}
  {h : J → (Fin n → ℂ) → ℂ} {b : J → Fin n → (Fin n → ℂ) → ℂ}

def G (χ : J → J → (Fin n → ℂ) → ℝ) (h : J → (Fin n → ℂ) → ℂ)
    (b : J → Fin n → (Fin n → ℂ) → ℂ) (k m c : J) (w : Fin n → ℂ) : ℂ :=
  (χ k c w : ℂ) * v809484 (χ m c) w (field (b c) w) * conj (h c w)

omit [Fintype J] in
lemma w528688 (k m c : J) (w : Fin n → ℂ) : G χ h b k m c w =
    ∑ l, (χ k c w : ℂ) * v809484 (χ m c) w (Pi.single l 1) * b c l w * conj (h c w) / v926624 l w := by
  unfold G field
  rw [w362054, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma v029875 (A : w731189 U V T χ h b) (k j : J) {x : Fin n → ℂ} (hx : x ∈ U j) :
    DifferentiableAt ℝ (χ k j) x :=
  ((A.smooth k j).1.differentiableOn one_ne_zero).differentiableAt
    (((A.isOpen j j).1).mem_nhds hx)

lemma w927022 (A : w731189 U V T χ h b) {j : J} {C : Set (Fin n → ℂ)}
    (w819175 : ∀ w ∈ U j \ C, χ j j w = 0) {w : Fin n → ℂ} (hw : w ∈ U j \ C) (v : Fin n → ℂ) :
    v809484 (χ j j) w v = 0 :=
  w202518 (A.isOpen j j).1 hw.1 (A.smooth j j).2 (w819175 w hw) v

lemma w798075 (w024272 : w337106) (A : w731189 U V T χ h b) (k m c : J)
    (w815056 : k = c ∨ m = c) : IntegrableOn (G χ h b k m c) (U c) := by
  obtain ⟨C, w768911, hC, w819175⟩ := A.compact c
  have hU := (A.isOpen c c).1
  have := w060453 w024272 hU hC w768911
    (fun l w => (χ k c w : ℂ) * v809484 (χ m c) w (Pi.single l 1) * b c l w * conj (h c w))
    (fun l => by
      have h1 := (A.smooth k c).1.continuousOn
      have h2 := w062638 hU (A.smooth m c).1 (Pi.single l 1)
      have h3 := ((A.w357069 c).2 l).continuousOn
      have h4 := (A.w357069 c).1.continuousOn
      exact (((continuous_ofReal.comp_continuousOn h1).mul h2).mul h3).mul
        (continuous_conj.comp_continuousOn h4))
    (fun l w hw => by
      rcases w815056 with rfl | rfl
      · simp [w819175 w hw]
      · simp [w927022 A w819175 hw])
  exact this.congr_fun (fun w _ => (w528688 k m c w).symm) hU.measurableSet


lemma w161459 (A : w731189 U V T χ h b) (i j : J) :
    ∀ᵐ w : Fin n → ℂ, w ∈ V i j → ∀ l, w l ≠ 0 ∧ T i j w l ≠ 0 := by
  have hN : volume (T j i '' (V j i ∩ {v | ∃ l, v l = 0})) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    · intro v w573381
      exact ((A.transition j i v w573381.1).2.2.restrictScalars ℝ).differentiableWithinAt
    · exact measure_mono_null inter_subset_right w906696
  filter_upwards [w954780, measure_eq_zero_iff_ae_notMem.1 hN] with w h1 h2 hw l
  refine ⟨h1 l, fun h0 => h2 ⟨T i j w, ⟨(A.transition i j w hw).1, l, h0⟩, ?_⟩⟩
  exact (A.transition i j w hw).2.1

lemma v225764 (A : w731189 U V T χ h b) (w151962 : v818345) (i j : J) :
    ∫ w in U j, G χ h b i j j w = ∫ w in U i, G χ h b i j i w := by
  obtain ⟨w141772, w267052, hVU⟩ := A.isOpen i j
  obtain ⟨w969483, w197992, hVU'⟩ := A.isOpen j i
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero w141772.measurableSet hVU (fun w hw => by
      simp [G, A.support i j w hw])]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero w969483.measurableSet hVU' (fun w hw => by
      simp [G, w202518 w969483 hw.1 (A.smooth j i).2 (A.support j i w hw)])]
  have w102701 : T i j '' V i j = V j i := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact (A.transition i j w hw).1
    · intro v w573381
      exact ⟨T j i v, (A.transition j i v w573381).1, (A.transition j i v w573381).2.1⟩
  have hinj : InjOn (T i j) (V i j) := fun x hx y hy hxy => by
    rw [← (A.transition i j x hx).2.1, hxy, (A.transition i j y hy).2.1]
  have hch := w151962 n (V i j) (T i j) (G χ h b i j i) w267052.measurableSet hinj
    (fun w hw => (A.transition i j w hw).2.2)
  rw [w102701] at hch
  rw [hch]
  apply setIntegral_congr_ae w267052.measurableSet
  filter_upwards [w161459 A i j] with w w926297 hw
  have hT := A.transition i j w hw
  have w469865 : DifferentiableAt ℝ (χ j i) (T i j w) := v029875 A j i (hVU' hT.1)
  have he : χ j j =ᶠ[𝓝 w] χ j i ∘ T i j :=
    Filter.eventually_of_mem (w267052.mem_nhds hw) fun x hx => (A.agree j i j x hx).symm
  have w450383 := w529755 he w469865 hT.2.2 (field (b j) w)
  have hbelow : fderiv ℂ (T i j) w (field (b j) w) =
      (fderiv ℂ (T i j) w).det • field (b i) (T i j w) := A.below i j w hw (w926297 hw)
  simp only [G]
  rw [w450383, hbelow, w859025, A.top i j w hw, ← A.agree i i j w hw, map_mul]
  ring

lemma v779542 (w024272 : w337106) (A : w731189 U V T χ h b) (i : J) :
    ∑ j, ∫ w in U i, G χ h b i j i w = 0 := by
  have w969483 := (A.isOpen i i).1
  rw [← integral_finsetSum _ fun j _ => w798075 w024272 A i j i (Or.inl rfl)]
  rw [setIntegral_congr_fun w969483.measurableSet (g := fun _ => (0 : ℂ)) (fun w hw => by
    simp only [G]
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      w923832 w969483 (fun k x hx => v029875 A k i hx) (A.w579535 i) hw]
    simp)]
  simp

lemma v940843 (w024272 : w337106) (w563048 : w710782) (A : w731189 U V T χ h b) (j : J) :
    ∫ w in U j, ((χ j j w * ‖h j w‖ ^ 2 : ℝ) : ℂ) = -∑ i, ∫ w in U j, G χ h b i j j w := by
  obtain ⟨C, w768911, hC, w819175⟩ := A.compact j
  have hU := (A.isOpen j j).1
  have hχ := (A.smooth j j).1
  have w298630 : ContinuousOn (fun w => (χ j j w : ℂ)) (U j) :=
    continuous_ofReal.comp_continuousOn hχ.continuousOn
  have w270960 : ContinuousOn (fun w => conj (h j w)) (U j) :=
    continuous_conj.comp_continuousOn (A.w357069 j).1.continuousOn
  let P : Fin n → (Fin n → ℂ) → ℂ := fun l w =>
    (χ j j w : ℂ) * fderiv ℂ (b j l) w (Pi.single l 1) * conj (h j w)
  let Q : Fin n → (Fin n → ℂ) → ℂ := fun l w =>
    v809484 (χ j j) w (Pi.single l 1) * b j l w * conj (h j w)
  have hPi : ∀ l, IntegrableOn (fun w => P l w / v926624 l w) (U j) := fun l =>
    w024272 n (U j) C (P l) l hU hC w768911
      ((w298630.mul (w054161 hU ((A.w357069 j).2 l) _)).mul w270960)
      (fun w hw => by simp [P, w819175 w hw])
  have hQi : ∀ l, IntegrableOn (fun w => Q l w / v926624 l w) (U j) := fun l =>
    w024272 n (U j) C (Q l) l hU hC w768911
      (((w062638 hU hχ _).mul ((A.w357069 j).2 l).continuousOn).mul w270960)
      (fun w hw => by simp [Q, w927022 A w819175 hw])
  have w374571 : ∀ l, ∫ w in U j, P l w / v926624 l w = -∫ w in U j, Q l w / v926624 l w := by
    intro l
    have hp := w563048 n (U j) C (χ j j) (b j l) (h j) l hU hC w768911 hχ w819175 ((A.w357069 j).2 l)
      (A.w357069 j).1
    have hs : (fun w => ((χ j j w : ℂ) * fderiv ℂ (b j l) w (Pi.single l 1)
        + v809484 (χ j j) w (Pi.single l 1) * b j l w) * conj (h j w) / v926624 l w)
        = fun w => P l w / v926624 l w + Q l w / v926624 l w := by
      funext w
      simp only [P, Q]
      ring
    rw [hs, integral_add (hPi l) (hQi l)] at hp
    exact eq_neg_of_add_eq_zero_left hp
  calc ∫ w in U j, ((χ j j w * ‖h j w‖ ^ 2 : ℝ) : ℂ)
      = ∫ w in U j, ∑ l, P l w / v926624 l w := by
        apply setIntegral_congr_ae hU.measurableSet
        filter_upwards [w954780] with w hw0 hw
        have hd := A.w494150 j w hw hw0
        have e : ((χ j j w * ‖h j w‖ ^ 2 : ℝ) : ℂ) = (χ j j w : ℂ) * h j w * conj (h j w) := by
          rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          ring
        rw [e]
        calc (χ j j w : ℂ) * h j w * conj (h j w)
            = (χ j j w : ℂ) * (∑ l, fderiv ℂ (b j l) w (Pi.single l 1) / v926624 l w)
              * conj (h j w) := by rw [hd]
          _ = _ := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by simp only [P]; ring
    _ = ∑ l, ∫ w in U j, P l w / v926624 l w := integral_finsetSum _ fun l _ => hPi l
    _ = -∑ l, ∫ w in U j, Q l w / v926624 l w := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => w374571 l
    _ = -∫ w in U j, ∑ i, G χ h b i j j w := by
        rw [← integral_finsetSum _ fun l _ => hQi l]
        congr 1
        apply setIntegral_congr_fun hU.measurableSet
        intro w hw
        simp only [G]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, A.w579535 j w hw, w362054]
        push_cast
        rw [one_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by simp only [Q, field]; ring
    _ = -∑ i, ∫ w in U j, G χ h b i j j w := by
        rw [integral_finsetSum _ fun i _ => w798075 w024272 A i j j (Or.inr rfl)]

lemma w018069 (w024272 : w337106) (w563048 : w710782) (w151962 : v818345) (A : w731189 U V T χ h b) (j : J) :
    ∀ w ∈ U j, χ j j w * ‖h j w‖ ^ 2 = 0 := by
  have key : ∀ j, ((∫ w in U j, χ j j w * ‖h j w‖ ^ 2 : ℝ) : ℂ) =
      -∑ i, ∫ w in U i, G χ h b i j i w := by
    intro j
    rw [← integral_complex_ofReal, v940843 w024272 w563048 A j]
    congr 1
    exact Finset.sum_congr rfl fun i _ => v225764 A w151962 i j
  have hsum : ∑ j, (∫ w in U j, χ j j w * ‖h j w‖ ^ 2) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [key, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp [v779542 w024272 A]
  have hnn : ∀ k, 0 ≤ ∫ w in U k, χ k k w * ‖h k w‖ ^ 2 := fun k =>
    setIntegral_nonneg (A.isOpen k k).1.measurableSet
      fun w hw => mul_nonneg ((A.smooth k k).2 w hw) (sq_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 hsum j (Finset.mem_univ _)
  obtain ⟨C, w768911, hC, w819175⟩ := A.compact j
  have hU := (A.isOpen j j).1
  have hcont : ContinuousOn (fun w => χ j j w * ‖h j w‖ ^ 2) (U j) :=
    (A.smooth j j).1.continuousOn.mul ((A.w357069 j).1.continuousOn.norm.pow 2)
  have hint : IntegrableOn (fun w => χ j j w * ‖h j w‖ ^ 2) (U j) :=
    (hcont.mono w768911).integrableOn_compact hC |>.of_forall_sdiff_eq_zero hU.measurableSet
      fun w hw => by simp [w819175 w hw]
  rw [setIntegral_eq_zero_iff_of_nonneg_ae ?_ hint] at h0
  · exact Measure.eqOn_open_of_ae_eq h0 hU hcont continuousOn_const
  · filter_upwards [ae_restrict_mem hU.measurableSet] with w hw
    exact mul_nonneg ((A.smooth j j).2 w hw) (sq_nonneg _)

lemma v044035 (w024272 : w337106) (w563048 : w710782) (w151962 : v818345) (A : w731189 U V T χ h b) :
    ∀ j, ∀ w ∈ U j, h j w = 0 := by
  intro j w hw
  have hs := A.w579535 j w hw
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, χ k j w ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at hs
    exact zero_ne_one hs
  have w431140 : w ∈ V k j := by
    by_contra hn
    exact hk (A.support k j w ⟨hw, hn⟩)
  have hT := A.transition k j w w431140
  have hTU : T k j w ∈ U k := (A.isOpen j k).2.2 hT.1
  have h1 := w018069 w024272 w563048 w151962 A k _ hTU
  rw [A.agree k k j w w431140] at h1
  have : h k (T k j w) = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hk
    · simpa using h2
  rw [A.top k j w w431140, this, mul_zero]

end atlas

end w381550

theorem w381550 : w003503 := by
  intro w024272 w563048 w151962 n J _ U V T χ h b A
  exact w381550.v044035 w024272 w563048 w151962 A

end w439130.w691679
