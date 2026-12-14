import Mathlib
import P.M83901
import P.M89722
import P.M28778
import P.M04142
import P.M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w179731

open Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem w622858 : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

theorem w098244 : IsOpen w099071.v017302 := by
  show IsOpen {u : ℂ | 0 < u.im}
  exact isOpen_lt continuous_const Complex.continuous_im

theorem w655291 {O : Set ℂ} (h : IsOpen O) (w713276 : O.Nonempty) : ¬ O.Countable :=
  fun hc => (h.measure_pos MeasureTheory.volume w713276).ne' (hc.measure_zero MeasureTheory.volume)

theorem w027130 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ w099071.v017302) : w099071.w091073 g z ∈ w099071.v017302 := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show w099071.w091073 g (τ : ℂ) ∈ w099071.v017302
  rw [w099071.I.w523531]
  exact (g • τ).2

theorem w329588 (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ w099071.v017302) :
    w099071.w091073 (g * h) z = w099071.w091073 g (w099071.w091073 h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show w099071.w091073 (g * h) (τ : ℂ) = w099071.w091073 g (w099071.w091073 h (τ : ℂ))
  rw [w099071.I.w523531, w099071.I.w523531, w099071.I.w523531, mul_smul]

theorem w184220 (z : ℂ) : w099071.w091073 1 z = z := by
  simp [w099071.w091073]

theorem w651934 (h : SL(2, ℤ)) {w : ℂ} (hw : w ∈ w099071.v017302) : w099071.w091073 h (w099071.w091073 h⁻¹ w) = w := by
  rw [← w329588 _ _ hw, mul_inv_cancel, w184220]

theorem w803595 (g : SL(2, ℤ)) : ContinuousOn (w099071.w091073 g) w099071.v017302 := by
  unfold w099071.w091073
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact w644064 g hz

theorem w978696 {n : ℕ} (P : w099071.w558414 n) (k : Fin n) :
    ContinuousOn (fun u => P.β u k) w099071.v017302 := by
  have hee : Continuous w099071.w221971 := by
    unfold w099071.w221971
    fun_prop
  have h2 : ContinuousOn (fun u => P.φ k (w099071.w221971 u)) w099071.v017302 :=
    (P.diff k).continuousOn.comp hee.continuousOn (fun u hu => w099071.P.w171634.w657218 hu)
  show ContinuousOn (fun u => (P.e k : ℂ) * u + P.φ k (w099071.w221971 u)) w099071.v017302
  exact (by fun_prop : Continuous fun u : ℂ => (P.e k : ℂ) * u).continuousOn.add h2

theorem w907516 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : w099071.w558414 n) (i : Fin n) :
    ContinuousOn (fun u => w099071.I.w040099 γ P u i) w099071.v017302 := by
  show ContinuousOn (fun u => w099071.w091073 (γ i) (P.β u i)) w099071.v017302
  exact (w803595 (γ i)).comp (w978696 P i)
    (fun u hu => w099071.P.w171634.w857373 P hu i)

theorem w680227 (hJ1 : w099071.P.w585370) (w797805 : w099071.P.w625609) (w932243 : w099071.I.w974180) (h2 : w099071.I.w932084)
    {n : ℕ} (X : w099071.I.v232698 n) (i : Fin n) (hi : i ∈ X.S0) (h : SL(2, ℤ)) :
    ∃ (γ : Fin n → SL(2, ℤ)) (P : w099071.w558414 n) (m : ℤ), w099071.Over P X.C ∧
      w099071.I.w767388 X.α0 (w099071.I.w040099 γ P) ∧ 0 < P.e i ∧ γ i = h * ModularGroup.T ^ m := by
  classical
  have hiS : i ∈ X.C.S := X.w933410 hi
  obtain ⟨Y, B, w351976, w027163, w597346, -⟩ := w797805 n X.C i hiS
  let U : Set ℂ := w099071.v017302 ∩ w099071.w091073 h⁻¹ ⁻¹' {w | Y < w.im}
  have hUo : IsOpen U := (w803595 h⁻¹).isOpen_inter_preimage w098244
    (isOpen_lt continuous_const Complex.continuous_im)
  let t : ℂ := ((|Y| + 1 : ℝ) : ℂ) * Complex.I
  have ht : t ∈ w099071.v017302 := by
    show 0 < t.im
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity
  have hw0 : w099071.w091073 h t ∈ U := by
    refine ⟨w027130 h ht, ?_⟩
    show Y < (w099071.w091073 h⁻¹ (w099071.w091073 h t)).im
    rw [← w329588 _ _ ht, inv_mul_cancel, w184220]
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    linarith [le_abs_self Y]
  have w005232 := h2 n X i hiS (w027130 h ht)
  obtain ⟨z, w453528, hz⟩ := mem_closure_iff.1 w005232 U hUo hw0
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨α, ⟨w001299, w926174⟩, u0, hu0, rfl⟩ := hz
  obtain ⟨w200809, w167028, w964420, rfl⟩ := w001299
  let O : Set ℂ := w099071.v017302 ∩ (fun v => w099071.I.w040099 w200809 w167028 v i) ⁻¹' U
  have hOo : IsOpen O := (w907516 w200809 w167028 i).isOpen_inter_preimage w098244 hUo
  have w358162 : ¬ O.Countable := w655291 hOo ⟨u0, hu0, w453528⟩
  have w554030 : ∀ v ∈ O, ∃ x : (Fin n → SL(2, ℤ)) × B,
      x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ w099071.v017302,
        w099071.I.w040099 (Function.update x.1 i (h * x.1 i)) x.2.1 v' = w099071.I.w040099 w200809 w167028 v := by
    intro v w573381
    have w013285 : v ∈ w099071.v017302 := w573381.1
    have ha : ∀ k, w099071.I.w040099 w200809 w167028 v k ∈ w099071.v017302 :=
      fun k => w027130 _ (w099071.P.w171634.w857373 w167028 w013285 k)
    let z' : Fin n → ℂ :=
      Function.update (w099071.I.w040099 w200809 w167028 v) i (w099071.w091073 h⁻¹ (w099071.I.w040099 w200809 w167028 v i))
    have hz' : ∀ k, z' k ∈ w099071.v017302 := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        simp only [z', Function.update_self]
        exact w027130 _ (ha i)
      · simp only [z', Function.update_of_ne hk]
        exact ha k
    have w261566 : w099071.w289926 z' = w099071.w289926 (w167028.β v) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp only [w099071.w289926, z', Function.update_self]
        rw [w099071.P.w171634.w832631 hJ1 _ (ha i)]
        exact w099071.P.w171634.w832631 hJ1 _ (w099071.P.w171634.w857373 w167028 w013285 i)
      · simp only [w099071.w289926, z', Function.update_of_ne hk]
        exact w099071.P.w171634.w832631 hJ1 _ (w099071.P.w171634.w857373 w167028 w013285 k)
    have hzV : w099071.w289926 z' ∈ X.C.V := by
      rw [w261566]
      exact w964420.1 v w013285
    have w153730 : Y < (z' i).im := by
      simp only [z', Function.update_self]
      exact w573381.2.2
    obtain ⟨β, hβ, u', hu', γ', hγ', hzeq⟩ := w597346 z' hz' hzV w153730
    have w697513 : u' ∈ w099071.v017302 := w099071.w788328 hu'
    refine ⟨(γ', ⟨β, hβ⟩), hγ', u', w697513, ?_⟩
    funext k
    have e1 : z' k = w099071.w091073 (γ' k) (β.β u' k) := congrFun hzeq k
    by_cases hk : k = i
    · rw [hk] at e1 ⊢
      simp only [z', Function.update_self] at e1
      show w099071.w091073 (Function.update γ' i (h * γ' i) i) (β.β u' i) = w099071.I.w040099 w200809 w167028 v i
      rw [Function.update_self, w329588 _ _ (w099071.P.w171634.w857373 β w697513 i), ← e1,
        w651934 h (ha i)]
    · simp only [z', Function.update_of_ne hk] at e1
      show w099071.w091073 (Function.update γ' i (h * γ' i) k) (β.β u' k) = w099071.I.w040099 w200809 w167028 v k
      rw [Function.update_of_ne hk, ← e1]
  have : Countable SL(2, ℤ) := w622858
  have : Countable B := w351976.countable.to_subtype
  obtain ⟨x0, -⟩ := w554030 u0 ⟨hu0, w453528⟩
  have : Nonempty ((Fin n → SL(2, ℤ)) × B) := ⟨x0⟩
  let spec : ℂ → (Fin n → SL(2, ℤ)) × B → Prop := fun v x =>
    x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ w099071.v017302,
      w099071.I.w040099 (Function.update x.1 i (h * x.1 i)) x.2.1 v' = w099071.I.w040099 w200809 w167028 v
  let pick : ℂ → (Fin n → SL(2, ℤ)) × B := fun v =>
    if w573381 : ∃ x, spec v x then Classical.choose w573381 else Classical.arbitrary _
  have w816570 : ∀ v ∈ O, spec v (pick v) := by
    intro v w573381
    have hex : ∃ x, spec v x := w554030 v w573381
    simp only [pick, dif_pos hex]
    exact Classical.choose_spec hex
  let A : (Fin n → SL(2, ℤ)) × B → ℂ → Fin n → ℂ := fun x =>
    w099071.I.w040099 (Function.update x.1 i (h * x.1 i)) x.2.1
  have hA : ∀ x, w099071.I.w650034 X.C (A x) := fun x => ⟨_, x.2.1, (w027163 x.2.1 x.2.2).1, rfl⟩
  have w725415 := w932243 n X.C X.α0 (w099071.I.w040099 w200809 w167028) ⟨i, hiS⟩ ⟨w200809, w167028, w964420, rfl⟩ w926174
    ((Fin n → SL(2, ℤ)) × B) A hA ∅ O pick Set.countable_empty (fun v w573381 => w573381.1)
    (fun v w573381 _ => (w816570 v w573381).2)
  obtain ⟨v, w772319, w572984⟩ : ∃ v ∈ O, w099071.I.w767388 X.α0 (A (pick v)) := by
    by_contra hcon
    push Not at hcon
    apply w358162
    refine Set.Countable.mono ?_ w725415
    intro v w573381
    exact ⟨w573381, Or.inr (hcon v w573381)⟩
  obtain ⟨hT, -⟩ := w816570 v w772319
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hT
  refine ⟨Function.update (pick v).1 i (h * (pick v).1 i), (pick v).2.1, m,
    (w027163 _ (pick v).2.2).1, w572984, (w027163 _ (pick v).2.2).2, ?_⟩
  rw [Function.update_self, hm]

end

end w099071.I.w179731

namespace w099071.I

open scoped MatrixGroups

theorem w159029 (hJ1 : w099071.P.w585370) (w797805 : w099071.P.w625609) (w932243 : w099071.I.w974180) (h2 : w099071.I.w932084) :
    w099071.I.w932197 := by
  intro n X i hi
  constructor
  · obtain ⟨γ, P, m, w330382, hg, he, hγ⟩ := w179731.w680227 hJ1 w797805 w932243 h2 X i hi 1
    refine ⟨γ, P, w330382, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [w099071.I.w162896]
    rw [hγ, one_mul, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [w099071.I.v728589]
  · obtain ⟨γ, P, m, w330382, hg, he, hγ⟩ :=
      w179731.w680227 hJ1 w797805 w932243 h2 X i hi ModularGroup.S
    refine ⟨γ, P, w330382, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [w099071.I.w162896]
    rw [hγ, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_S, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [w099071.I.v728589, Matrix.mul_apply, Fin.sum_univ_two]

theorem w906820 (w658379 : w099071.I.w932197) : w099071.I.w835492 :=
  w099071.I.w637448 w099071.I.w154305 w099071.I.w480324 w658379

end w099071.I
