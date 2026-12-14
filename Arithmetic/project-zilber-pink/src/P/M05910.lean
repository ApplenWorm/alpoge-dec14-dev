import Mathlib
import P.M65277
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

section w305501

variable {d : Type}

private lemma w593760 [Fintype d] {κ : Type} {D : Set (d → ℂ)} {φ : (d → ℂ) → κ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (fun w => φ w k) D) (R : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (φ w) R) D := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (A := ℂ) h R

private lemma w478589 [Fintype d] {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D) (hφ : AnalyticOnNhd ℂ φ D)
    (R : Polynomial (MvPolynomial κ ℂ)) : AnalyticOnNhd ℂ (fun w => w634623 R (ξ w) (φ w)) D := by
  have expand : ∀ w, w634623 R (ξ w) (φ w) = ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval (ξ w) (R.coeff i) * φ w ^ i := by
    intro w
    unfold w634623
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  simp_rw [expand]
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (w593760 hξ _ w hw).mul ((hφ w hw).pow i)

private lemma w095822 [Fintype d] {D : Set (d → ℂ)} (i : d) :
    AnalyticOnNhd ℂ (fun w : d → ℂ => w i) D :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _

private lemma w090518 (n0 : w314287) {κ : Type} {D : Set (d → ℂ)}
    {φ : (d → ℂ) → κ → ℂ} (h : ∀ k, w305501 D fun w => φ w k) (R : MvPolynomial κ ℂ) :
    w305501 D fun w => MvPolynomial.eval (φ w) R :=
  (n0 (d → ℂ) d D id).1 κ φ R h

private lemma w471267 (n0 : w314287) (D : Set (d → ℂ)) (i : d) : w305501 D fun w => w i := by
  show w073487 D id fun w => w i
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)

private lemma w022016 (n0 : w314287) {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, w305501 D fun w => ξ w k) (hφ : w305501 D φ)
    (R : Polynomial (MvPolynomial κ ℂ)) : w305501 D fun w => w634623 R (ξ w) (φ w) :=
  (n0 (d → ℂ) d D id).2.2.2.2.2 κ ξ φ R hξ hφ

private lemma w789481 (n0 : w314287) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : w305501 D φ)
    (hψ : w305501 D ψ) : w305501 D fun w => φ w + ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).1

private lemma w985649 (n0 : w314287) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : w305501 D φ)
    (hψ : w305501 D ψ) : w305501 D fun w => φ w * ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).2

private lemma w975615 (n0 : w314287) (D : Set (d → ℂ)) (c : ℂ) : w305501 D fun _ => c := by
  show w073487 D id fun _ => c
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.C c)

private lemma w618037 (n0 : w314287) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : w305501 D φ)
    (hψ : w305501 D ψ) : w305501 D fun w => φ w - ψ w := by
  simpa [sub_eq_add_neg] using w789481 n0 hφ (w985649 n0 (w975615 n0 D (-1)) hψ)

private lemma w295392 (n0 : w314287) {D : Set (d → ℂ)} {ι : Type} (s : Finset ι)
    {φ : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, w305501 D (φ i)) : w305501 D fun w => ∑ i ∈ s, φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w975615 n0 D 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact w789481 n0 (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma w582066 [Fintype d] (n1 : w966260) {a : ℂ → d → ℂ} {Δ : Set ℂ} {D : Set (d → ℂ)}
    (hA : w309090 a Δ D) {δ : (d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ δ D) (hn : w305501 D δ)
    (h0 : ∀ u ∈ Δ, δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨u0, hu0⟩ := hA.ne
  exact (n1 d).1 D δ a u0 hA.w575932 hA.conv.isPreconnected han hn (hA.ind u0 hu0)
    (Filter.eventually_of_mem (hA.isOpen.mem_nhds hu0) fun u hu => ⟨hA.maps hu, h0 u hu⟩)

end w305501

private lemma w702720 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {w z : E} (hf : DifferentiableAt ℂ f w)
    (h : ∀ i, fderiv ℂ (fun y => f y i) w z = 0) : fderiv ℂ f w z = 0 := by
  funext i
  have := congrArg (fun L : E →L[ℂ] ℂ => L z) (fderiv_apply hf i)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at this
  rw [← this, h i, Pi.zero_apply]

private lemma w273579.v705030 {d ι : Type} (Q : w273579 d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h
  have := Q.lc j
  rw [h, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

section w289150

variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : w369767 g m}
  {v1 : w541248 g} {C : w591428 U v1} {α : ℂ → w541248 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private lemma v375591.w057276 (X : v375591 C α ρ a) (j : m ⊕ w768082 g × w768082 g) :
    w305501 X.D fun w => Sum.elim (X.ξ w) (fun e : w768082 g × w768082 g => X.w656176 w e.1 e.2) j := by
  refine ⟨X.Q.P j, X.Q.v705030 j, fun w hw => ?_⟩
  exact (X.w228561 w hw).2 j

private lemma v375591.w872552 (X : v375591 C α ρ a) (j : m) :
    AnalyticOnNhd ℂ (fun w => X.ξ w j) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.w004171 w hw) j

private lemma v375591.w343939 (X : v375591 C α ρ a) (p : w612121 g) :
    AnalyticOnNhd ℂ (fun w => X.σ w p) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.w484214 w hw) p

private lemma v375591.w090418 (n0 : w314287) (n1 : w966260) (X : v375591 C α ρ a)
    {φ : (d1 ⊕ d2 → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ X.D) (hn : w305501 X.D φ)
    {R : Polynomial (MvPolynomial d1 ℂ)} (hR : R ≠ 0)
    (h0 : ∀ u ∈ X.Δ, w634623 R (fun i => a u (.inl i)) (φ (a u)) = 0) :
    w073487 X.D (fun w i => w (.inl i)) φ := by
  have han' := w478589 (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ)
    (fun i => w095822 (Sum.inl i : d1 ⊕ d2)) han R
  have hn' := w022016 (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ) n0
    (fun i => w471267 n0 X.D (Sum.inl i : d1 ⊕ d2)) hn R
  exact ⟨R, hR, w582066 n1 X.w754461 han' hn' h0⟩

private lemma v375591.w847882 (X : v375591 C α ρ a) (j : m) : w305501 X.D fun w => X.ξ w j := by
  simpa using X.w057276 (.inl j)

private lemma v375591.w996841 (X : v375591 C α ρ a) (k l : w768082 g) : w305501 X.D fun w => X.w656176 w k l := by
  simpa using X.w057276 (.inr (k, l))

private lemma w289150.w046727 (w261273 : w021813) (w200324 : w223579) (X : w289150 C α ρ a) (j : m) :
    w305501 X.D fun w => U.x (X.s w) j := by
  obtain ⟨u0, hu0⟩ := X.w754461.ne
  have hT : (X.s '' X.D).Nonempty := ⟨X.s (a u0), a u0, X.w754461.maps hu0, rfl⟩
  have w311479 : AnalyticOnNhd ℂ (fun v (p : w612121 g) => U.x v (C.f p)) C.W := fun v w573381 =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.w464246 v (C.sub w573381)) (C.f p)
  have hcont : ContinuousOn (fun v => U.x v j) C.W := fun v w573381 =>
    (analyticAt_pi_iff.1 (U.w464246 v (C.sub w573381)) j).continuousAt.continuousWithinAt
  obtain ⟨R, ⟨_, ⟨w579066, hw0, rfl⟩, w221876⟩, hR⟩ := w261273 (w612121 g) C.W (X.s '' X.D)
    (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen w311479 C.w667821 hcont (C.w846424 j)
    (Set.image_subset_iff.2 fun w hw => (X.w086263 w hw).1) hT
  have w484438 : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.w086263 w hw).2.2 p
  refine w200324 (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (w612121 g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => U.x (X.s w) j) R X.w754461.w575932 X.w754461.conv.isPreconnected
    (fun i => w095822 i)
    (fun k => ⟨X.w872552 (C.f k), X.w847882 (C.f k)⟩) ⟨w579066, hw0, ?_⟩ ?_
  · rw [← w484438 w579066 hw0]
    exact w221876
  · intro w hw
    show w634623 R (fun p => X.ξ w (C.f p)) (U.x (X.s w) j) = 0
    rw [← w484438 w hw]
    exact hR (X.s w) ⟨w, hw, rfl⟩

private lemma w289150.w710056 (n0 : w314287) (n1 : w966260) (w261273 : w021813) (w200324 : w223579) (X : w289150 C α ρ a) :
    ∀ w ∈ X.D, U.x (X.s w) = X.ξ w := by
  intro w hw
  funext j
  have han : AnalyticOnNhd ℂ (fun w => U.x (X.s w) j - X.ξ w j) X.D := fun w hw =>
    ((analyticAt_pi_iff.1 (U.w464246 _ (C.sub (X.w086263 w hw).1)) j).comp (X.w548328 w hw)).sub
      (X.w872552 j w hw)
  have hn := w618037 n0 (X.w046727 w261273 w200324 j) (X.w847882 j)
  refine sub_eq_zero.1 (w582066 n1 X.w754461 han hn (fun u hu => ?_) w hw)
  simp [X.w479701 u hu, (X.val u hu).2.1]

private lemma w289150.v347674 (n0 : w314287) (n1 : w966260) (hP : v930451 C α ρ a) (X : w289150 C α ρ a) :
    ∀ w ∈ X.D, (X.w656176 w).toBlocks₁₂ = sym (X.σ w) * (X.w656176 w).toBlocks₂₂ := by
  intro w hw
  ext i j
  have hsym : ∀ k, AnalyticOnNhd ℂ (fun w => sym (X.σ w) i k) X.D ∧
      w305501 X.D fun w => sym (X.σ w) i k := by
    intro k
    by_cases h : i ≤ k
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.w343939 _, X.w395416 _⟩
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.w343939 _, X.w395416 _⟩
  have han : AnalyticOnNhd ℂ (fun w => X.w656176 w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.w656176 w (.inr k) (.inr j)) X.D := fun w hw =>
    (X.w779332 _ _ w hw).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hsym k).1 w hw).mul (X.w779332 _ _ w hw))
  have hn : w305501 X.D fun w => X.w656176 w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.w656176 w (.inr k) (.inr j) :=
    w618037 n0 (X.w996841 _ _) (w295392 n0 _ fun k _ => w985649 n0 (hsym k).2 (X.w996841 _ _))
  have hz := w582066 n1 X.w754461 han hn (fun u hu => ?_) w hw
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, sub_eq_zero] using hz
  have w573381 : α u ∈ U.Ω := C.sub (hP.mem (X.sub hu))
  have hfl := congrArg (fun M => M i j) (C.flag (α u) w573381)
  simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.of_apply] at hfl
  simp only [(X.val u hu).1, (X.val u hu).2.2, w591428.G, Matrix.smul_apply, smul_eq_mul]
  rw [hfl, Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma v375591.w446409 (n0 : w314287) (n1 : w966260) (w809400 : w677466)
    (X : v375591 C α ρ a) {φ : (d1 ⊕ d2 → ℂ) → ℂ} {ψ : ℂ → ℂ} (han : AnalyticOnNhd ℂ φ X.D)
    (hn : w305501 X.D φ) (hψ : w073487 (ball 0 ρ) (fun u i => a u (.inl i)) ψ)
    (w107972 : ∀ u ∈ X.Δ, φ (a u) = ψ u) :
    ∀ w ∈ X.D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0 := by
  obtain ⟨R, hR, w184270⟩ := hψ
  have halg := X.w090418 n0 n1 han hn hR fun u hu => by
    rw [w107972 u hu]
    exact w184270 u (X.sub hu)
  exact w809400.2 d1 d2 X.D φ X.w754461.w575932 han halg

private lemma w289150.w469430 (n0 : w314287) (n1 : w966260) (w809400 : w677466) (hP : v930451 C α ρ a)
    (X : w289150 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.σ w z = 0 :=
  w702720 (X.w484214 w hw).differentiableAt fun p =>
    X.w446409 n0 n1 w809400 (X.w343939 p) (X.w395416 p) (hP.w978944 p)
      (fun u hu => by simp [(X.val u hu).1]) w hw z hz

private lemma w289150.w576803 (n0 : w314287) (n1 : w966260) (w809400 : w677466) (hP : v930451 C α ρ a)
    (X : w289150 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.s w z = 0 := by
  have w217322 := (X.w086263 w hw).1
  have w995398 : DifferentiableAt ℂ (fun v (p : w612121 g) => U.x v (C.f p)) (X.s w) :=
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.w464246 _ (C.sub w217322)) (C.f p)).differentiableAt
  have w361782 : DifferentiableAt ℂ X.s w := (X.w548328 w hw).differentiableAt
  have heq : (fun v (p : w612121 g) => U.x v (C.f p)) ∘ X.s =ᶠ[𝓝 w] fun y p => X.ξ y (C.f p) :=
    Filter.eventually_of_mem (X.w754461.w575932.mem_nhds hw) fun y hy =>
      funext fun p => (X.w086263 y hy).2.2 p
  have w117084 : DifferentiableAt ℂ (fun y (p : w612121 g) => X.ξ y (C.f p)) w :=
    (analyticAt_pi_iff.2 fun p => X.w872552 (C.f p) w hw).differentiableAt
  have w579418 : fderiv ℂ (fun y (p : w612121 g) => X.ξ y (C.f p)) w z = 0 :=
    w702720 w117084 fun p =>
      X.w446409 n0 n1 w809400 (X.w872552 (C.f p)) (X.w847882 (C.f p))
        (hP.w846424 (C.f p)) (fun u hu => by simp [(X.val u hu).2.1]) w hw z hz
  apply C.w667821 _ w217322
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w w995398 w361782, heq.fderiv_eq, w579418]

end w289150

theorem w925874 : w227278 := by
  intro n0 n1 w261273 w200324 w809400 g m d1 d2 _ _ _ U v1 C α ρ a hP X w hw
  exact ⟨X.w710056 n0 n1 w261273 w200324 w hw, X.v347674 n0 n1 hP w hw, fun z hz =>
    ⟨X.w469430 n0 n1 w809400 hP w hw z hz, X.w576803 n0 n1 w809400 hP w hw z hz⟩⟩

end w810138.w468798
