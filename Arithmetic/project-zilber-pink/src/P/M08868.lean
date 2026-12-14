import P.M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w581521.v783488
open w810138.w468798 w228282.w468798

section Closure
variable {d : Type} {D : Set (d → ℂ)}

private def w415913 {n p : Type} (D : Set (d → ℂ)) (M : (d → ℂ) → Matrix n p ℂ) : Prop :=
  ∀ i j, w305501 D fun w => M w i j

private theorem w789481 (h0 : w314287) {φ ψ : (d → ℂ) → ℂ} (hφ : w305501 D φ) (hψ : w305501 D ψ) :
    w305501 D fun w => φ w + ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).1

private theorem w985649 (h0 : w314287) {φ ψ : (d → ℂ) → ℂ} (hφ : w305501 D φ) (hψ : w305501 D ψ) :
    w305501 D fun w => φ w * ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).2

private theorem w975615 (h0 : w314287) (z : ℂ) : w305501 D fun _ => z := by
  have h := (h0 _ d D id).2.1 (MvPolynomial.C z)
  simp only [MvPolynomial.eval_C] at h
  exact h

private theorem w295392 (h0 : w314287) {κ : Type} (s : Finset κ) {f : κ → (d → ℂ) → ℂ}
    (hf : ∀ k, w305501 D (f k)) : w305501 D fun w => ∑ k ∈ s, f k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w975615 h0 (D := D) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact w789481 h0 (hf k) ih

private theorem w409034 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = MvPolynomial.eval (fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ).det ∧
      ∀ i j, A.adjugate i j =
        MvPolynomial.eval (fun e : n × n => A e.1 e.2) ((mvPolynomialX n n ℂ).adjugate i j) := by
  have hX : (MvPolynomial.eval fun e : n × n => A e.1 e.2).mapMatrix (mvPolynomialX n n ℂ) = A := by
    ext i j
    simp [mvPolynomialX]
  refine ⟨?_, fun i j => ?_⟩
  · rw [RingHom.map_det, hX]
  · have h := congrFun (congrFun (RingHom.map_adjugate
      (MvPolynomial.eval fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ)) i) j
    rw [hX] at h
    rw [← h]
    rfl

private theorem w764803 (h0 : w314287) {n p q : Type} [Fintype p] {A : (d → ℂ) → Matrix n p ℂ}
    {B : (d → ℂ) → Matrix p q ℂ} (hA : w415913 D A) (hB : w415913 D B) :
    w415913 D fun w => A w * B w := by
  intro i j
  simp only [Matrix.mul_apply]
  exact w295392 h0 _ fun k => w985649 h0 (hA i k) (hB k j)

private theorem w068891 (h0 : w314287) {n p : Type} {A B : (d → ℂ) → Matrix n p ℂ}
    (hA : w415913 D A) (hB : w415913 D B) : w415913 D fun w => A w - B w := by
  intro i j
  have h := w789481 h0 (hA i j) (w985649 h0 (w975615 h0 (-1)) (hB i j))
  simpa [sub_eq_add_neg] using h

private theorem w434800 (h0 : w314287) {κ n p : Type} [Fintype κ] {φ : κ → (d → ℂ) → ℂ}
    {B : κ → (d → ℂ) → Matrix n p ℂ} (hφ : ∀ k, w305501 D (φ k)) (hB : ∀ k, w415913 D (B k)) :
    w415913 D fun w => ∑ k, φ k w • B k w := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact w295392 h0 _ fun k => w985649 h0 (hφ k) (hB k i j)

private theorem w800126 (h0 : w314287) {n : Type} [Fintype n] [DecidableEq n]
    {A : (d → ℂ) → Matrix n n ℂ} (hA : w415913 D A) (w557112 : ∀ w ∈ D, (A w).det ≠ 0) :
    w415913 D fun w => (A w)⁻¹ := by
  intro i j
  have hφ : ∀ e : n × n, w305501 D fun w => A w e.1 e.2 := fun e => hA e.1 e.2
  have hd : w305501 D fun w => (A w).det := by
    simp only [fun w => (w409034 (A w)).1]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hadj : w305501 D fun w => (A w).adjugate i j := by
    simp only [fun w => (w409034 (A w)).2 i j]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hinv := (h0 _ d D id).2.2.2.1 _ hd w557112
  have h := w985649 h0 hinv hadj
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h

end Closure

section w289150
variable {g : w207321} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : w369767 g m} {v1 : w541248 g}
  {C : w591428 U v1} {α : ℂ → w541248 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private theorem w449082 :
    w906474 ℂ C.G C.W ∧ ∀ v ∈ C.W, (C.G v).det ≠ 0 := by
  refine ⟨fun i j v w573381 => ?_, fun v w573381 => ?_⟩
  · have h := ((C.w835628 v w573381).inv (C.ne v w573381).1).mul (C.w681595 i j v (C.sub w573381))
    exact h
  · simp [w591428.G, (C.ne v w573381).1, (C.ne v w573381).2]

private theorem w698524 (X : w289150 C α ρ a) :
    w906474 ℂ (fun w => C.G (X.s w)) X.D ∧ ∀ w ∈ X.D, (C.G (X.s w)).det ≠ 0 := by
  refine ⟨fun i j w hw => ?_, fun w hw => w449082.2 _ (X.w086263 w hw).1⟩
  exact (w449082.1 i j _ (X.w086263 w hw).1).comp (X.w548328 w hw)

private theorem w865749 (X : w289150 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) :
    w069117 ℂ (fun y => C.G (X.s y)) w v = C.G (X.s w) *
      ∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) • C.B k (X.s w) := by
  have w217322 := (X.w086263 w hw).1
  have hchain : w069117 ℂ (fun y => C.G (X.s y)) w v = w069117 ℂ C.G (X.s w) (fderiv ℂ X.s w v) := by
    ext i j
    have hG := (w449082.1 i j _ w217322).differentiableAt
    have hs := (X.w548328 w hw).differentiableAt
    simp only [w069117, of_apply]
    rw [show (fun y => C.G (X.s y) i j) = (fun v => C.G v i j) ∘ X.s from rfl,
      fderiv_comp w hG hs, ContinuousLinearMap.comp_apply]
  rw [hchain]
  exact C.conn _ w217322 _

private theorem w408439 (X : w289150 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) (k : w612121 g) :
    fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) =
      fderiv ℂ (fun y => X.ξ y (C.f k)) w v := by
  have w217322 := (X.w086263 w hw).1
  have hx : DifferentiableAt ℂ (fun y => U.x y (C.f k)) (X.s w) :=
    (analyticAt_pi_iff.mp (U.w464246 _ (C.sub w217322)) (C.f k)).differentiableAt
  have hs := (X.w548328 w hw).differentiableAt
  have heq : (fun y => U.x (X.s y) (C.f k)) =ᶠ[𝓝 w] fun y => X.ξ y (C.f k) :=
    Filter.eventually_of_mem (X.w754461.w575932.mem_nhds hw) fun y hy => (X.w086263 y hy).2.2 k
  rw [← heq.fderiv_eq, show (fun y => U.x (X.s y) (C.f k)) = (fun y => U.x y (C.f k)) ∘ X.s from rfl,
    fderiv_comp w hx hs, ContinuousLinearMap.comp_apply]

private theorem w533154 (h1 : w383021) (h2 : w851666) [DecidableEq d1] [DecidableEq d2] (X : w289150 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (i : d1 ⊕ d2) :
    v407895 X.c i w = w069117 ℂ X.w656176 w (Pi.single i 1) * (X.w656176 w)⁻¹ - X.w656176 w *
      (∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w (Pi.single i 1)) •
        C.B k (X.s w)) * (X.w656176 w)⁻¹ := by
  obtain ⟨hK, w110566⟩ := w698524 X
  have hunit : IsUnit (C.G (X.s w)).det := isUnit_iff_ne_zero.mpr (w110566 w hw)
  have w067448 : w906474 ℂ (fun y => (C.G (X.s y))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun y => C.G (X.s y)) hK).2.2 w110566
  have w728137 := ((h1 ℂ _ X.D).1 _ _ _ X.w656176 _ X.w779332 w067448).2 w hw (Pi.single i 1)
  have hinv := (h2 ℂ _ _ (fun y => C.G (X.s y)) w (Pi.single i 1)
    (fun p q => (hK p q).mono (Set.singleton_subset_iff.mpr hw)) (w110566 w hw)).1
  have w266882 : (C.G (X.s w))⁻¹ * C.G (X.s w) = 1 := Matrix.nonsing_inv_mul _ hunit
  unfold v407895 w289150.c
  rw [w728137, hinv, w865749 X w hw, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  simp only [add_mul, mul_neg, neg_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, w266882, Matrix.one_mul, sub_eq_add_neg]

private theorem w953608 (X : w289150 C α ρ a) :
    (∀ j, w305501 X.D fun w => X.ξ w j) ∧ w415913 X.D X.w656176 := by
  have w713276 : ∀ j, X.Q.P j ≠ 0 := by
    intro j hj
    have hlc := X.Q.lc j
    rw [hj, Polynomial.leadingCoeff_zero, zero_dvd_iff] at hlc
    exact X.Q.ne hlc
  exact ⟨fun j => ⟨X.Q.P (.inl j), w713276 _, fun w hw => (X.w228561 w hw).2 (.inl j)⟩,
    fun p q => ⟨X.Q.P (.inr (p, q)), w713276 _, fun w hw => (X.w228561 w hw).2 (.inr (p, q))⟩⟩

private theorem w679143 (w536068 : w021813) (h2b : w223579) (X : w289150 C α ρ a) (k : w612121 g) :
    w415913 X.D fun w => C.B k (X.s w) := by
  intro i j
  have w702157 : AnalyticOnNhd ℂ (fun y p => U.x y (C.f p)) C.W := fun v w573381 =>
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp (U.w464246 v (C.sub w573381)) (C.f p)
  have hT : X.s '' X.D ⊆ C.W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (X.w086263 w hw).1
  have w172530 : (X.s '' X.D).Nonempty := by
    obtain ⟨u, hu⟩ := X.w754461.ne
    exact ⟨_, _, X.w754461.maps hu, rfl⟩
  obtain ⟨R, ⟨_, ⟨w579066, hw0, rfl⟩, w221876⟩, hRT⟩ := w536068 (w612121 g) C.W (X.s '' X.D)
    (fun y p => U.x y (C.f p)) (fun v => C.B k v i j) C.isOpen w702157 C.w667821
    (C.w587397 k i j).continuousOn (C.w474799 k i j) hT w172530
  have hx : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.w086263 w hw).2.2 p
  have w974712 := (w953608 X).1
  refine h2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (w612121 g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => C.B k (X.s w) i j) R X.w754461.w575932 X.w754461.conv.isPreconnected
    (fun l => analyticOnNhd_pi_iff.mp (analyticOnNhd_id (𝕜 := ℂ)) l)
    (fun p => ⟨analyticOnNhd_pi_iff.mp X.w004171 (C.f p), w974712 (C.f p)⟩) ⟨w579066, hw0, ?_⟩ ?_
  · rw [← hx w579066 hw0]
    exact w221876
  · intro w hw
    have h := hRT (X.s w) ⟨w, hw, rfl⟩
    show w634623 R (fun p => X.ξ w (C.f p)) (C.B k (X.s w) i j) = 0
    rw [← hx w hw]
    exact h

end w289150

theorem w052843 : w047983 := by
  intro h1 h2 h0 w536068 h2b h4 g m d1 d2 _ _ _ _ _ U v1 C α ρ a X
  obtain ⟨hK, w110566⟩ := w698524 X
  have w224011 : ∀ w ∈ X.D, (X.w656176 w).det ≠ 0 := fun w hw => (X.w086263 w hw).2.1
  have w067448 : w906474 ℂ (fun w => (C.G (X.s w))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun w => C.G (X.s w)) hK).2.2 w110566
  obtain ⟨w974712, w256416⟩ := w953608 X
  have hopen : IsOpen X.D := X.w754461.w575932
  refine ⟨((h1 ℂ _ X.D).1 _ _ _ X.w656176 _ X.w779332 w067448).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp [w289150.c, w224011 w hw, w110566 w hw]
  · intro u hu
    have hmem := X.w754461.maps hu
    have w557112 := w110566 _ hmem
    rw [X.w479701 u hu] at w557112
    simp only [w289150.c, (X.val u hu).2.2, X.w479701 u hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr w557112)
  · intro i p q
    have w677634 : w415913 X.D fun w => w069117 ℂ X.w656176 w (Pi.single i 1) := fun p q =>
      h4.1 _ X.D (fun w => X.w656176 w p q) _ hopen (X.w779332 p q) (w256416 p q)
    have w670132 : ∀ k, w305501 X.D fun w => fderiv ℂ (fun y => X.ξ y (C.f k)) w (Pi.single i 1) :=
      fun k => h4.1 _ X.D (fun w => X.ξ w (C.f k)) _ hopen (analyticOnNhd_pi_iff.mp X.w004171 _)
        (w974712 _)
    have key := w068891 h0 (w764803 h0 w677634 (w800126 h0 w256416 w224011))
      (w764803 h0 (w764803 h0 w256416
        (w434800 h0 w670132 fun k => w679143 w536068 h2b X k))
        (w800126 h0 w256416 w224011))
    obtain ⟨P, hP, w883164⟩ := key p q
    refine ⟨P, hP, fun w hw => ?_⟩
    have h := w533154 h1 h2 X w hw i
    simp only [w408439 X w hw] at h
    show w634623 P (id w) (v407895 X.c i w p q) = 0
    rw [h]
    exact w883164 w hw
  · intro w hw i hi
    rw [w533154 h1 h2 X w hw i, hi]
    simp

end w581521.v783488
