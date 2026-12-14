import P.M62199
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185.w045111
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

theorem w243277 : G.q G.top G.top = 1 := G.w243277
theorem w632751 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.w317159 f y = G.w317159 f' y := by
  simp only [w451715.w317159, v024928, h.fderiv_eq]
theorem w342984 {X Y : E n →L[ℝ] E n} (h : v034485 X = v034485 Y) : G.w076561 X = G.w076561 Y := by
  simp only [w451715.w076561, h]
theorem w803831 (X Y : E n →L[ℝ] E n) : v034485 (X - Y) = v034485 X - v034485 Y := by
  unfold v034485
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1
  abel
theorem w809575 (X Y : E n →L[ℝ] E n) : G.w076561 (X - Y) = G.w076561 X - G.w076561 Y := by
  simp only [w451715.w076561, w803831, ContinuousLinearMap.comp_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem w378328 (A : V →L[ℂ] V) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem w861287 (A : V →L[ℂ] ℂ) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem w550123 (w133764 : ∀ w, G.w136914 w = ∑ j, w j • G.a' j) {W : E n → E n} {F : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y)
    (hF : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => G.w136914 (W z) (F z)) y := by
  have : (fun z => G.w136914 (W z) (F z)) = fun z => ∑ j, W z j • G.a' j (F z) := funext fun z => by
    rw [w133764]
    simp
  rw [this]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (w378328 _ hF)
theorem w744748 (w133764 : ∀ w, G.w136914 w = ∑ j, w j • G.a' j) (c : ℂ) (w : E n) : G.w136914 (c • w) = c • G.w136914 w := by
  rw [w133764, w133764, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul c (w j) _

def v132842 (k : Fin n) : (E n →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun D := (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I))
  map_add' D D' := by
    change (1 / 2 : ℂ) * ((D _ + D' _) + I * (D _ + D' _)) = _
    ring
  map_smul' c D := by
    change (1 / 2 : ℂ) * (c * D _ + I * (c * D _)) = c * _
    ring
theorem w861181 {φ : E n → ℂ} {D : E n →L[ℝ] ℂ} {y : E n} (h : HasFDerivAt φ D y) (k : Fin n) : v024928 k φ y = v132842 k D := by
  rw [← h.fderiv]
  rfl
theorem w048276 (D : E n →L[ℂ] ℂ) (k : Fin n) : v132842 k (D.restrictScalars ℝ) = 0 := by
  have : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  change (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I)) = 0
  rw [this, map_smul, smul_eq_mul]
  linear_combination (1 / 2 * D (Pi.single k 1)) * I_mul_I
theorem w779367 {φ : E n → ℂ} {θ u : E n → E n} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hθ : DifferentiableAt ℝ θ y)
    (hu : DifferentiableAt ℂ u y) (k : Fin n) :
    v024928 k (fun z => φ z - ∑ j, θ z j * u z j) y = v024928 k φ y - ∑ j, u y j * v024928 k (fun z => θ z j) y := by
  have h1 := fun j => (differentiableAt_pi.1 hθ j).hasFDerivAt
  have h2 := fun j => (differentiableAt_pi.1 hu j).hasFDerivAt.restrictScalars ℝ
  have h3 := hφ.hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).mul (h2 j))
  refine (w861181 h3 k).trans ?_
  rw [map_sub, map_sum, w861181 hφ.hasFDerivAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, w048276, smul_zero, zero_add, w861181 (h1 j), smul_eq_mul]

variable [FiniteDimensional ℂ V]

theorem v777704 (H : w451153) {u v : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (e : ∑ k, u k • G.b k (c • G.top) = ∑ k, v k • G.b k (c • G.top)) (l : Fin n) : u l = v l := by
  obtain ⟨w133764, -, -, -, -, -, -, -, -, -, w533252, -, -⟩ := H n V G
  have w128421 : ∀ k, G.q G.top (G.b' l (G.b k G.top)) = if k = l then 1 else 0 := fun k => by
    have : G.b k (G.b' l G.top) + G.b' l (G.b k G.top) = ((1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single l 1 : E n) k) +
        I * starRingEnd ℂ (I * (Pi.single l 1 : E n) k))) • G.top :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (w133764 (w391106 (w833574 k)) (Pi.single l 1)).2.1
    rw [(w533252 l).2, map_zero, zero_add] at this
    rw [this, map_smul, w243277, smul_eq_mul, mul_one, Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I]
      linear_combination (-1 / 2) * I_mul_I
    · simp
  have := congrArg (fun u => G.q G.top (G.b' l u)) e
  simp only [map_sum, map_smul, w128421, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact mul_right_cancel₀ hc this
theorem w141077 (H : w799279) (g : w427199 n) (w : E n) (c : ℂ) :
    I • G.L g (G.w136914 w (c • G.top)) = ∑ k, (∑ j, w j * g j k) • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, -, w504300⟩ := H n V G
  rw [map_smul, map_smul, w504300, smul_smul, smul_smul, show I * c * -I = c by linear_combination (-c) * I_mul_I,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
theorem w451439 (A1 : w580170) (H : w451153) (H' : w799279) (u : Fin n → ℂ) (c : ℂ) :
    v780494 n 1 (G.N - G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) ∧
      v780494 n 0 (G.N + G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, wt, -, -, -, w533252, -, -⟩ := H n V G
  obtain ⟨w779923, -, p0, w888094, -⟩ := H' n V G
  have w821038 : ∀ k, v780494 n 1 (G.N - G.h) (G.b k G.top) = G.b k G.top := fun k => by
    have w187560 : w654877 (G.N - G.h) (G.b k) (-2) := by
      have h1 := (wt k).2.1
      have h2 := (wt k).2.2.2.2.2.1
      unfold w654877 at h1 h2 ⊢
      rw [sub_mul, mul_sub, show (-2 : ℂ) = -1 - 1 by norm_num, sub_smul, ← h1, ← h2]
      abel
    have e : v780494 n 1 (G.N - G.h) (G.b k G.top) = G.b k (v780494 n 0 (G.N - G.h) G.top) :=
      congrArg (fun A : V →L[ℂ] V => A G.top) ((((A1 _ n (G.N - G.h)).2.2.1 w779923).2.2.2.2.2.2.1 _ w187560).2.1 0)
    rw [e, (p0 _).2 fun j => (w533252 j).2]
  have w085426 : ∀ j k, G.a j (G.b k G.top) = 0 := fun j k => by
    have : G.a j (G.b k G.top) + G.b k (G.a j G.top) = 0 :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (G.w221971 (w833574 j) (w391106 (w833574 k)))
    rwa [(w533252 j).1, map_zero, add_zero] at this
  exact ⟨by simp only [map_sum, map_smul, w821038],
    (w888094 _).2 fun j => by simp only [map_sum, map_smul, w085426, smul_zero, Finset.sum_const_zero]⟩

variable {G} {Z : w990568 n} (K : v827334 G Z) (H : w623878) {c : w289150 n Z.M} (hc : w660551 c) {y : E n} (hy : y ∈ c.target)
include H hc hy

theorem w942729 (s : K.S) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c hc).1 y hy).1
theorem w989935 (s : K.S) : G.w317159 (G.rep (K.ι s) c) y = G.rep (K.ι (K.P.w199037 s)) c y :=
  ((H.w655658 n V G Z K).2.2.2.2.2.2.2.2 c s hc y hy).1.symm
theorem w139184 {s s' : K.S} (a : Z.M → V →L[ℂ] V) (h : ∀ x, K.ι s' x = a x (K.ι s x)) :
    G.rep (K.ι s') c y = G.w745287 a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι s' = fun x => a x (K.ι s x) from funext h]
  exact (((H.w033410 n V G Z).2.1 c ((H.D1 n Z).1 c hc).1 y hy).1 a).2.1 _
theorem w810663 {Ω : Z.M → ℂ} (h0 : ∀ x, Ω x ≠ 0) : w229792 Ω c y ≠ 0 := by
  have d := ((H.D1 n Z).2.2.1 c ((H.D1 n Z).1 c hc).1 y hy).2.2
  rw [((H.w400965 n).1 _ (((H.D1 n Z).1 c hc).2 y hy).1).1] at d
  exact mul_ne_zero (fun z => by simp [z] at d) (h0 _)
theorem w863139 {Ω : Z.M → ℂ} {t : K.S} (w323855 : K.ι t = fun x => Ω x • G.top) : G.rep (K.ι t) c y = w229792 Ω c y • G.top := by
  rw [w323855]
  exact ((H.w033410 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.2 Ω
theorem v010477 {Ω : Z.M → ℂ} {t : K.S} (w323855 : K.ι t = fun x => Ω x • G.top) (h0 : ∀ x, Ω x ≠ 0) (A : V →L[ℂ] V) (s : K.S)
    {u : E n → ℂ} (h : ∀ z ∈ c.target, A (G.rep (K.ι s) c z) = u z • G.rep (K.ι t) c z) : ContDiffAt ℝ ∞ u y := by
  have q : ∀ z ∈ c.target, G.q G.top (G.rep (K.ι t) c z) ≠ 0 := fun z hz => by
    rw [w863139 K H hc hz w323855, map_smul, w243277, smul_eq_mul, mul_one]
    exact w810663 H hc hz h0
  refine ((w861287 (G.q G.top) (w378328 A (w942729 K H hc hy s))).mul
    ((w861287 (G.q G.top) (w942729 K H hc hy t)).inv (q y hy))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  change u z = G.q G.top (A (G.rep (K.ι s) c z)) * (G.q G.top (G.rep (K.ι t) c z))⁻¹
  rw [h z hz, map_smul, smul_eq_mul, mul_inv_cancel_right₀ (q z hz)]
theorem w664428 {t : K.S} (w320200 : K.P.w199037 t = 0) : G.w317159 (G.rep (K.ι t) c) y = 0 := by
  rw [w989935 K H hc hy, w320200, map_zero]
  exact map_zero (G.Γ _)
theorem w618834 {t : K.S} (w320200 : K.P.w199037 t = 0) {W : E n → E n} (hW : ContDiffAt ℝ ∞ W y) :
    G.w317159 (fun z => G.w136914 (W z) (G.rep (K.ι t) c z)) y = G.w076561 (fderiv ℝ W y) (G.rep (K.ι t) c y) := by
  have := ((H.w926895 n V G _ y (w942729 K H hc hy t)).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rwa [w664428 K H hc hy w320200, map_zero, add_zero] at this
theorem w647055 {t : K.S} (w320200 : K.P.w199037 t = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) :
    G.w317159 (fun z => φ z • G.rep (K.ι t) c z) y = ∑ k, v024928 k φ y • G.b k (G.rep (K.ι t) c y) := by
  have := (H.w926895 n V G _ y (w942729 K H hc hy t)).2.2.2.2.2.2.2.2.2.2.1 φ hφ
  rwa [w664428 K H hc hy w320200, smul_zero, zero_add] at this

end w675311.w776185.w045111
