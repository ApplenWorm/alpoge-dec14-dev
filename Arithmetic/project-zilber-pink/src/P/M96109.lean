import P.M65533
import P.M20186
import P.M96892
import P.M83225
import P.M62028

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w298079
open Matrix Complex Filter Topology NormedSpace
open w581521.N (v298013 w165337 w781405 w722121)
open w581521.N.w019269 (w508730 w863079 w356276 w402188 w165106 v449048)
open w581521.w964983.P (w350410 w667821 E w984706)
open w581521.v783488.w690583 (w841018)
variable {D : w063846} {x y : w295602 D.n ℝ} {ξ η Z Z' : w295602 D.n ℂ} {f f' g : w585939 D} {φ ψ : w295602 D.n ℂ → ℂ} {k l : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S)
theorem v072991 (v : w295602 D.n R) : v = ∑ i, v i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
theorem w600122 (v : w295602 D.n R) : ad D.L S (τ ∘ v) = (ad D.L R v).map τ := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem w045393 (G : w427199 D.n R) (v : w295602 D.n R) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem w468587 {G : w427199 D.n R} (h : v298013 D G) : v298013 D (G.map τ) := ⟨by
    have := h.1.map τ
    rwa [RingHom.map_det] at this, fun v => by
  have k : ∀ i, G.map τ * ad D.L S (Pi.single i 1) = ad D.L S (G.map τ *ᵥ Pi.single i 1) * G.map τ := fun i => by
    rw [show (Pi.single i 1 : w295602 D.n S) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      w045393, w600122, w600122, ← Matrix.map_mul, ← Matrix.map_mul, h.2]
  rw [v072991 v]
  simp only [mulVec_sum, mulVec_smul, L.w963047, L.w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, k]⟩
end
theorem w864430 {G : w427199 D.n ℝ} (h : v298013 D G) : v298013 D (G.map ofReal) := w468587 ofRealHom h
theorem w047997 {G : w427199 D.n ℝ} (h : G *ᵥ x ∈ D.X) : w165337 D (G.map ofReal) x (G *ᵥ x) :=
  ⟨h, by rw [← L.w801708, sub_self, mulVec_zero]⟩

theorem w000978 (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : D.e2 ξ *ᵥ η = η := by
  have : ad D.L ℂ ξ *ᵥ η = 0 := by
    rw [← k, mulVec_mulVec]
    exact (congrArg (· *ᵥ η) (N.w019269.w626825 (N.w019269.w778835 w350410) h)).trans (zero_mulVec _)
  simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]
theorem w874921 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.e2 ξ *ᵥ v337716 D.y₀ = v337716 D.y₀ + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ v337716 D.y₀ = I • ξ := by rw [L.w605519, N.w019269.w466634 (N.w019269.w778835 w350410) h, neg_smul, neg_neg]
  simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_smul, N.w019269.w567354,
    smul_zero, add_zero]
theorem w094153 (k : D.pm D.y₀ *ᵥ η = η) : D.v132842 D.y₀ * ad D.L ℂ η = 0 := by
  have a := w964983.P.w925231 w350410 k
  have b := w964983.P.w925231 w350410 (w := -η) (by rw [mulVec_neg, k])
  rw [w063846.e2, L.w846479, neg_sq, mul_add, mul_add, mul_neg] at b
  rw [w063846.e2, mul_add, mul_add] at a
  linear_combination (norm := module) (2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • b
theorem w683508 (A B : w427199 D.n ℂ) {G : ℝ → w427199 D.n ℂ} {G' : w427199 D.n ℂ} (h : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0)
    (C : w427199 D.n ℂ) : HasDerivAt (F := N.w523590 D.n) (fun t => (A * G t * B + C : w427199 D.n ℂ)) (A * G' * B : w427199 D.n ℂ) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun p _ => (HasDerivAt.fun_sum fun q _ => (h q p).const_mul _).mul_const _).add_const _
section
open scoped Matrix.Norms.Operator
theorem w212189 {n : ℕ} (A : w427199 n ℝ) (i j : Fin n) : HasDerivAt (fun t : ℝ => exp (t • A) i j) (A i j) 0 := by
  have := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const A (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this
end
variable (D) in
abbrev v687841 (v : w295602 D.n ℝ) (t : ℝ) : w427199 D.n ℝ := exp (ad D.L ℝ (t • v))
theorem w838094 (v : w295602 D.n ℝ) : v687841 D v 0 = 1 := by rw [v687841, zero_smul, L.w611040, NormedSpace.exp_zero]
theorem w489417 (v : w295602 D.n ℝ) (i j) : HasDerivAt (fun t => (v687841 D v t).map ofReal i j) (ad D.L ℂ (v337716 v) i j) 0 := by
  simp only [v687841, L.w758509, L.w108612]
  exact (w212189 _ i j).ofReal_comp
theorem w763106 (v : w295602 D.n ℝ) (t : ℝ) : w964983.w379299 D (v687841 D v t) := L.w445618 D _
theorem w551184 (v : w295602 D.n ℝ) (hx : x ∈ D.X) : Tendsto (fun t => v687841 D v t *ᵥ x) (𝓝 0) (𝓝[D.X] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (w763106 v t).2 x hx⟩
  refine Continuous.tendsto' ?_ _ _ (by rw [w838094, one_mulVec])
  simp only [v687841, L.w758509]
  exact (L.w986255 _).matrix_mulVec continuous_const
theorem w384966 {n : ℕ} : ∃ T : (Fin n → Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun M : Fin n → Fin n → ℂ => det M) T (1 : w427199 n ℂ) ∧
    ∀ V : w427199 n ℂ, T V = V.trace := by
  have a : DifferentiableAt ℂ (fun M : Fin n → Fin n → ℂ => det M) (1 : w427199 n ℂ) :=
    (w841018.det (𝕜 := ℂ) (F := fun M : Fin n → Fin n → ℂ => M) fun i j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt _).differentiableAt
  refine ⟨_, a.hasFDerivAt, fun V => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ t : ℂ, det (1 + t • V) = 1 + trace V * t + p.eval t * t ^ 2 :=
    ⟨_, fun t => det_one_add_smul t V⟩
  refine (N.w019269.v460242 (ψ := fun t => trace V + p.eval t * t) (c := 1) a
    ((p.differentiableAt.mul differentiableAt_id).const_add _) fun t => (hp t).trans ?_).trans (by simp)
  rw [smul_eq_mul]
  ring

variable (D) in
def V (Z ξ : w295602 D.n ℂ) : w295602 D.n ℂ := D.pm D.y₀ *ᵥ D.e2 (-ξ) *ᵥ Z
variable (D) in
def la (Z ξ : w295602 D.n ℂ) : ℂ := (D.v132842 D.y₀ * ad D.L ℂ Z * (D.e2 ξ * D.v132842 D.y₀)).trace
variable (D) in
def T (k : ℕ) (Z : w295602 D.n ℂ) (φ : w295602 D.n ℂ → ℂ) (ξ : w295602 D.n ℂ) : ℂ := fderiv ℂ φ ξ (V D Z ξ) - k * la D Z ξ * φ ξ
variable (D) in
def w026565 (k : ℕ) (Z : w295602 D.n ℂ) (f : w585939 D) : w585939 D := fun y => w214359 D k (re ∘ Z) f y + I * w214359 D k (im ∘ Z) f y
def v208099 (φ : w295602 D.n ℂ → ℂ) (f : w585939 D) (y : w295602 D.n ℝ) : Prop :=
  AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
theorem w831511 (w : List (w295602 D.n ℂ)) : w324956 D k (Z :: w) f = w026565 D k Z (w324956 D k w f) := rfl
theorem w038983 (w : List (w295602 D.n ℂ)) : w324956 D k (w ++ [Z]) f = w324956 D k w (w026565 D k Z f) := List.foldr_append
theorem w668024 (a : ℂ) : T D k (a • Z + Z') φ ξ = a * T D k Z φ ξ + T D k Z' φ ξ := by
  simp only [T, V, la, mulVec_add, mulVec_smul, L.w512220, L.w758509, mul_add, add_mul, map_add, map_smul, trace_add,
    mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring
theorem w067063 (h : D.pm D.y₀ *ᵥ ξ = ξ) (e : D.pm D.y₀ *ᵥ η = η) : T D k η φ ξ = fderiv ℂ φ ξ η := by
  rw [T, V, la, w094153 e, w000978 (by rw [mulVec_neg, h]) e, e, zero_mul, trace_zero, mul_zero, zero_mul, sub_zero]
theorem w798277 {v : w295602 D.n ℂ → w295602 D.n ℂ} (h : AnalyticAt ℂ φ ξ) (a : AnalyticAt ℂ v ξ) :
    AnalyticAt ℂ (fun ξ => fderiv ℂ φ ξ (v ξ)) ξ :=
  ((ContinuousLinearMap.id ℂ (w295602 D.n ℂ →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv a
theorem w672360 (h : AnalyticAt ℂ φ ξ) : AnalyticAt ℂ (T D k Z φ) ξ :=
  have i : w863079 (w356276 ξ) fun v : w295602 D.n ℂ => v := w402188.2 analyticAt_id
  (w798277 h (w402188.1 ((w508730.const _).v481252 ((w863079.e2 i.v480196).v481252 (w863079.const Z))))).sub ((analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ => ((w508730.const _).mul ((w863079.e2 i).mul (w508730.const _))) j j)).mul h)
theorem v208099.self (h : v208099 φ f y) (hy : y ∈ D.X) : f y = φ (D.co D.y₀ y) := h.2.self_of_nhdsWithin hy
theorem v208099.congr (h : v208099 φ f y) (e : f =ᶠ[𝓝[D.X] y] g) : v208099 φ g y :=
  ⟨h.1, (h.2.and e).mono fun _ a => a.2.symm.trans a.1⟩

variable (ch : w722121)
include ch
theorem w073250 (hx : x ∈ D.X) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := (((ch D).1 _ w350410).2 x hx).1
theorem w098012 {G : w427199 D.n ℂ} (t : w165337 D G D.y₀ y) (e : G *ᵥ v337716 D.y₀ = v337716 D.y₀ + I • η) (k : D.pm D.y₀ *ᵥ η = η) :
    D.co D.y₀ y = η := by
  have d := (((ch D).1 _ w350410).2 y t.1).2.2.1
  have z : D.pm y * D.v132842 y = 0 := (N.w019269.w200230 (N.w019269.w700150 (N.w019269.w778835 t.1))).2
  have h : D.pm y *ᵥ D.v132842 y *ᵥ _ = D.pm y *ᵥ _ := congrArg (D.pm y *ᵥ ·) t.2
  rw [mulVec_mulVec, z, zero_mulVec, e, mulVec_sub, show D.pm y *ᵥ v337716 y = 0 from N.w019269.w122675 (N.w019269.w567354 _),
    mulVec_add, mulVec_smul, zero_sub] at h
  have a : (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) *ᵥ η = I • D.pm y *ᵥ v337716 D.y₀ := by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, k, sub_mulVec 1 (D.pm D.y₀), one_mulVec, k, sub_self, mulVec_zero,
      add_zero, eq_neg_of_add_eq_zero_left (neg_eq_zero.1 h.symm), smul_neg, smul_smul, I_mul_I, neg_smul, neg_neg, one_smul]
  rw [w063846.co, ← mulVec_smul, ← a, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
theorem w816566 (hy : y ∈ D.X) : Tendsto (D.co D.y₀) (𝓝[D.X] y) (𝓝 (D.co D.y₀ y)) := ((ch D).1 _ w350410).1 y hy
theorem v208099.w305471 (h : v208099 φ f y) (hy : y ∈ D.X) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ v208099 φ f x :=
  (eventually_mem_nhdsWithin).and
    (((w816566 ch hy).eventually h.1.eventually_analyticAt).and (eventually_eventually_nhdsWithin.2 h.2))
theorem w535235 (hx : x ∈ D.X) : D.e2 (-D.co D.y₀ x) * E D x = 1 :=
  v783488.w851393.w116488 D.mem (N.w019269.w466634 (N.w019269.w778835 w350410) (w073250 ch hx))

variable (w109143 : w781405)
include w109143
theorem w827375 (hx : x ∈ D.X) : D.w825404 1 x = 1 := by
  rw [w964983.P.w917342, w964983.P.w961827 (by rw [one_mul, (w667821 ch w109143 hx).2.2, w964983.P.w529629 w350410]), det_one]
theorem w399002 {G : w427199 D.n ℂ} (hx : x ∈ D.X) (a : v298013 D G) (t : w165337 D G x y) : D.w825404 G x ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((w984706 ch w109143 hx a t G⁻¹).symm.trans (by rw [nonsing_inv_mul _ a.1, w827375 ch w109143 hx]))
theorem w595525 (v : w295602 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.w825404 ((v687841 D v t).map ofReal) x) (la D (v337716 v) (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := w384966 (n := D.n)
  have := (a.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (w683508 (D.v132842 D.y₀) (E D x * D.v132842 D.y₀) (w489417 v) (1 - D.v132842 D.y₀)) (by
    rw [w838094, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, ← mul_assoc, (w667821 ch w109143 hx).2.2, w964983.P.w529629 w350410,
      add_sub_cancel])
  simp only [w063846.w825404, mul_assoc _ (D.e2 _)]
  exact this.congr_deriv (b _)

variable (w557745 : N.w943397)
include w557745
theorem w929782 (v : w295602 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.co D.y₀ (v687841 D v t *ᵥ x)) (V D (v337716 v) (D.co D.y₀ x)) 0 := by
  obtain ⟨Φ, a, b, h⟩ := w557745 D _ w350410 _ w350410
  have i := w535235 ch hx
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := w667821 ch w109143 hx
  have w915672 := v449048 c1 i'
  have d := w683508 (D.e2 (-D.co D.y₀ x)) (E D x) (w489417 v) 0
  have e : (1 : w427199 D.n ℂ) = D.e2 (-D.co D.y₀ x) * (v687841 D v 0).map ofReal * E D x + 0 := by
    rw [w838094, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, i, add_zero]
  have t : Tendsto (fun t => D.e2 (-D.co D.y₀ x) * (v687841 D v t).map ofReal * E D x + 0) (𝓝 0) (𝓝 (1 : w427199 D.n ℂ)) :=
    e ▸ d.continuousAt.tendsto
  have m := fun x hx G y a t => (((w109143 D).2.2 x hx).2.2.2 G y a t).2.1
  refine ((((a.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 d e).const_add
    (D.co D.y₀ x)).congr_deriv ?_).congr_of_eventuallyEq ((t.eventually (h _ univ_mem)).mono fun s hs => ?_)
  · rw [w915672.2, mul_assoc, i, mul_one]
    exact b _ rfl
  · have r := w763106 v s
    have a1 : v298013 D (D.e2 (-D.co D.y₀ x) * (v687841 D v s).map ofReal * E D x + 0) := by
      rw [add_zero]; exact w165106 (w165106 w915672 (w864430 r.1)) c1
    obtain ⟨y, -, w223984, y2⟩ := hs a1
    obtain ⟨w747348, w583709, -⟩ := w667821 ch w109143 w223984.1
    refine (w098012 ch ((m _ w350410 _ _ w747348 w583709 _ _ c1).1 ((m _ w350410 _ _ a1 w223984 _ _ c1).2 ?_)) ?_ ?_).trans (congrArg (_ + ·) y2)
    · rw [add_zero, ← mul_assoc, ← mul_assoc, i', one_mul]
      exact (m _ w350410 _ _ c1 c2 _ _ (w864430 r.1)).1 (w047997 (r.2 x hx))
    · rw [← mulVec_mulVec, w874921 (w073250 ch w223984.1), mulVec_add, mulVec_smul, w874921 (w073250 ch hx), w000978 (w073250 ch hx) (w073250 ch w223984.1),
        smul_add, add_assoc]
    · rw [mulVec_add, w073250 ch hx, w073250 ch w223984.1]
theorem w121491 (v : w295602 D.n ℝ) (hx : x ∈ D.X) (h : v208099 φ f x) : w214359 D k v f x = T D k (v337716 v) φ (D.co D.y₀ x) := by
  have e : D.co D.y₀ x = D.co D.y₀ (v687841 D v 0 *ᵥ x) := by rw [w838094, one_mulVec]
  have j : D.w825404 ((v687841 D v 0).map ofReal) x = 1 := by rw [w838094, Matrix.map_one _ ofReal_zero ofReal_one, w827375 ch w109143 hx]
  refine (((((h.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (w929782 ch w109143 w557745 v hx) e).fun_div
    ((w595525 ch w109143 v hx).fun_pow k) (by rw [j, one_pow]; exact one_ne_zero)).congr_deriv ?_).congr_of_eventuallyEq
      (((w551184 v hx).eventually h.2).mono fun t ht => congrArg (· / _) ht)).deriv
  simp only [j, one_pow, Function.comp, ← e, T, div_one, mul_one, ContinuousLinearMap.coe_restrictScalars']
  ring
theorem w262845 (hx : x ∈ D.X) (h : v208099 φ f x) : w026565 D k Z f x = T D k Z φ (D.co D.y₀ x) := by
  rw [w026565, w121491 ch w109143 w557745 _ hx h, w121491 ch w109143 w557745 _ hx h, add_comm, ← w668024]
  exact congrArg (T D k · φ _) ((add_comm _ _).trans (v783488.w851393.w995578 Z).symm)
theorem v208099.w396367 (h : v208099 φ f y) (hy : y ∈ D.X) : v208099 (T D k Z φ) (w026565 D k Z f) y :=
  ⟨w672360 h.1, (h.w305471 ch hy).mono fun _ a => w262845 ch w109143 w557745 a.1 a.2⟩
theorem w795698 {G : w427199 D.n ℝ} (r : w964983.w379299 D G) (hy : y ∈ D.X) : ∃ Ψ : w295602 D.n ℂ → w295602 D.n ℂ, AnalyticAt ℂ Ψ (D.co D.y₀ y) ∧
    ∀ᶠ x in 𝓝[D.X] y, D.co D.y₀ (G *ᵥ x) = Ψ (D.co D.y₀ x) := by
  obtain ⟨Φ, a, -, h⟩ := w557745 D _ w350410 _ (r.2 y hy)
  have m := fun G y a t => ((w109143 D).2.2 _ w350410).2.2.2 G y a t
  have c := fun x (hx : x ∈ D.X) => w165106 (w864430 r.1) (w667821 ch w109143 hx).1
  have t := fun x (hx : x ∈ D.X) =>
    ((m _ _ (w667821 ch w109143 hx).1 (w667821 ch w109143 hx).2.1).2.1 _ _ (w864430 r.1)).1 (w047997 (r.2 x hx))
  have u := mul_nonsing_inv _ (c y hy).1
  have a1 : AnalyticAt ℂ (F := N.w523590 D.n) (fun q => (G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹ : w427199 D.n ℂ))
    (D.co D.y₀ y) := (((w508730.const _).mul (w863079.e2 (w402188.2 analyticAt_id))).mul (w508730.const _)).w464246
  have t1 : Tendsto (fun q => G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹) (𝓝 (D.co D.y₀ y)) (𝓝 1) :=
    u ▸ a1.continuousAt.tendsto
  refine ⟨_, a.comp_of_eq a1 u, ?_⟩
  filter_upwards [(t1.comp (w816566 ch hy)).eventually (h _ univ_mem), self_mem_nhdsWithin] with x q hx
  have a2 := w165106 (c x hx) (v449048 (c y hy) u)
  obtain ⟨y', -, w583709, w462446⟩ := q a2
  have w810668 := ((m _ _ (c y hy) (t y hy)).2.1 _ _ a2).1 w583709
  rw [nonsing_inv_mul_cancel_right _ _ (c y hy).1] at w810668
  exact (m _ _ (c x hx) (t x hx)).1 _ w810668 ▸ w462446

end w581521.w240050.w298079
