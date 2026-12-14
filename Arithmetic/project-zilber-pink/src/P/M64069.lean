import P.M48058
import P.M86423

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.w674619
open Matrix Set Complex Filter Topology w581521.L w581521.w397618 w581521.w397618.w534253 w581521.w747705
variable {D : w063846} {y y' : w295602 D.n ℝ} {G G' : w427199 D.n ℂ} {u w : w295602 D.n ℂ} {a b : ℂ}

theorem w010626 (h : w654877 y a u) : D.v132842 y *ᵥ u = (-(2⁻¹ * (I * a + a * a))) • u := by
  simp only [w063846.v132842, neg_mulVec, smul_mulVec, add_mulVec, sq, ← mulVec_mulVec, show D.w046811 y *ᵥ u = a • u from h, mulVec_smul]
  module
theorem w234597 (h : w654877 y (-I) u) : D.pm y *ᵥ u = u := by
  simp only [w063846.pm, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, show D.w046811 y *ᵥ u = -I • u from h, mulVec_smul, smul_smul, ← sub_smul]
  rw [show (2 : ℂ)⁻¹ * (I * -I - -I * -I) = 1 by linear_combination -I_mul_I, one_smul]
theorem w429912 (g : L.w954675 D.L G) (e : G *ᵥ v337716 y = v337716 y') : G * D.pm y = D.pm y' * G ∧ G * D.v132842 y = D.v132842 y' * G := by
  have a : G * D.w046811 y = D.w046811 y' * G := by rw [w063846.w046811, g, e, w063846.w046811]
  have b : G * D.w046811 y ^ 2 = D.w046811 y' ^ 2 * G := by rw [sq, sq, ← mul_assoc, a, mul_assoc, a, mul_assoc]
  simp only [w063846.pm, w063846.v132842, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, a, b, and_self]
theorem w900572 (g : L.w954675 D.L G) (i : G * G' = 1) (e₀ : G *ᵥ v337716 D.y₀ = v337716 D.y₀) (e : G *ᵥ v337716 y = v337716 y') :
    D.co D.y₀ y' = G *ᵥ D.co D.y₀ y := by
  have n := isUnit_det_of_right_inverse i
  have a := (w429912 g e).1
  have b := (w429912 g e₀).1
  have c : D.pm y' * D.pm D.y₀ + (1 - D.pm y') * (1 - D.pm D.y₀) = G * (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) * G⁻¹ := by
    rw [← mul_nonsing_inv_cancel_right G (_ + _) n]
    congr 1
    linear_combination (norm := noncomm_ring) a + b - 2 * (a * D.pm D.y₀) - 2 * (D.pm y' * b)
  rw [w063846.co, w063846.co, c, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ n, mulVec_smul, ← congrArg (D.pm y' *ᵥ ·) e₀]
  simp only [mulVec_mulVec, ← a, mul_assoc, nonsing_inv_mul_cancel_left _ _ n]
theorem w778786 (ch : N.w722121) (g : L.w954675 D.L G) (e₀ : G *ᵥ v337716 D.y₀ = v337716 D.y₀) (h : y ∈ D.X) :
    D.w825404 G y = (G * D.v132842 D.y₀ + (1 - D.v132842 D.y₀)).det := by
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have x : w654877 D.y₀ (-I) (D.co D.y₀ y) := (((ch D).1 _ w253539).2 y h).1 ▸ w061928 w253539 _
  rw [w063846.w825404, ← (w429912 g e₀).2, mul_assoc, mul_assoc]
  refine congrArg (fun M => (G * M + (1 - D.v132842 D.y₀)).det) (ext_iff_mulVec.2 fun v => ?_)
  have p := w624273 w253539 v
  simp only [w063846.e2, sq, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, w010626 p, w010626 (x.w059037 p),
    w010626 (x.w059037 (x.w059037 p))]
  simp [← two_mul]
theorem w424341 {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (w295602 D.n ℂ)) {d : ι → ℂ} (h : ∀ i, G *ᵥ e i = d i • e i) :
    G.det = ∏ i, d i := by
  classical
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix e, ← det_diagonal]
  exact congrArg det (Matrix.ext fun i j => by
    by_cases q : i = j <;> simp [LinearMap.toMatrix_apply, h, q])
theorem w996258 {𝔱} (ρ : w816339 D 𝔱) (g : L.w954675 D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) (σ) :
    l (σ, 2) * l (σ, 0) = 1 := by_contra fun z => by
  have k : ∀ j, ρ.e j ⬝ᵥ w825663 D.L ℂ *ᵥ ρ.e (σ, 0) = 0 := fun j => by_contra fun d => by
    have t := w519622 (L := D.L) (ρ.e (σ, 1)) (ρ.e j) (ρ.e (σ, 0))
    rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul, smul_eq_mul, smul_eq_mul, mul_left_inj' d] at t
    obtain ⟨τ, c⟩ := j
    obtain rfl : σ = τ := by_contra fun q => by simp [q] at t
    obtain rfl : c = 2 := Fin.ext (Nat.cast_injective (R := ℂ) (by simp at t ⊢; linear_combination -t))
    have := congrArg (fun M => ρ.e (σ, 2) ⬝ᵥ M *ᵥ ρ.e (σ, 0)) (g.w825663 i)
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec _ Gᵀ, vecMul_transpose, h, h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    exact z this
  refine ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (w084195 (R := ℂ) D.mem) (dotProduct_eq_zero_iff.1 fun v => ?_))
  rw [dotProduct_comm, ← ρ.e.sum_repr v]
  simp only [sum_dotProduct, smul_dotProduct, k, smul_zero, Finset.sum_const_zero]
theorem w689615 {𝔱} (ρ : w816339 D 𝔱) (i) : w654877 D.y₀ (-I * ∑ j, w509195.wt (ρ.J j) i) (ρ.e i) := by
  have := congrArg (fun x => -I • w747705.w447472 D.L ℂ x *ᵥ ρ.e i) ρ.w088828
  simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
  refine this.trans ?_
  rw [mul_smul, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => ρ.wt _ _)
theorem w497303 {𝔱} (ρ : w816339 D 𝔱) (j c) : ∑ k, w509195.wt (ρ.J k) (ρ.J j, c) = 1 - (c.1 : ℂ) := by simp [w509195.wt]
theorem w434881 {𝔱} (ρ : w816339 D 𝔱) (g : L.w954675 D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) :
    (G * D.v132842 D.y₀ + (1 - D.v132842 D.y₀)).det * ∏ j, l (ρ.J j, 0) = 1 := by
  have a := w424341 (G := G * D.v132842 D.y₀ + (1 - D.v132842 D.y₀)) ρ.e (d := fun k => 1 + (l k - 1) * (2⁻¹ * ((∑ j, w509195.wt (ρ.J j) k) *
    ((∑ j, w509195.wt (ρ.J j) k) - 1)))) fun k => by
      rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, w010626 (w689615 ρ k), mulVec_smul, h, one_mulVec]
      generalize ∑ j, w509195.wt (ρ.J j) k = c
      rw [show I * (-I * c) + -I * c * (-I * c) = -(c * (c - 1)) by linear_combination (c * c - c) * I_mul_I]
      module
  rw [a, ← Fintype.prod_of_injective (fun j => (ρ.J j, (2 : Fin 3))) (fun i j q => ρ.J.injective (congrArg Prod.fst q))
    (fun j => l (ρ.J j, 2)) _ ?_ fun j => ?_, ← Finset.prod_mul_distrib]
  · simp only [w996258 ρ g i h, Finset.prod_const_one]
  · rintro ⟨σ, c⟩ q
    by_cases z : σ ∈ range ρ.J
    · obtain ⟨j, rfl⟩ := z
      rw [w497303]
      fin_cases c
      · simp
      · simp
      · exact (q ⟨j, rfl⟩).elim
    · rw [Finset.sum_eq_zero fun j _ => w509195.w842738 fun r => z ⟨j, r⟩]; simp
  · rw [w497303, show (((2 : Fin 3).1 : ℕ) : ℂ) = 2 by simp]
    ring

section
variable {ψ : w295602 D.n ℂ → w295602 D.n ℝ} {O : Set (w295602 D.n ℂ)} (w802905 : IsOpen O)
  (w538570 : D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) (p : ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y)
theorem w598952 : D.co D.y₀ D.y₀ = 0 := by rw [w063846.co, (w823051 D.y₀).pm (by simp), mulVec_zero, smul_zero]
include w802905 w538570 p
theorem w305471 (h : D.pm D.y₀ *ᵥ u = u) : ∀ᶠ s : ℂ in 𝓝 0, ψ (s • u) ∈ D.X ∧ D.co D.y₀ (ψ (s • u)) = s • u := by
  refine ((continuous_id.smul (continuous_const (y := u))).continuousAt.eventually_mem (s := O) (w802905.mem_nhds ?_)).mono fun s m => ?_
  · exact (w538570.le ⟨_, mem_connectedComponentIn D.mem, w598952.trans (zero_smul ℂ u).symm⟩).1
  · obtain ⟨y, w223984, y2 : _ = s • u⟩ := w538570.ge ⟨m, s • u, (mulVec_smul _ _ _).trans (congrArg _ h)⟩
    rw [← y2, p y w223984]
    exact ⟨w223984, rfl⟩
theorem w269440 (ho : v568754.w444342) {F} (f : D.w750543 F) : ∃ Λ : w295602 D.n ℂ →L[ℂ] ℂ, ∀ u, D.pm D.y₀ *ᵥ u = u →
    HasDerivAt (fun s : ℂ => F (ψ (s • u))) (Λ u) 0 := by
  obtain ⟨φ, a, b⟩ := ((ho D).2.1 F f).2.1
  refine ⟨fderiv ℂ φ 0, fun u h => HasDerivAt.congr_of_eventuallyEq ?_ ((w305471 w802905 w538570 p h).mono fun s m => (b _ m.1).trans
    (congrArg φ m.2))⟩
  simpa only [Function.comp_def, one_smul, id] using (a 0 ⟨_, mem_connectedComponentIn D.mem, w598952⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℂ)).smul_const u) (zero_smul ℂ u).symm
theorem w164523 {M : ℕ} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base M θ 𝒯) (h : D.pm D.y₀ *ᵥ u = u)
    (d : ∀ (ε : ℂ) i, HasDerivAt (fun s : ℂ => θ (ψ (s • ε • u)) i) (ε * a * θ D.y₀ i) 0) : u = 0 := by_contra fun z => by
  obtain ⟨ε, e0, e⟩ := Metric.eventually_nhds_iff_ball.1 (w305471 w802905 w538570 p h)
  have z' := smul_ne_zero (ofReal_ne_zero.2 e0.ne') z
  replace e : ∀ t ∈ Metric.ball (0 : ℂ) 1, ψ (t • (ε : ℂ) • u) ∈ D.X ∧ D.co D.y₀ (ψ (t • (ε : ℂ) • u)) = t • (ε : ℂ) • u := fun t m => by
    rw [smul_smul]
    refine e _ ?_
    rw [mem_ball_zero_iff] at m ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg e0.le]
    exact mul_lt_of_lt_one_left e0 m
  replace d := d ε
  generalize (ε : ℂ) • u = u at e d z'
  have w277002 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have w583709 : (2 : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]; norm_num
  refine z' (funext fun i => Eq.trans ?_ (B.w729444 (fun t => ψ (t • u)) ⟨fun i => (differentiableOn_id.mul_const (u i)).congr fun t m =>
    congrFun (e t m).2 i, fun t m => (e t m).1, _, w583709, fun q => z' ?_⟩ (ε * a) (fun i => ?_) i))
  · exact ((hasDerivAt_mul_const (u i)).congr_of_eventuallyEq (mem_of_superset (Metric.isOpen_ball.mem_nhds w277002) fun t m =>
      congrFun (e t m).2 i)).deriv.symm
  · simpa using (e _ w583709).2.symm.trans ((congrArg (D.co D.y₀) q).trans (e _ w277002).2)
  · rw [(d i).deriv, zero_smul, ← w598952, p _ (mem_connectedComponentIn D.mem)]
end
theorem w499379 {T : w534253} (o : w057085 T D) (t : ℂˣ) (f : T.R) : D.w750543 fun y => T.ev (t • o.sec y) f := by
  obtain ⟨N, g, a, rfl⟩ := T.w779923 f
  choose φ b c using fun j => w810144 o (a j)
  exact ⟨fun v => ∑ j ∈ Finset.range N, t.1 ^ j * φ j v, DifferentiableOn.fun_sum fun j _ => (b j).const_mul _, fun y m =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => (a j t _).trans (congrArg _ (c j y m)))⟩
theorem tor {T : w534253} (o : w057085 T D) {𝔱} (ρ : w816339 D 𝔱) {δ} (h : ∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) : L.w954675 D.L (w933418.v083616 (o.mat δ)) ∧
    w933418.v083616 (o.mat δ) *ᵥ v337716 D.y₀ = v337716 D.y₀ ∧ ∃ l : _ → ℂ, ∀ i, w933418.v083616 (o.mat δ) *ᵥ ρ.e i = l i • ρ.e i := by
  have g : L.w954675 D.L (w933418.v083616 (o.mat δ)) := Top.U.w949582.v508012 ℂ ((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.1
  have f : ∀ σ, w933418.v083616 (o.mat δ) *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1) := fun σ => Submodule.span_le
    (p := LinearMap.eqLocus (w933418.v083616 (o.mat δ)).mulVecLin .id).2 (image_subset_iff.2 fun a m =>
      (Top.U.w172034 (R := ℂ) _ a).trans (congrArg _ (h a m))) (ρ.tor σ)
  refine ⟨g, smul_right_injective _ I_ne_zero ?_, Classical.skolem.1 (w509195.w257273 ρ.wt g f)⟩
  simp only [← mulVec_smul, ρ.w088828, mulVec_sum, f]

theorem w368298 (ch : N.w722121) (w130284 : v568754.w832119) (ho : v568754.w444342) : w719686 := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 w654583 is x w322294 => by
  obtain ⟨-, -, -, ⟨O, w802905, w538570⟩, ψ, -, p⟩ := w130284 D
  have w253539 := b.1.1
  have B := (C.base M M0 w654583).1
  obtain ⟨t, rfl⟩ : ∃ t : ℂˣ, x = t • o.sec D.y₀ := w322294 ▸ w200352 o x
  choose Λ hΛ using fun f => w269440 w802905 w538570 p ho (w499379 o t f)
  have w155750 : ∀ u : w295602 D.n ℂ, ψ ((0 : ℂ) • u) = D.y₀ := fun u => by rw [zero_smul, ← w598952, p _ w253539]
  have w855738 : ∀ j, D.pm D.y₀ *ᵥ ρ.e (ρ.J j, 0) = ρ.e (ρ.J j, 0) := fun j => w234597 (by simpa [w497303] using w689615 ρ (ρ.J j, 0))
  refine ⟨fun i => ⟨⟨fun f => Λ f (ρ.e (ρ.J (i.cast o.can.2), 0)), fun f f' => (hΛ _ _ (w855738 _)).unique (by
    simpa only [map_add] using (hΛ f _ (w855738 _)).fun_add (hΛ f' _ (w855738 _)))⟩, fun c f => (hΛ _ _ (w855738 _)).unique (by
      simp only [map_smul]; exact (hΛ f _ (w855738 _)).const_mul c.1)⟩, ⟨fun i f f' => (hΛ _ _ (w855738 _)).unique ?_, fun c₀ c h => ?_⟩,
    fun δ h => ?_⟩
  · have := (hΛ f' _ (w855738 (i.cast o.can.2))).fun_mul (hΛ f _ (w855738 (i.cast o.can.2)))
    simp only [w155750, ← map_mul, mul_comm f', mul_comm (Λ f' _)] at this
    exact this
  · refine funext (Fintype.linearIndependent_iff.1 (ρ.e.linearIndependent.comp (fun i => (ρ.J (Fin.cast o.can.2 i), 0))
      fun i j q => Fin.cast_injective _ (ρ.J.injective (congrArg Prod.fst q))) c ?_)
    simp only [Function.comp_apply]
    have pu : D.pm D.y₀ *ᵥ ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) = ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) := by
      simp only [mulVec_sum, mulVec_smul, w855738]
    replace h : ∀ j, Λ (m.z j) (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) = -(c₀ * T.ev (t • o.sec D.y₀) (m.z j)) := fun j => by
      simp only [map_sum, map_smul, smul_eq_mul]; exact eq_neg_of_add_eq_zero_right (h j)
    obtain ⟨a, e, v, -⟩ := is.w644741
    obtain ⟨k, w450000 : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 (B.model.ne _ w253539)
    choose Θ hΘ using fun i => w269440 w802905 w538570 p ho (B.w499379 i).1
    have r : ∀ y ∈ D.X, ∃ s, s ≠ 0 ∧ ∀ i, T.ev (t • o.sec y) (m.z (e.symm (Fin.cons i fun _ => k))) = s * (C.θ M y i * C.θ M y k ^ a) :=
      fun y q => (v (t • o.sec y)).imp fun s w => ⟨w246104 m w, fun i => by
        rw [w, w221738, w339465, (o.sc y q).1, e.apply_symm_apply, Fin.prod_univ_succ]; simp⟩
    refine w164523 w802905 w538570 p B pu (a := Θ k (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) / C.θ M D.y₀ k) fun ε i =>
      (hΘ i _ (by rw [mulVec_smul, pu])).congr_deriv ?_
    have := (((hΛ (m.z (e.symm (Fin.cons i fun _ => k))) _ pu).fun_mul (hΘ k _ pu)).congr_of_eventuallyEq
      ((w305471 w802905 w538570 p pu).mono fun s q => by obtain ⟨_, -, w⟩ := r _ q.1; simp only [w]; ring)).unique
      ((hΛ (m.z (e.symm (Fin.cons k fun _ => k))) _ pu).fun_mul (hΘ i _ pu))
    obtain ⟨s, s0, w⟩ := r _ w253539
    simp only [w155750, h, w] at this
    rw [map_smul, smul_eq_mul, mul_assoc, div_mul_eq_mul_div]
    exact congrArg _ (eq_div_of_mul_eq w450000 (mul_left_cancel₀ (mul_ne_zero s0 (pow_ne_zero a w450000)) (by linear_combination -this)))
  obtain ⟨g, e₀, l, hl⟩ := tor o ρ h
  have i : w933418.v083616 (o.mat δ) * w933418.v083616 (o.mat δ⁻¹) = 1 := (Top.U.w675402 _ _).symm.trans (by
    rw [← map_mul, mul_inv_cancel, map_one]; exact Top.U.w568596)
  have cg : ∀ y, w933418.v083616 (o.mat δ) *ᵥ v337716 y = v337716 (w933418.v159054 (o.mat δ) y) := fun y => ((w801708 _ y).trans (congrArg (· *ᵥ v337716 y)
    (Matrix.ext fun i j => ofReal_ratCast _))).symm
  obtain ⟨s, -, s2⟩ := (o.sc _ w253539).2 δ
  have s1 : ∀ y ∈ D.X, s • δ • t • o.sec y = t • o.sec (w933418.v159054 (o.mat δ) y) := fun y q => by
    obtain ⟨s', w087246, w105579⟩ := (o.sc y q).2 δ
    rw [w087246, T.w067924, smul_comm, Units.ext (w105579.trans (by rw [s2, w778786 ch g e₀ q, w778786 ch g e₀ w253539]))]
  refine ⟨s, fun σ => l (σ, 0), fun σ => hl _, ?_, ?_, fun Φ P i f => (hΛ _ _ (w855738 _)).unique ?_, fun δ' h' => ?_⟩
  · rw [s2, w778786 ch g e₀ w253539, ← mul_pow, w434881 ρ g i hl, one_pow]
  · rw [s1 _ w253539, show w933418.v159054 (o.mat δ) D.y₀ = D.y₀ from funext fun k => ofReal_injective (congrFun ((cg _).symm.trans e₀) k)]
  · refine ((hΛ f (l (ρ.J (i.cast o.can.2), 0) • ρ.e _) (by rw [mulVec_smul, w855738])).congr_deriv (map_smul _ _ _)).congr_of_eventuallyEq
      ((w305471 w802905 w538570 p (w855738 (i.cast o.can.2))).mono fun r q => ?_)
    have := p (w933418.v159054 (o.mat δ) _) (((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.2 _ q.1)
    rw [w900572 g ‹_› e₀ (cg _), q.2, mulVec_smul, hl] at this
    simp only [P _ f, s1 _ q.1, this]
  · obtain ⟨-, -, l', hl'⟩ := tor o ρ h'
    refine o.inj.1 (map_injective (Rat.cast_injective (α := ℂ)) ?_)
    simp only [map_mul]
    exact (Top.U.w675402 _ _).trans ((w509195.w231635 ρ.e fun k => show (w933418.v083616 _ * w933418.v083616 _) *ᵥ _ = (w933418.v083616 _ * w933418.v083616 _) *ᵥ _ by
      simp only [← mulVec_mulVec, hl, hl', mulVec_smul, smul_smul, mul_comm]).trans (Top.U.w675402 _ _).symm)
end w581521.v169275.w674619
