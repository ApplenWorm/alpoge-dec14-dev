import P.M13989
import P.M44064
import P.M62028
import P.M67993

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial w581521.L
open Lie (w059037 v298013)
open NormedSpace (exp)
variable {D : w063846} {x x' y h Z : w295602 D.n ℂ} {g g' P P' : w427199 D.n ℂ}

theorem w320133 {c : ℂ} (e : ad D.L ℂ x *ᵥ Z = c • Z) : ad D.L ℂ x * ad D.L ℂ Z = ad D.L ℂ Z * (ad D.L ℂ x + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← w758509, ← e, w343292, add_sub_cancel]
theorem w764202 (a : w792351 D.L x) (e : ad D.L ℂ x *ᵥ Z = Z) :
    ad D.L ℂ Z ^ 3 = 0 ∧ ad D.L ℂ Z * v132842 (ad D.L ℂ x) = 0 ∧ v132842 (-ad D.L ℂ x) * ad D.L ℂ Z = 0 :=
  w778835 a (by simpa using w320133 (c := 1) (e.trans (one_smul _ _).symm))
theorem w834115 (a : w792351 D.L x) : w792351 D.L (-x) := by rw [w792351, w846479]; exact w571971 a
theorem w358394 (a : w954675 D.L g) (e : g * g' = 1) (j : ℕ) : ad D.L ℂ (g *ᵥ x) ^ j = g * ad D.L ℂ x ^ j * g' :=
  (congrArg (· ^ j) (a.w819044 e x)).trans (Units.conj_pow ⟨g, g', e, mul_eq_one_comm.1 e⟩ _ j)
theorem w572751 (a : w954675 D.L g) (e : g * g' = 1) :
    (w792351 D.L x → w792351 D.L (g *ᵥ x)) ∧ (ad D.L ℂ (g *ᵥ x) ^ 2).trace = (ad D.L ℂ x ^ 2).trace :=
  ⟨fun b => (w358394 a e 3).trans (by rw [b, a.w819044 e]), by rw [w358394 a e, trace_mul_cycle, mul_eq_one_comm.1 e, one_mul]⟩
theorem w607369 (e : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans e
  simp only [w063846.e2, w846479, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc, this, mul_one,
    one_mul, mul_zero]
  module
theorem v481252 (a : w792351 D.L x) (e : w059037 D.L ℂ x y = y - x ∨ w059037 D.L ℂ x y = x - y) :
    ∃ Z, (Z = x - y ∨ Z = y - x) ∧ ad D.L ℂ Z ^ 3 = 0 ∧ y = D.e2 Z *ᵥ x := by
  have k : ∀ Z (c : ℂ), ad D.L ℂ x *ᵥ Z = c • Z → D.e2 Z *ᵥ x = x - c • Z := fun Z c b => by
    simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w605519 Z x, b, mulVec_neg, mulVec_smul, w567354,
      smul_zero, neg_zero, add_zero, sub_eq_add_neg]
  unfold w059037 at e
  rcases e with e | e
  · have : ad D.L ℂ x *ᵥ (x - y) = x - y := by rw [mulVec_sub, w567354, e, zero_sub, neg_sub]
    exact ⟨_, .inl rfl, (w764202 a this).1, by rw [k _ 1 (by rwa [one_smul]), one_smul, sub_sub_cancel]⟩
  have : ad D.L ℂ x *ᵥ (y - x) = -(y - x) := by rw [mulVec_sub, w567354, e, sub_zero, neg_sub]
  exact ⟨_, .inr rfl, (w764202 (w834115 a) (by rw [w846479, neg_mulVec, this, neg_neg])).1, by
    rw [k _ (-1) (by rwa [neg_one_smul]), neg_one_smul, sub_neg_eq_add, add_sub_cancel]⟩
theorem w403913 (c : w773707 (w059037 D.L ℂ) x x') (a : w792351 D.L x) : w792351 D.L x' ∧ (ad D.L ℂ x' ^ 2).trace = (ad D.L ℂ x ^ 2).trace := by
  induction c with
  | refl => exact ⟨a, rfl⟩
  | tail _ e i =>
    obtain ⟨Z, -, b, rfl⟩ := v481252 i.1 e
    exact (w572751 (w226215 b) (w607369 b)).imp (· i.1) (·.trans i.2)
theorem w066414 (c : w773707 (w059037 D.L ℂ) x x') : w773707 (w059037 D.L ℂ) x' x := by
  induction c with
  | refl => exact .refl
  | tail _ e i => exact .head (e.imp (fun e => (w605519 _ _).trans ((congrArg _ e).trans (neg_sub _ _)))
      fun e => (w605519 _ _).trans ((congrArg _ e).trans (neg_sub _ _))) i
theorem w881288 {V W : Type} [Sub V] [Sub W] {B : V → V → V} {B' : W → W → W} (f : V → W) (φ : V → W) (s : ∀ a b, f a - f b = φ (a - b))
    (b : ∀ a b, B' (f a) (f b) = φ (B a b)) {x y : V} (c : w773707 B x y) : w773707 B' (f x) (f y) :=
  c.lift f fun _ _ e => by rw [Function.onFun, b, s, s]; exact e.imp (congrArg φ) (congrArg φ)
theorem w450539 (a : w954675 D.L g) (c : w773707 (w059037 D.L ℂ) x y) : w773707 (w059037 D.L ℂ) (g *ᵥ x) (g *ᵥ y) :=
  w881288 _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (a.w059037 _ _).symm) c
theorem w797641 (c : w773707 (w059037 D.L ℂ) x y) : w773707 (w059037 D.L ℂ) (-x) (-y) := c.lift (- ·) fun _ _ e => by
  simpa only [Function.onFun, w059037, w846479, neg_mulVec, mulVec_neg, neg_neg, neg_sub_neg] using e.symm
theorem v179057 (x : w295602 D.n ℂ) : (v132842 (ad D.L ℂ x))ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * v132842 (-ad D.L ℂ x) :=
  .trans (by rw [v132842, v132842, transpose_smul, transpose_add, transpose_pow]) (w757415 ((w003932 x).trans (mul_neg _ _).symm))

theorem w224517 (a : w792351 D.L x) (a' : w792351 D.L x') (t : (ad D.L ℂ x ^ 2).trace = (ad D.L ℂ x' ^ 2).trace) {S : w427199 D.n ℂ}
    (s : v132842 (ad D.L ℂ x') = S * (v132842 (ad D.L ℂ x) * v132842 (ad D.L ℂ x'))) : w773707 (w059037 D.L ℂ) x x' := by
  have u := (isUnit_iff_isUnit_det _).2 (w084195 (R := ℂ) D.mem).isUnit
  obtain ⟨w, e⟩ := mulVec_surjective_iff_isUnit.2 u (Sᵀ *ᵥ w825663 D.L ℂ *ᵥ x)
  obtain ⟨ξ, e1, e2⟩ : ∃ ξ, ad D.L ℂ (-x) *ᵥ ξ = ξ ∧ v132842 (-ad D.L ℂ x') *ᵥ (x - ξ) = 0 := by
    refine ⟨v132842 (-ad D.L ℂ x) *ᵥ w, by rw [w846479, mulVec_mulVec, w435615 (w571971 a)], mulVec_injective_iff_isUnit.2 u ?_⟩
    rw [mulVec_zero, mulVec_mulVec, ← v179057, mulVec_sub, mulVec_mulVec, mul_assoc, ← v179057, ← mul_assoc, ← mulVec_mulVec w, e,
      mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← s, mulVec_mulVec, sub_self]
  have p := (w764202 (w834115 a) e1).2.2
  rw [w846479, neg_neg] at p
  rw [w846479, neg_mulVec, neg_eq_iff_eq_neg] at e1
  have c1 : w773707 (w059037 D.L ℂ) x (x - ξ) := .single (.inr (by rw [w059037, mulVec_sub, w567354, e1]; simp))
  replace p : v132842 (ad D.L ℂ x) * ad D.L ℂ (x - ξ) = v132842 (ad D.L ℂ x) := by rw [w550753, mul_sub, p, sub_zero, w335788 a]
  generalize x - ξ = y at e2 c1 p
  obtain ⟨Z, z⟩ : ∃ Z, v132842 (ad D.L ℂ x') *ᵥ y = Z := ⟨_, rfl⟩
  have w617143 : ad D.L ℂ x' *ᵥ Z = Z := by rw [← z, mulVec_mulVec, w435615 a']
  have cm := w320133 (x := x') (Z := y - Z) (c := 0) (by
    rw [mulVec_sub, w617143, ← w142295 (ad D.L ℂ x'), sub_mulVec, e2, z, sub_zero, sub_self, zero_smul])
  rw [zero_smul, add_zero] at cm
  have q : ad D.L ℂ (y - Z) * v132842 (ad D.L ℂ x') = ad D.L ℂ y * v132842 (ad D.L ℂ x') := by rw [w550753, sub_mul, (w764202 a' w617143).2.1, sub_zero]
  have w087246 : v132842 (ad D.L ℂ x') * ad D.L ℂ (y - Z) = v132842 (ad D.L ℂ x') := (congrArg (· * _) s).trans (by
    rw [mul_assoc, mul_assoc, w757415 cm, q, ← mul_assoc (v132842 _), p, ← s])
  have c2 : w773707 (w059037 D.L ℂ) x (y - Z) := c1.tail (.inl (by
    rw [w059037, mulVec_sub, w567354, ← congrArg (_ *ᵥ ·) z, mulVec_mulVec, ← q, ← w757415 cm, w087246, z]; simp))
  obtain ⟨b, t'⟩ := w403913 c2 a
  have w105579 : ad D.L ℂ (y - Z) * v132842 (-ad D.L ℂ x') = -v132842 (-ad D.L ℂ x') := u.mul_left_cancel (by
    rw [← mul_assoc, neg_eq_iff_eq_neg.1 (w003932 (L := D.L) (y - Z)).symm, neg_mul,
      mul_assoc, mul_neg, ← v179057, ← mul_assoc, ← transpose_mul, w087246])
  rw [w757415 cm] at w087246
  have w358612 : ad D.L ℂ (y - Z) * ad D.L ℂ x' = ad D.L ℂ x' * ad D.L ℂ x' := by
    linear_combination (norm := noncomm_ring) w087246 - w105579 - w435615 a' - w435615 (w571971 a') -
      (ad D.L ℂ (y - Z) - ad D.L ℂ x') * w142295 (ad D.L ℂ x')
  refine w304938 D.mem (sub_eq_zero.1 ?_ : ad D.L ℂ (y - Z) = ad D.L ℂ x') ▸ c2
  rw [← t'] at t
  unfold w792351 at b a'
  generalize ad D.L ℂ (y - Z) = A, ad D.L ℂ x' = B at *
  have w475049 : (A - B) ^ 2 = A ^ 2 - B ^ 2 := by linear_combination (norm := noncomm_ring) -(2 * w358612 + cm)
  have w303567 : (A - B) * (A - B) ^ 2 = A - B := by
    rw [w475049]
    linear_combination (norm := noncomm_ring) b - a' - w358612 * B - (cm + w358612) * A - B * (cm + w358612)
  have := w667834 (A := (A - B) ^ 2) (by linear_combination (norm := noncomm_ring) (A - B) * w303567)
  rw [congrArg trace w475049, trace_sub, t, sub_self, eq_comm, Nat.cast_eq_zero, rank, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at this
  rw [← w303567, toLin'.injective (this.trans (map_zero _).symm), mul_zero]

theorem w564968 (a : w295602 D.n ℂ) : exp (ad D.L ℂ a) ∈ w300119 D.L := by
  unfold w300119; exact Submonoid.subset_closure (Set.mem_range_self a)
theorem w758238 (a : w295602 D.n ℂ) : exp (ad D.L ℂ a) * exp (ad D.L ℂ (-a)) = 1 := by
  rw [w846479, ← Matrix.exp_add_of_commute _ _ (Commute.refl (ad D.L ℂ a)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem w065708 (a : w792351 D.L x) (y : w295602 D.n ℂ) : w773707 (w059037 D.L ℂ) x (exp (ad D.L ℂ y) *ᵥ x) := by
  obtain ⟨k, t, e, T, u⟩ := small (ad D.L ℂ y) (v132842 (ad D.L ℂ x))
  rw [← one_smul ℂ (ad D.L ℂ y), ← e, smul_assoc, Matrix.exp_nsmul]
  rw [← w758509] at u ⊢
  have b := w206903 (L := D.L) (t • y)
  have i := w758238 (t • y)
  generalize exp (ad D.L ℂ (t • y)) = g, exp (ad D.L ℂ (-(t • y))) = g' at *
  have c : w773707 (w059037 D.L ℂ) x (g *ᵥ x) := w224517 a ((w572751 b i).1 a) (w572751 (x := x) b i).2.symm (S := g * T⁻¹.1) (by
    rw [show v132842 (ad D.L ℂ (g *ᵥ x)) = g * v132842 (ad D.L ℂ x) * g' by rw [← w757415 (b x).symm, mul_assoc, i, mul_one]]
    have := w078241 a
    generalize v132842 (ad D.L ℂ x) = π at u this
    linear_combination (norm := noncomm_ring) g * T⁻¹.1 * (u * π - this) * g' - g * T.inv_mul * π * g')
  induction k + 1 with
  | zero => rw [pow_zero, one_mulVec]; exact .refl
  | succ j i => rw [pow_succ', ← mulVec_mulVec]; exact c.trans (w450539 b i)
theorem w857745 (m : g ∈ w300119 D.L) : w954675 D.L g ∧ (∃ g' ∈ w300119 D.L, g * g' = 1) ∧ ∀ x, w792351 D.L x → w773707 (w059037 D.L ℂ) x (g *ᵥ x) := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨w206903 a, ⟨_, w564968 _, w758238 a⟩, fun x b => w065708 b a⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one _⟩, fun x _ => (one_mulVec x).symm ▸ .refl⟩
  | mul g h _ _ a b =>
    obtain ⟨a1, ⟨g', a2, a3⟩, w560602⟩ := a
    obtain ⟨w747348, ⟨h', w583709, w462446⟩, w810668⟩ := b
    exact ⟨a1.mul w747348, ⟨_, mul_mem w583709 a2, by rw [mul_assoc, ← mul_assoc h, w462446, one_mul, a3]⟩, fun x c =>
      mulVec_mulVec x g h ▸ (w560602 x c).trans (w450539 a1 (w810668 x c))⟩
theorem w108612 (y : w295602 D.n ℝ) : ad D.L ℂ (v337716 y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext i j; simp [ad, v337716, Matrix.sum_apply]
theorem w088821 {y : w295602 D.n ℝ} (m : y ∈ w715738 D.L) : w792351 D.L (v665522 y) := by
  rw [w792351, v665522, w758509, _root_.smul_pow, w108612, ← map_pow, m.1, map_neg, smul_neg, ← neg_smul, Odd.neg_pow (by decide), neg_neg,
    Complex.I_pow_three]

theorem w921032 (hc : Lie.w725101) : w644069 := fun D => ⟨fun g m => let ⟨a, ⟨_, b, c⟩, d⟩ := w857745 m
  ⟨⟨.of_mul_eq_one _ c, a⟩, (inv_eq_right_inv c).symm ▸ b, d⟩, fun y m => ⟨w088821 (connectedComponentIn_subset _ _ m), by
    obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y m
    convert w065708 (w088821 D.mem) (v337716 Y) using 1
    open scoped Matrix.Norms.Operator in
    rw [v665522, v665522, mulVec_smul, w108612, ← show _ = exp (Complex.ofRealHom.mapMatrix (ad D.L ℝ Y)) from
      NormedSpace.map_exp _ (continuous_id.matrix_map Complex.continuous_ofReal) _]
    exact congrArg _ (funext fun i => Complex.ofRealHom.map_mulVec _ _ i)⟩, fun _ _ c => ⟨w066414 c, fun a => (w403913 c a).1⟩⟩

theorem tor (u : P' * P = 1) {b c : w295602 D.n ℂ} (a : w954675 D.L (P * diagonal b * P')) (r : ∀ i j l, b i * b j = b l → c i + c j = c l) :
    ∃ h, P * diagonal c * P' = ad D.L ℂ h := by
  have k : ∀ (c : w295602 D.n ℂ) i, (P * diagonal c * P') *ᵥ P *ᵥ Pi.single i 1 = c i • P *ᵥ Pi.single i 1 := fun c i => by
    rw [mulVec_mulVec, mul_assoc, u, mul_one, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul']; rfl
  have k' : ∀ c w : w295602 D.n ℂ, P' *ᵥ (P * diagonal c * P') *ᵥ w = fun l => c l * (P' *ᵥ w) l := fun c w => by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; exact funext (mulVec_diagonal _ _)
  refine w492796 D.mem fun x => ?_
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 (.of_mul_eq_one_right _ u) x
  refine LinearMap.congr_fun (f := w447472 D.L ℂ ∘ₗ mulVecLin _ ∘ₗ mulVecLin P) (g := (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ
    w447472 D.L ℂ ∘ₗ mulVecLin P) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ((IsUnit.of_mul_eq_one_right _ u).mul_right_cancel
      (toLin'.injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)))) x
  change (ad D.L ℂ (_ *ᵥ P *ᵥ Pi.single i 1) * P) *ᵥ Pi.single j 1 =
    ((_ * ad D.L ℂ (P *ᵥ Pi.single i 1) - ad D.L ℂ (P *ᵥ Pi.single i 1) * _) * P) *ᵥ Pi.single j 1
  have e := congrArg (P' *ᵥ ·) (a.w059037 (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1))
  simp only [k, k', w758509, smul_mulVec, mulVec_smul] at e
  rw [← mulVec_mulVec, ← mulVec_mulVec _ _ P, sub_mulVec, ← mulVec_mulVec _ _ (ad _ _ _), ← mulVec_mulVec _ (ad _ _ _), k, k, w758509,
    smul_mulVec, mulVec_smul, eq_sub_iff_add_eq, ← add_smul]
  refine mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ u) ((mulVec_smul _ _ _).trans (.trans (funext fun l => ?_) (k' _ _).symm))
  exact mul_eq_mul_right_iff.2 ((mul_eq_mul_right_iff.1 (show b i * b j * _ = b l * _ by
    linear_combination (norm := skip) -congrFun e l; simp; ring)).imp_left (r i j l))

theorem v981642 (w874362 : w476069.w334230) : w943086 := fun D g a t => by
  obtain ⟨s, e, -, -, b, c, -, d, rfl, f, -⟩ := w874362 _ D.L ℂ (w084195 D.mem) g a
  refine mul_mem ?_ (w891384 d ▸ w564968 e)
  obtain ⟨P, P', v, u, rfl, -⟩ := w031293 (A := s) (PerfectField.separable_iff_squarefree.2 c.minpoly_squarefree)
    (by rw [minpoly_toLin', minpoly.aeval])
  have v0 : ∀ i, v i ≠ 0 := fun i z => spectrum.zero_notMem ℂ b.1 ((w506992 u v).ge ⟨i, z⟩)
  have cm : Commute (P * diagonal v * P') (IsNilpotent.exp (ad D.L ℂ e) - 1) := .sub_right (w891384 d ▸ Commute.exp_right
    (show Commute _ _ from (b.2 e).trans (by rw [f]))) (.one_right _)
  obtain ⟨w, w247127, w187560⟩ := w553964 (fun i => .mk0 _ (v0 i)) fun z m => t z (Subgroup.closure_mono (by
    rintro _ ⟨i, rfl⟩ k
    refine (w506992 u v).ge ⟨i, rfl⟩ (spectrum.mem_resolventSet_iff.2 ?_)
    have := ((Commute.refl _).mul_left cm.symm).add_right (.refl _)
    rw [← mul_one_add, add_sub_cancel] at this
    convert (cm.isNilpotent_mul_left d.isNilpotent_exp_sub_one).isUnit_add_left_of_commute k (.sub_right
      (Algebra.commute_algebraMap_right _ _) this) using 1
    simp [mul_sub]) m)
  obtain ⟨h, k⟩ := tor u b.2 fun i j l k => w187560 i j l (Units.ext k)
  exact (congrArg exp k).symm.trans ((w819982 u w).trans (congrArg (P * diagonal · * P') (funext w247127))) ▸ w564968 h

end w581521.w975152.K
