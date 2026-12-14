import P.M62288
import P.M81660
import P.M48485
import P.M12715

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v132643.G
open Matrix Complex Filter Topology w581521.w964983 w581521.w964983.P
open scoped Classical
open w581521.v783488 (w122178)
open w933418 (w940399 v159054 v083616 w277309)
variable {D D' : w063846} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {y : w295602 D.n ℝ} {M N : ℕ}

structure w947202 : Prop where
  (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (w130284 : v783488.w832119) (w457948 : v783488.v824674) (w924829 : F.w311857) (w599009 : F.w997614) (w059456 : F.w406020) (w858088 : F.w600746)
  (w187008 : ∀ (D : w063846), ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X, v089970 γ y = y → γ = 1) (a2 : w810138.F.w410957) (wo : v783488.w580855) (wz : w234091.w023450) (w732350 : w234091.w563233)
  (sl : w388141) (du : F.w982208) (w899098 : v568754.w950072) (w603763 : v568754.w812411) (pc : w234091.w516496) (hk : w234091.w678707)
def w813652 (D D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (β : Matrix (Fin D.n) (Fin D'.n) ℚ) : Prop :=
  D.Hom D' α ∧ D'.Hom D β ∧ β * α = 1 ∧ α * β = 1
theorem w813652.symm (h : w813652 D D' α β) : w813652 D' D β α := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem w813652.v939934 (h : w813652 D D' α β) : D.v463352 D' α := by
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [h.2.2.1, rank_one, Fintype.card_fin] at e
  rw [h.2.2.2, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.1⟩
theorem w813652.v475459 (h : w813652 D D' α β) : ∃ d, w940399 D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := w234091.w106430 α βᵀ
  ⟨d, p, h.1, β, h.2.1, h.2.2.1, h.2.2.2, fun i j => ⟨by rw [show d * α i j = A i j from (congrFun₂ e i j).symm, Rat.den_intCast],
    by rw [show d * β j i = B i j from (congrFun₂ e' i j).symm, Rat.den_intCast]⟩⟩
theorem w813652.w601501 (h : w813652 D D' α β) (y) : v159054 β (v159054 α y) = y := by rw [← w354353, h.2.2.1, w221738]
theorem w110854 {E : w063846} {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨w234091.v747052.w120012 h.1 h'.1, fun y m => (w354353 (y := y) β).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem w520031 (Y : w947202) (h : D.v463352 D' α) (c : D.w296332 y) : D'.w296332 (v159054 α y) := by
  obtain ⟨-, -, a, b, -⟩ := Y.w599009 D D' α _ y h (L.w115923 (Y.w924829 D ⊤ y ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩).2.2.2.2.1)
  exact ((Y.w059456 D').2.1 _ (h.2.2.2 y c.1)).2 ((congrArg (D'.w457948 · _) b).trans (a.trans (((Y.w059456 D).2.1 y c.1).1 c)))
variable (D) in
def w354531 : Subgroup (w427199 D.n ℚ)ˣ := ⟨⟨⟨{u | D.Hom D u.1 ∧ D.Hom D u.2}, fun a b => ⟨w110854 b.1 a.1, w110854 a.2 b.2⟩⟩, w616951, w616951⟩,
  And.symm⟩
theorem w160565 (g : w354531 D) : w813652 D D g.1.1 g⁻¹.1.1 := ⟨g.2.1, g.2.2, g.1.4, g.1.3⟩
instance : MulAction (w354531 D) D.X where
  smul g y := ⟨v159054 g.1.1 y.1, g.2.1.2 _ y.2⟩
  one_smul _ := Subtype.ext w221738
  mul_smul _ _ _ := Subtype.ext (w354353 _)
theorem w418333 {n : ℕ} (γ δ : w473129 n) : w277309 (γ * δ).1 = w277309 γ.1 * w277309 δ.1 := L.w283727 γ δ
theorem w287438 {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : D.v463352 D (w277309 γ.1) := (L.w229411 D M).2 γ (((L.w229411 D M).1 γ).1 h).1
theorem w391106 (h : α * β = 1) (γ δ : w473129 D'.n) : β * (w277309 γ.1 * α) * (β * (w277309 δ.1 * α)) = β * (w277309 (γ * δ).1 * α) := by
  rw [w418333, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc α, h, Matrix.one_mul]
theorem w017548 (h : β * α = 1) : β * (w277309 (1 : w473129 D'.n).1 * α) = 1 := by rw [show w277309 (1 : w473129 D'.n).1 = 1 from L.w533388, Matrix.one_mul, h]
def w813652.lam (h : w813652 D D' α β) : D'.w499190 1 →* w354531 D := .mk' (fun γ => ⟨⟨β * (w277309 γ.1.1 * α), β * (w277309 γ.1⁻¹.1 * α), by
  rw [w391106 h.2.2.2, mul_inv_cancel, w017548 h.2.2.1], by rw [w391106 h.2.2.2, inv_mul_cancel, w017548 h.2.2.1]⟩, w110854 (w110854 h.1 (w287438 γ.2).2.2)
    h.2.1, w110854 (w110854 h.1 (w287438 γ⁻¹.2).2.2) h.2.1⟩) fun _ _ => Subtype.ext (Units.ext (w391106 h.2.2.2 _ _).symm)
theorem w813652.w356490 (h : w813652 D D' α β) {γ g} : h.lam γ = g ↔ α * g.1.1 = w277309 γ.1.1 * α :=
  ⟨fun e => e ▸ (Matrix.mul_assoc _ _ _).symm.trans (by rw [h.2.2.2, Matrix.one_mul]), fun e => Subtype.ext (Units.ext
    ((congrArg (β * ·) e.symm).trans (by rw [← Matrix.mul_assoc, h.2.2.1, Matrix.one_mul])))⟩
theorem w813652.w061240 (h : w813652 D D' α β) (γ) (y : D.X) : v159054 α (h.lam γ • y).1 = v089970 γ.1 (v159054 α y.1) :=
  (w354353 α).symm.trans ((congrArg (v159054 · y.1) (h.w356490.1 rfl)).trans ((w354353 _).trans (congrFun (v286093.w555126 γ.1) _)))
def w813652.v080436 (h : w813652 D D' α β) (N : ℕ) : Subgroup (w354531 D) := ((D'.w499190 N).subgroupOf (D'.w499190 1)).map h.lam
theorem w813652.v509008 (h : w813652 D D' α β) {g} : g ∈ h.v080436 N ↔ ∃ γ ∈ D'.w499190 N, α * g.1.1 = w277309 γ.1 * α :=
  ⟨fun ⟨γ, a, b⟩ => ⟨γ, a, h.w356490.1 b⟩, fun ⟨γ, a, b⟩ => ⟨⟨γ, w234091.w912113 (one_dvd N) a⟩, a, h.w356490.2 b⟩⟩
theorem w813652.le (h : w813652 D D' α β) (d : M ∣ N) : h.v080436 N ≤ h.v080436 M := Subgroup.map_mono (Subgroup.comap_mono (w234091.w912113 d))
theorem w020710 : w813652 D D 1 1 := w160565 1
theorem w813652.v111333 {E : w063846} {α' β'} (h : w813652 D D' α β) (h' : w813652 D E α' β') (p : 0 < M) : ∃ N, 0 < N ∧ h.v080436 N ≤ h'.v080436 M := by
  obtain ⟨N, q, -, k⟩ := (w234091.v747052.v473848 D' E (α' * β) (w813652.v939934 (β := α * β') ⟨w110854 h.2.1 h'.1, w110854 h'.2.1 h.1, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', h'.2.2.1, Matrix.one_mul, h.2.2.2], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, h.2.2.1, Matrix.one_mul, h'.2.2.2]⟩)).2 M p
  refine ⟨N, q, ?_⟩
  rintro _ ⟨γ, a, rfl⟩
  refine h'.v509008.2 ((k γ a).imp fun δ b => ⟨b.1, ?_⟩)
  have := congrArg (· * α) b.2
  simp only [Matrix.mul_assoc, h.2.2.1, Matrix.mul_one] at this
  exact this.symm

def w541791 (f : D.X → ℂ) (y : w295602 D.n ℝ) : ℂ := if h : y ∈ D.X then f ⟨y, h⟩ else 0
theorem w795995 (f : D.X → ℂ) (h : y ∈ D.X) : w541791 f y = f ⟨y, h⟩ := dif_pos h
variable (D) in
def v549765 : Subalgebra ℂ (D.X → ℂ) := (w902096 D).map (Pi.algHom _ _ fun y : D.X => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1)
def mk {f : w295602 D.n ℝ → ℂ} (h : f ∈ D.w414667) : v549765 D := ⟨fun y => f y, f, h, rfl⟩
theorem w408523 (F : v549765 D) : w541791 F.1 ∈ D.w414667 := F.2.elim fun _ h => w887782 h.1 fun _ m => (w795995 _ m).trans (congrFun h.2 _).symm
def ev (y : D.X) : v549765 D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (v549765 D).val
variable (c : w122178 D) (Y : w947202)
theorem w415029 (F : v549765 D) (y : D.X) : DifferentiableAt ℂ (fun v => w541791 F.1 (c.pt v)) (c.cd y) :=
  ((w733708 c).1 (w408523 F).1).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ y.2).1)
theorem w634741 {f g : w295602 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) (y : D.X) :
    fderiv ℂ (fun v => f (c.pt v)) (c.cd y) = fderiv ℂ (fun v => g (c.pt v)) (c.cd y) :=
  EventuallyEq.fderiv_eq ((c.op.1.eventually_mem (c.bij.2 _ y.2).1).mono fun v m => e _ (c.bij.1 v m).1)
theorem v485831 {P : Polynomial ℂ} (m : P.Monic) {a b : ℂ} (h : (P.scaleRoots b).eval a = 0) :
    ‖a‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + 1) * ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | n
  · rw [Polynomial.scaleRoots_zero, m.leadingCoeff, one_smul, Polynomial.eval_pow, Polynomial.eval_X] at h
    simp [eq_zero_of_pow_eq_zero h]
  obtain ⟨r, rfl⟩ := mul_left_surjective₀ n a
  have := Polynomial.IsRoot.norm_lt_cauchyBound m.ne_zero ((mul_eq_zero_iff_left (pow_ne_zero _ n)).1
    ((P.scaleRoots_eval_mul r b).symm.trans h))
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa using NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i k => Finset.single_le_sum
    (f := fun i => ‖P.coeff i‖₊) (fun _ _ => zero_le) k) le_rfl))
include Y
theorem v202846 : IsDomain (v549765 D) :=
  have : Nontrivial (v549765 D) := (ev ⟨_, w350410⟩).toRingHom.domain_nontrivial
  have : NoZeroDivisors (v549765 D) := ⟨fun {F G} e => (w624951.P.w403806 Y.w924829 _ (w408523 F) _ (w408523 G) fun x m => by
    rw [w795995 _ m, w795995 _ m]; exact congrFun (congrArg Subtype.val e) _).imp (fun z => Subtype.ext (funext fun y =>
      (w795995 _ y.2).symm.trans (z _ y.2))) fun z => Subtype.ext (funext fun y => (w795995 _ y.2).symm.trans (z _ y.2))⟩
  NoZeroDivisors.to_isDomain _
include c in
theorem w225675 (w344810 : w120082) : IsIntegrallyClosed (v549765 D) := by
  have := v202846 Y (D := D)
  refine (isIntegrallyClosed_iff (FractionRing (v549765 D))).2 fun {x} ⟨P, m, e⟩ => ?_
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (A := v549765 D) x
  have e := Polynomial.scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective _ _) e n
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, IsFractionRing.to_map_eq_zero_iff] at e
  have w464246 := fun F : v549765 D => ((Y.w457948 D c).choose_spec.2.2.2 _).1 (w408523 F).1
  obtain ⟨K, w456038, w475049, w303567⟩ : ∃ K : w295602 D.n ℝ → ℝ, (∀ v ∈ c.Ω, ContinuousAt (fun v => K (c.pt v)) v) ∧
      (∀ y ∈ D.X, ‖w541791 a.1 y‖ ≤ K y * ‖w541791 b.1 y‖) ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, K y ≤ C * (1 + ‖y‖) ^ k := by
    choose C k h using fun i => (w408523 (P.coeff i)).2
    refine ⟨fun y => ∑ i ∈ Finset.range P.natDegree, ‖w541791 (P.coeff i).1 y‖ + 1, fun v u => (tendsto_finsetSum _ fun i _ =>
      (w464246 _ v u).continuousAt.norm).add_const 1, fun y u => ?_, ∑ i ∈ Finset.range P.natDegree, |C i| + 1,
        ∑ i ∈ Finset.range P.natDegree, k i, fun y u => ?_⟩
    · have := v485831 (m.map (ev ⟨y, u⟩).toRingHom) (a := (ev ⟨y, u⟩).toRingHom a) (b := (ev ⟨y, u⟩).toRingHom b) (by
        rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m.leadingCoeff]), Polynomial.eval_map_apply, e, map_zero])
      simp only [m.natDegree_map, Polynomial.coeff_map] at this
      simp only [w795995 _ u]
      exact this
    rw [add_mul, Finset.sum_mul, one_mul]
    exact add_le_add (Finset.sum_le_sum fun i l => (h i y u).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (v207317 y)
      (Finset.single_le_sum (fun _ _ => zero_le) l)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (v207317 y))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (nonZeroDivisors.ne_zero n))
  rw [← w795995 b.1 z.2, ← (c.bij.2 _ z.2).2.1] at hz
  obtain ⟨h, h1, h2⟩ := w344810 _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected (w464246 a) (w464246 b) ⟨_, (c.bij.2 _ z.2).1, hz⟩ fun v u => ⟨K (c.pt v) + 1,
    (((w456038 v u).eventually_lt_const (lt_add_one _)).and (c.op.1.eventually_mem u)).mono fun w l => (w475049 _ (c.bij.1 w l.2).1).trans
      (mul_le_mul_of_nonneg_right l.1.le (norm_nonneg _))⟩
  have l : ∀ v ∈ c.Ω, ‖h v‖ ≤ K (c.pt v) := fun v u => le_of_tendsto_of_tendsto_of_frequently (h1 v u).continuousAt.norm (w456038 v u)
    (((not_eventually.1 fun z' => hz ((w464246 b).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected u z'
      (c.bij.2 _ z.2).1)).and_eventually (c.op.1.eventually_mem u)).mono fun w q => le_of_mul_le_mul_right (by
        rw [← norm_mul, mul_comm, ← h2 w q.2]; exact w475049 _ (c.bij.1 w q.2).1) (norm_pos_iff.2 q.1))
  refine ⟨mk (f := fun y => h (c.cd y)) ⟨(w733708 c).2 (h1.differentiableOn.congr fun v u => congrArg h (c.bij.1 v u).2), w303567.imp fun C =>
    .imp fun k q y u => ((l _ (c.bij.2 y u).1).trans_eq (congrArg K (c.bij.2 y u).2.1)).trans (q y u)⟩, eq_div_of_mul_eq
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n) ((map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext (funext fun y => ?_))))⟩
  have := h2 _ (c.bij.2 _ y.2).1
  simp only [(c.bij.2 _ y.2).2.1, w795995 _ y.2] at this
  exact (mul_comm _ _).trans this.symm
theorem w198674 (F : v549765 D) (w) : (fun y => fderiv ℂ (fun v => w541791 F.1 (c.pt v)) (c.cd y) w) ∈ D.w414667 :=
  let ⟨_, h1, h2, _⟩ := Y.w457948 D c
  (h1 _).1 (h2 (fun v => w541791 F.1 (c.pt v)) ((h1 _).2 (w887782 (w408523 F) fun y h => by rw [(c.bij.2 y h).2.1])) w)
def w269440 (p : Fin c.N) : Derivation ℂ (v549765 D) (v549765 D) := .mk' ⟨⟨fun F => mk (w198674 c Y F (Pi.single p 1)), fun F G => Subtype.ext
  (funext fun y => DFunLike.congr_fun ((w634741 c (g := fun x => w541791 F.1 x + w541791 G.1 x) (fun x m => by simp only [w795995 _ m]; rfl)
    y).trans (fderiv_fun_add (w415029 c F y) (w415029 c G y))) _)⟩, fun a F => Subtype.ext (funext fun y => DFunLike.congr_fun
      ((w634741 c (g := fun x => a * w541791 F.1 x) (fun x m => by simp only [w795995 _ m]; rfl) y).trans (fderiv_const_mul (w415029 c F y) a)) _)⟩
  fun F G => Subtype.ext (funext fun y => (DFunLike.congr_fun ((w634741 c (g := fun x => w541791 F.1 x * w541791 G.1 x) (fun x m => by
    simp only [w795995 _ m]; rfl) y).trans (fderiv_fun_mul (w415029 c F y) (w415029 c G y))) _).trans (by
      rw [(c.bij.2 _ y.2).2.1, w795995 _ y.2, w795995 _ y.2]; rfl))
def v024928 (g : w354531 D) : v549765 D →ₐ[ℂ] v549765 D := (Pi.algHom _ _ fun y => ev (g • y)).codRestrict _ fun F =>
  ⟨_, w783427 c c Y.hc Y.ce g.2.1 (w408523 F), funext fun y => w795995 _ (g • y).2⟩
def w874362 (g : w354531 D) : Matrix (Fin c.N) (Fin c.N) (v549765 D) := of fun p q => mk (w665880 c c Y.hc Y.ce Y.w457948 g⁻¹.2.1 q p)
theorem w436519 (g : w354531 D) (y : D.X) : ev (g • y) (w874362 c Y g).det = D.w825404 (v083616 g.1.1) y := by
  have := w257598 c c Y.hc Y.ce c g.2.1 g⁻¹.2.1 y.2
  rw [(w160565 g).2.2.1, w538809 c y.2] at this
  rw [eq_inv_of_mul_eq_one_left (w641439 c Y.hc Y.ce (w160565 g).v939934 y.2), w567767, AlgHom.map_det, ← det_transpose]
  exact eq_inv_of_mul_eq_one_left ((det_mul _ _).symm.trans ((congrArg det this.symm).trans det_one))
def w996675 (w344810 : w120082) : w272355 where
  Y := D.X
  H := v549765 D
  dom := v202846 Y
  w225675 := w225675 c Y w344810
  ev := ev
  cm := {y | D.w296332 y.1}
  den F h := Subtype.ext (funext fun y => (w795995 _ y.2).symm.trans (w624951.P.den c Y.w924829 Y.w059456 (w408523 F) (one_mem _) w350410 one_ne_zero
    (fun p q _ => (w795995 _ q.1).trans (h ⟨p, q.1⟩ q)) _ y.2))
  n := c.N
  d := w269440 c Y
  G := w354531 D
  π := .mk' (fun g => .ofAlgHom (v024928 c Y g⁻¹) (v024928 c Y g) (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (smul_inv_smul g y)))
    (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (inv_smul_smul g y)))) fun g h => AlgEquiv.ext fun F =>
      Subtype.ext (funext fun y => congrArg F.1 ((congrArg (· • y) (_root_.mul_inv_rev g h)).trans (mul_smul _ _ y)))
  w151792 g F y := congrArg F.1 (inv_smul_smul g y)
  w483388 g _ := w520031 Y (w160565 g).v939934
  j g := (w874362 c Y g).det
  ch g := ⟨_, rfl, fun F p => Subtype.ext (funext fun y => by
    refine (DFunLike.congr_fun ((w634741 c (g := fun x => w541791 F.1 (v159054 g⁻¹.1.1 x)) (fun x m => (w795995 _ m).trans
      (w795995 _ (g⁻¹ • (⟨x, m⟩ : D.X)).2).symm) y).trans (v113546 c c Y.hc Y.ce g⁻¹.2.1 y.2 (w415029 c F (g⁻¹ • y)))) _).trans
        (.trans ?_ (map_sum (ev y) _ _).symm)
    rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _)⟩
  Op := {A | ∃ M, 0 < M ∧ w020710.v080436 M ≤ A}
  up := fun A ⟨M, p, l⟩ => ⟨fun B k => ⟨M, p, l.trans k⟩, fun B ⟨N, q, k⟩ => ⟨M * N, mul_pos p q, le_inf ((w020710.le
    (dvd_mul_right M N)).trans l) ((w020710.le (dvd_mul_left N M)).trans k)⟩, fun g => (w020710.v111333 (w160565 g).symm p).imp fun N k =>
      ⟨k.1, fun h m => Subgroup.mem_map_equiv.2 (l (w020710.v509008.2 (((w160565 g).symm.v509008.1 (k.2 m)).imp fun γ e => ⟨e.1, (one_mul _).trans
        ((congrArg (· * g.1.1) e.2).trans ((mul_assoc _ _ _).trans (congrArg _ (w160565 g).2.2.1)))⟩)))⟩⟩

end w581521.v132643.G
