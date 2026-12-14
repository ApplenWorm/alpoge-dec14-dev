import P.M79204
import P.M90390
import P.M05710
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix Complex Filter Topology Asymptotics MvPolynomial
open w692049 (v166931)
open W (v441415 Le)
open w581521.v783488 (w122178)
open w581521.w964983 (v276258 v930430 w731612)
open w581521.w964983.P (w902096 w963817 v834731 w893910 w733844 w099627 w733708 w054161 w006277)
open Z.w856118 (v905798 w897001 w367788)
open w624951.P (w854350)
variable {D : w063846} {f g : w295602 D.n ℝ → ℂ} {x : w295602 D.n ℝ} {m m' : ℕ} {ι κ : Type}

theorem v232594 (a : v166931 D f x m) (b : v166931 D g x m') : v166931 D (fun y => f y * g y) x (m + m') :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem v511322 (a : ContinuousWithinAt f D.X x) : v166931 D f x 0 := (a.tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
theorem w656026 (t : Finset ι) {F : ι → w295602 D.n ℝ → ℂ} (h : ∀ i ∈ t, v166931 D (F i) x m) :
    v166931 D (fun y => ∏ i ∈ t, F i y) x (t.card * m) :=
  (IsBigO.finsetProd h).congr_right fun _ => by rw [Finset.prod_const, ← pow_mul, mul_comm]
theorem v182947 (a : v166931 D f x m) (r : ℕ) : v166931 D (fun y => f y ^ r) x (r * m) :=
  (IsBigO.pow a r).congr_right fun _ => by rw [← pow_mul, mul_comm]
theorem v976526 (t : Finset ι) {F : ι → w295602 D.n ℝ → ℂ} (h : ∀ i ∈ t, ContinuousWithinAt (F i) D.X x) {i : ι} (q : i ∈ t)
    (a : v166931 D (F i) x m) : v166931 D (fun y => ∏ i ∈ t, F i y) x m := by
  classical
  exact (v232594 a (w656026 (t.erase i) fun j e => v511322 (h j (Finset.mem_of_mem_erase e)))).congr_left
    fun y => Finset.mul_prod_erase t (F · y) q
theorem w561634 {D₀ : w063846} (A : Matrix (Fin D.n) (Fin D₀.n) ℝ) (h : ∀ y ∈ D₀.X, A *ᵥ y ∈ D.X) {x : w295602 D₀.n ℝ}
    (a : v166931 D f (A *ᵥ x) m) : v166931 D₀ (fun y => f (A *ᵥ y)) x m :=
  (IsBigO.comp_tendsto a (A.mulVecLin.toContinuousLinearMap.continuous.continuousWithinAt.tendsto_nhdsWithin h)).trans
    ((A.mulVecLin.toContinuousLinearMap.differentiableAt.isBigO_sub.mono nhdsWithin_le_nhds).norm_norm.pow m)
theorem w528248 (c : w122178 D) {a b : ι → w295602 D.n ℝ → ℂ} (ha : ∀ i, D.w750543 (a i)) (hb : ∀ i, D.w750543 (b i))
    (n : ∀ x ∈ D.X, ∃ i, b i x ≠ 0) (e : ∀ x ∈ D.X, ∀ i, f x * b i x = a i x) : D.w750543 f := (w733708 c).2 fun v h => by
  obtain ⟨i, z⟩ := n _ (c.bij.1 v h).1
  have d : DifferentiableWithinAt ℂ (fun v => a i (c.pt v) / b i (c.pt v)) c.Ω v := by
    simp only [div_eq_mul_inv]
    exact ((w733708 c).1 (ha i) v h).mul (((w733708 c).1 (hb i) v h).inv z)
  exact d.congr_of_eventuallyEq
    (((((w733708 c).1 (hb i) v h).continuousWithinAt.tendsto.eventually_ne z).and eventually_mem_nhdsWithin).mono
      fun w q => eq_div_of_mul_eq q.1 (e _ (c.bij.1 w q.2).1 i)) (eq_div_of_mul_eq z (e _ (c.bij.1 v h).1 i))
variable [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {B : ℝ} {w : ℕ}
theorem w457173 (t : ∀ i, (fun y => θ y i) ∈ D.w414667) (h : D.w750543 f) (l : ∀ x ∈ D.X, Le B w (f x) (θ x)) : f ∈ D.w414667 := by
  obtain ⟨A, e, -, b⟩ := w897001 t
  refine ⟨h, Real.exp B * A ^ w, e * w, fun y hy => ((l y hy).2 (.refl ℂ)).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b y hy) w) (Real.exp_pos _).le
theorem v852754 (w924829 : F.w311857) (t : ∀ i, (fun y => θ y i) ∈ D.w414667) {P : Polynomial (MvPolynomial κ ℂ)} (h : P.Monic) :
    {φ : D.X → ℂ | (∃ f ∈ D.w414667, (fun x : D.X => f x) = φ) ∧ ∀ x : D.X, P.eval₂ (eval (θ x)) (φ x) = 0}.Finite := by
  let T : Subalgebra ℂ (D.X → ℂ) := (w902096 D).map (Pi.algHom ℂ _ fun x : D.X => Pi.evalAlgHom ℂ _ x.1)
  haveI : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  haveI : NoZeroDivisors T := ⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ e
    exact (w624951.P.w403806 w924829 a ha b hb fun x q => congrFun (congrArg Subtype.val e) ⟨x, q⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 x.2)) fun z => Subtype.ext (funext fun x => z x.1 x.2)⟩
  haveI := NoZeroDivisors.to_isDomain T
  let j : MvPolynomial κ ℂ →+* T := (aeval fun i => (⟨_, _, t i, rfl⟩ : T)).toRingHom
  refine ((Polynomial.finite_setOf_isRoot (h.map j).ne_zero).image Subtype.val).subset ?_
  rintro _ ⟨⟨f, a, rfl⟩, e⟩
  refine ⟨⟨_, f, a, rfl⟩, (Polynomial.eval_map _ _).trans (Subtype.ext (funext fun x => ?_)), rfl⟩
  refine (Polynomial.hom_eval₂ P j ((Pi.evalRingHom _ x).comp T.val.toRingHom) _).trans (Eq.trans ?_ (e x))
  congr 1
  exact ringHom_ext (fun r => by simp [j]) fun i => by simp [j]

theorem w902666 (cn : w731612) (w130284 : v783488.w832119) (w537118 : w964983.w388141) (w924829 : F.w311857) : w715576 := by
  intro D κ _ θ N k w n B ψ t h r w575353
  classical
  obtain ⟨c, -⟩ := w130284 D
  have m := fun i => w457173 (fun i => (t i).1) (h i).1 fun _ => w954638 (h i).2
  have ms := fun γ (q : γ ∈ D.w499190 N) i => ((w537118 D).2.2 γ (k * w) _ (v905798 q)).1 (m i)
  have e0 : ∀ γ ∈ D.w499190 N, ∀ x ∈ D.X, (D.w825404 (v930430 D γ) x ^ k)⁻¹ • θ (v089970 γ x) = θ x ∧
      ∀ i, (D.w825404 (v930430 D γ) x ^ k)⁻¹ ^ w * ψ i (v089970 γ x) = v276258 D γ (k * w) (ψ i) x := fun γ q x hx =>
    ⟨by rw [w367788 t q hx, inv_smul_smul₀ (pow_ne_zero _ (w733844 cn (v905798 q) hx).1)],
      fun i => by rw [v276258, inv_pow, ← pow_mul, inv_mul_eq_div]⟩
  let F : w473129 D.n → Fin n → D.X → ℂ := fun γ i x => v276258 D γ (k * w) (ψ i) x
  have fin : (F '' D.w499190 N).Finite := by
    choose P p1 p2 w042049 _ using fun i => (h i).2
    refine (Set.Finite.pi' fun i => v852754 w924829 (fun i => (t i).1) (p1 i)).subset ?_
    rintro _ ⟨γ, q, rfl⟩ i
    refine ⟨⟨_, ms γ q i, rfl⟩, fun x => ?_⟩
    have := (W.w933133.w269974 (RingHom.id ℂ) (fun n => (p2 i n).1) (D.w825404 (v930430 D γ) x ^ k)⁻¹ _ _).trans
      (mul_eq_zero_of_right _ (w042049 i _ (w893910 (v905798 q) x.2)))
    rw [(e0 γ q x x.2).2] at this
    rw [← (e0 γ q x x.2).1]
    exact this
  choose! g g1 g2 using fun φ (q : φ ∈ fin.toFinset) => fin.mem_toFinset.1 q
  have cc : ∀ γ, ∀ δ ∈ D.w499190 N, ∀ i, ∀ x ∈ D.X, v276258 D γ (k * w) (ψ i) (v089970 δ x) =
      D.w825404 (v930430 D δ) x ^ (k * w) * v276258 D (γ * δ) (k * w) (ψ i) x := fun γ δ q i x hx => by
    rw [v276258, v276258, w963817, w099627, (w733844 cn (v905798 q) hx).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (w733844 cn (v905798 q) hx).1)]
  have c1 : ∀ γ γ', F γ = F γ' → ∀ δ ∈ D.w499190 N, F (γ * δ) = F (γ' * δ) := fun γ γ' e δ q => funext fun i => funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (w733844 cn (v905798 q) x.2).1) ((cc γ δ q i x x.2).symm.trans
      ((congrFun (congrFun e i) ⟨_, w893910 (v905798 q) x.2⟩).trans (cc γ' δ q i x x.2)))
  have c2 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.w499190 N, F (g φ * δ) ∈ fin.toFinset := fun φ a δ q =>
    fin.mem_toFinset.2 ⟨_, mul_mem (g1 φ a) q, rfl⟩
  have w915672 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.w499190 N, F (g (F (g φ * δ)) * δ⁻¹) = φ := fun φ a δ q => by
    rw [c1 _ _ (g2 _ (c2 φ a δ q)) _ (inv_mem q), mul_inv_cancel_right, g2 φ a]
  refine ⟨fin.toFinset.card, fun x => (∏ φ ∈ fin.toFinset, ∏ i, v276258 D (g φ) (k * w) (ψ i) x) ^ r,
    Finset.card_pos.2 ⟨_, fin.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩, ⟨?_, fun δ q x hx => ?_⟩, fun x hx => ⟨?_, fun z => ?_,
      fun m o => v182947 (w656026 _ fun φ a => ?_) r⟩⟩
  · exact w964983.P.w887782 ((w902096 D).pow_mem ((w902096 D).prod_mem fun φ a => (w902096 D).prod_mem (t := Finset.univ) fun i _ =>
      ms _ (g1 φ a) i) r) fun y _ => by simp only [Pi.pow_apply, Finset.prod_apply]
  · simp only [cc _ δ q _ x hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow, ← pow_mul]
    refine congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg (· ^ r) (Finset.prod_nbij' (fun φ => F (g φ * δ))
      (fun φ => F (g φ * δ⁻¹)) (fun φ a => c2 φ a δ q) (fun φ a => c2 φ a _ (inv_mem q)) (fun φ a => w915672 φ a δ q)
      (fun φ a => by simpa only [inv_inv] using w915672 φ a _ (inv_mem q)) fun φ a => Finset.prod_congr rfl fun i _ => ?_))
    exact (congrFun (congrFun (g2 _ (c2 φ a δ q)) i) ⟨x, hx⟩).symm
  · have := v315885 (v260819 fin.toFinset fun φ a => v260819 Finset.univ fun i _ => (congrArg₂ (Le B w) ((e0 _ (g1 φ a) x hx).2 i)
      (e0 _ (g1 φ a) x hx).1).mp (w196144 (w954638 (h i).2 (w893910 (v905798 (g1 φ a)) hx)) _)) r
    rwa [Finset.card_fin, ← mul_assoc _ (n : ℝ), ← mul_assoc _ n] at this
  · obtain ⟨φ, a, z⟩ := Finset.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero z)
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
    exact ⟨_, g1 φ a, i, (div_eq_zero_iff.1 z).resolve_right (pow_ne_zero _ (w733844 cn (v905798 (g1 φ a)) hx).1)⟩
  · obtain ⟨i, o⟩ := o _ (g1 φ a)
    exact v976526 _ (fun i _ => w054161 c (ms _ (g1 φ a) i).1 x hx) (Finset.mem_univ i) ((v232594 (w561634 _
      (fun y => w893910 (v905798 (g1 φ a))) o) (v511322 (((w054161 c (w006277 cn _).1 x hx).pow _).inv₀
        (pow_ne_zero _ (w733844 cn (v905798 (g1 φ a)) hx).1)))).congr_left fun y => (div_eq_mul_inv _ _).symm)

theorem w069986 (C : D.v410370) {σ y y' u N} (p : 0 < N) (d : 3 ∣ N) (h : C.w180751 σ y y' u) : ∀ x' ∈ D.X, ∃ x, C.w202300 σ u N x x' := by
  obtain ⟨u', -, a, b⟩ := (w234091.v674970 D (w234091.w964141 C) σ y y' u h).1
  exact fun x' q => ((C.lin N _ _ _ _ p d a).choose_spec.2 x' q).1.imp fun x e => (b N p x x').2 e

theorem w455305 {j : ℕ} (A : Matrix κ κ ℂ) (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) :
    ∃ P' : MvPolynomial κ ℂ, P'.IsHomogeneous j ∧ ∀ (z z' : κ → ℂ) (a : ℂ), A *ᵥ z' = a • (fun i => σ (z i)) →
      eval z' P' = a ^ j * σ (eval z P) := by
  refine ⟨aeval A.toMvPolynomial (map (σ : ℂ →+* ℂ) P), one_mul j ▸ (h.map _).aeval _ A.toMvPolynomial_isHomogeneous,
    fun z z' a b => ?_⟩
  have g : ∀ p : MvPolynomial κ ℂ, aeval z' p = eval z' p := fun _ => rfl
  rw [w234091.w801962.w201548, ← Z.v080436.w615984 (h.map _), ← b]
  exact (comp_aeval_apply _ (aeval z') _).trans (congrArg (fun y : κ → ℂ => eval y (map (σ : ℂ →+* ℂ) P))
    (funext fun i => (g _).trans (by rw [toMvPolynomial_eval_eq_apply])))

theorem w945489 (cn : w731612) (w130284 : v783488.w832119) : w844203 := by
  intro D C N k p d wt
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨r, w575353, full⟩ := (C.base N p d).1.full
  have w101995 := (C.base 3 three_pos dvd_rfl).1
  refine ⟨r, w575353, fun σ y y' u κ B f w209388 mk w357546 le => ?_⟩
  obtain ⟨A, -, hA⟩ := C.lin N σ y y' u p d mk
  have w589363 : ∀ i, D.w387038 N (k * (r * κ)) fun x => C.θ 3 x i ^ (r * κ) := fun i =>
    Z.v080436.w638585 ⟨w101995.w499379 i, fun γ g => (w854350 wt i).2 γ (w234091.w912113 d g)⟩ _
  have T : ∀ f, D.w387038 N (k * (r * κ)) f → ∃ f', D.w387038 N (k * (r * κ)) f' ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      A *ᵥ C.θ N x' = a • (fun i => σ (C.θ N x i)) → f' x' = a ^ (k * κ) * σ (f x) := fun f q => by
    rw [mul_left_comm] at q ⊢
    obtain ⟨P, h, e⟩ := (full _ _).1 q
    obtain ⟨P', h', e'⟩ := w455305 A σ h
    exact ⟨_, (full _ _).2 ⟨P', h', fun _ _ => rfl⟩, fun x hx x' a b => (e' _ _ a b).trans (by rw [e x hx])⟩
  obtain ⟨F, hF, w772004⟩ := T f w357546
  choose G hG w659517 using fun i => T _ (w589363 i)
  have key : ∀ x x', C.w202300 σ u N x x' → ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ (∃ i, G i x' ≠ 0) ∧ x ∈ D.X ∧
      ∀ i, s ^ (r * κ) * σ (f x) * G i x' = F x' * C.θ 3 x' i ^ (r * κ) := fun x x' ⟨v, a, b⟩ => by
    obtain ⟨hx, -, s, s0, e⟩ := (C.ex 3 σ three_pos dvd_rfl w209388).2 x x' v a (C.wf _ _ _ _ a).2.2.1
    obtain ⟨t, t0, e'⟩ := (hA x hx).2 x' v a b
    obtain ⟨i, n⟩ := Function.ne_iff.1 (w101995.model.ne x hx)
    refine ⟨s, s0, e, ⟨i, (w659517 i x hx x' t e').trans_ne (mul_ne_zero (pow_ne_zero _ t0)
      ((map_ne_zero σ).2 (pow_ne_zero _ n)))⟩, hx, fun i => ?_⟩
    rw [w659517 i x hx x' t e', w772004 x hx x' t e', e, Pi.smul_apply, smul_eq_mul, map_pow, mul_pow]
    ring
  choose! b hb using w069986 C p d mk
  choose! s s0 s1 s2 w624511 w886459 using fun x' q => key _ x' (hb x' q)
  refine ⟨fun x' => s x' ^ (r * κ) * σ (f (b x')), ⟨w457173 w101995.w499379 (w528248 c (fun i => (Z.v080436.w186267 hF (w589363 i)).1.1)
    (fun i => (hG i).1.1) s2 w886459) fun x q => (congrArg (Le B _ _) (s1 x q)).mpr (w196144 (w280878 (le _ (w624511 x q)) σ) _),
      fun γ g x q => ?_⟩, fun x x' h => ?_⟩
  · obtain ⟨i, n⟩ := s2 x q
    have := w886459 _ (w893910 (v905798 g) q) i
    rw [(hG i).2 γ g x q, hF.2 γ g x q, show C.θ 3 (v089970 γ x) i ^ (r * κ) = _ from (w589363 i).2 γ g x q,
      mul_mul_mul_comm _ (F x), ← w886459 x q i] at this
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (w733844 cn (v905798 g) q).1) n) (this.trans (mul_mul_mul_comm _ _ _ _))
  · obtain ⟨t, t0, t1, ⟨i, n⟩, -, w748634⟩ := key x x' h
    exact ⟨t, t0, t1, mul_right_cancel₀ n ((w886459 x' (C.wf _ _ _ _ h.choose_spec.1).2.1 i).trans (w748634 i).symm)⟩

end w581521.w612598.Q
