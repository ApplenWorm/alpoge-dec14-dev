import P.M36106
import P.M88921
import P.M83796
import P.M92253
import P.M80341
import P.M87029

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w095124
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v132643.B Filter
open w581521.v132643.G (w947202 v549765 mk w541791 w795995 w408523)
open w581521.w964983.P (w902096 w733708 w350410)
open w581521.w234091.Ab (v099498 lam)
open w581521.w934757 (w176056)
open w581521.v783488 (w122178)
variable {D D₁ : w063846} {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} {z : w295602 D.n ℝ} (l : Top.w925012 D₁ D α z)
include l

open Complex in
theorem w966163 (Y : w947202) {f : w295602 D.n ℝ → ℂ} (k : f ∈ D.w414667) : (fun y => f (w343542 α *ᵥ y + z)) ∈ D₁.w414667 := by
  obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.w130284 D₁) (Y.w130284 D)
  obtain ⟨o, C, k, b⟩ := k
  have m : ∀ x ∈ c.Ω, w343542 α *ᵥ c.pt x + z ∈ D.X := fun x hx => l.mem _ (c.bij.1 x hx).1
  obtain ⟨A, p, e⟩ := (w343542 α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(w733708 c).2 ((((w733708 c').1 o).comp (f := fun v => c'.cd (w343542 α *ᵥ c.pt v + z)) (fun v h => ?_) fun v h =>
    (c'.bij.2 _ (m v h)).1).congr fun v h => congrArg f (c'.bij.2 _ (m v h)).2.1.symm), |C| * (1 + A + ‖z‖) ^ k, k, fun y hy =>
      (b _ (l.mem y hy)).trans ?_⟩
  · obtain ⟨G, e, -⟩ := v099498 c' Y.hc Y.ce (m v h)
    have a1 : (w343542 α).map ofReal * D₁.w046811 (c.pt v) = D.w046811 (w343542 α *ᵥ c.pt v + z) * (w343542 α).map ofReal := by
      rw [w063846.w046811, w063846.w046811, L.w108612, L.w108612]
      exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) ((w234091.v747052.w333495 l.lie _).trans (by
        rw [L.w512220, Matrix.add_mul, l.w481399.1, add_zero]))).trans (Matrix.map_mul (f := ofRealHom)))
    have a2 : (w343542 α).map ofReal * D₁.pm (c.pt v) = D.pm (w343542 α *ᵥ c.pt v + z) * (w343542 α).map ofReal := by
      simp only [w063846.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
    generalize w343542 α = g at m e a2 ⊢
    obtain ⟨F, -, hF⟩ := v783488.w309628.left c'
    have o := c.op.1.eventually_mem h
    have d1 := ((LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.w464246.1 v h).differentiableAt.hasFDerivAt).add_const z
    have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v :=
      (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v + z) v ((v783488.w690583.v957874 (F.restrictScalars ℝ) _).comp
        (v783488.w690583.w360852 Y.hc Y.ce w350410 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
          (o.mono fun x hx => (hF _ (m x hx)).symm)
    obtain ⟨m1, w066881, -⟩ := c'.bij.2 _ (m v h)
    have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v + z)) v
      (c'.w464246.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
        (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D₁.pm (c.pt v) * c.B))).mulVecLin)
      d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
    have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v + z)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
      congrArg (· w) e1
    have q := lam c' Y.hc Y.ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w)
    rw [e2, w066881, L.w801708, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c Y.hc Y.ce h, mulVec_smul] at q
    change (G * _) *ᵥ w = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero q, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, e, one_mulVec]
  have : ‖w343542 α *ᵥ y + z‖ ≤ A * ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (add_le_add (e y) le_rfl)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y, norm_nonneg z]) k) (by positivity) (abs_nonneg C)
open MvPolynomial Top.w348581 w234091 in
theorem w779923 (w059456 : F.w406020) (pd : v499387) (lp : w689893) (w159225 : w628073) (sp : w234091.w792789) (w384715 : w356848) (C : D.v410370) (C₁ : D₁.v410370) {x} (hx : x ∈ D₁.X) :
    {x' ∈ D.X | ∀ n (Q : MvPolynomial (_ × _) w340002), Q.IsHomogeneous n → (∀ y ∈ D₁.X, aeval (fun p => C₁.θ 3 y p.1 *
      C.θ 3 (w343542 α *ᵥ y + z) p.2) Q = 0) → aeval (fun p => C₁.θ 3 x p.1 * C.θ 3 x' p.2) Q = 0}.Countable := by
  obtain ⟨E, e, w855738⟩ := pd D₁ D
  obtain ⟨U, -, -, hU⟩ := (sp D₁).1
  obtain ⟨G, w779923⟩ := (w159225 D₁ D E e w855738).1 U α
  have w365639 := ((w159225 D₁ D E e w855738).2.2 U α G w779923).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (w059456 D₁).2.2 ⊤ D₁.y₀ ⟨w350410, fun _ _ _ _ => trivial, L.w889875⟩⟩
  obtain ⟨w738687, w072722⟩ := w855274 l.lie l.w481399 cm (l.mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, w309973⟩ := w384715 D₁ D E e w855738 C₁ C 3 U α G y₁ _ three_pos dvd_rfl w072722 w779923
  have sg : ∀ y y', w228768 e (C₁.θ 3) (C.θ 3) (v780494 e y y') = fun p => C₁.θ 3 y p.1 * C.θ 3 y' p.2 := fun y y' =>
    _root_.funext fun p => by rw [w228768, w556606, w682564]
  refine (v288850 (z := z) e lp w855738 w365639 y₁ x).mono fun x' ⟨h1, h2⟩ => t2.ge ⟨(w855738.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩
  obtain ⟨n, P, a, -, rfl⟩ := t1 hf
  refine (Submodule.span_le (p := LinearMap.ker (aeval (w228768 e (C₁.θ 3) (C.θ 3) (v780494 e x x'))).toLinearMap)).2 ?_ (w309973 cm w738687 n P a fun τ b => (t2.le b).2 _ hf)
  rintro Q ⟨w087246, w105579, w358612⟩
  obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap w340002 ℂ) (x := Q)).2 fun c k => by
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 k; exact ⟨⟨_, w105579 d⟩, rfl⟩
  refine (aeval_map_algebraMap ℂ _ Q).trans (sg x x' ▸ h2 n Q (.of_map Subtype.val_injective w087246) fun y hy => sg y _ ▸
    (aeval_map_algebraMap ℂ _ Q).symm.trans (w358612 _ (v286093.w828154 _ _ ⟨(w855738.2.1 _ _).2 ⟨hy, l.mem y hy⟩, ?_⟩)))
  rw [w131333, w365639, add_sub_add_right_eq_sub, mulVec_sub]
  exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
omit l
variable {T : w534253} (o : w057085 T D) {C : D.v410370} {M : ℕ} {m : T.w558391}
theorem w623046 (t : ℂˣ) (f : T.R) : (fun y => T.ev (t • o.sec y) f) ∈ w902096 D := by
  obtain ⟨N, g, d, rfl⟩ := T.w779923 f
  refine Set.mem_of_eq_of_mem (by ext; simp [fun j => w192080 (d j)]) (sum_mem fun j (_ : j ∈ Finset.range N) =>
    (w902096 D).smul_mem (x := fun y => T.ev (o.sec y) (g j)) ?_ (t.1 ^ j))
  obtain ⟨A, a, b⟩ := T.w955998 (g j)
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact ((o.w357546 M j _ p).2 ⟨1, fun _ => 1, fun _ => g j, fun _ => ⟨d j, fun a γ s t => b a (q a γ s t)⟩, by simp⟩).1
variable {o}
open MvPolynomial in
theorem w545642 (w456816 : v132643.w968467) (p : 0 < M) (t : 3 ∣ M) (is : Is o 1 C M m) (x : T.X) : ∃ (B : _ → MvPolynomial m.κ w340002) (s : T.X → ℂ), s x ≠ 0 ∧
    ∀ x i, aeval (fun k => T.ev x (m.z k)) (B i) = C.θ 3 (o.pr x) i * s x := by
  obtain ⟨A, l⟩ := w807546 (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := w597279 (w701186.w578897 D).choose_spec p t is w456816 3 A three_pos dvd_rfl l
  simp only [w701186.v749107, w701186.w221738] at vr
  choose s s0 e using vr
  obtain ⟨k, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (w719578 (o := o) x))
  choose B q using fun I => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full (b I)).1 fun g k =>
    (dg I).2 g ((l g).2 (((is.w499190 g).1 k).imp fun _ => And.imp_left fun s => w234091.w912113 t s)))
  exact ⟨fun i => B (Fin.cons i fun _ => k), fun x => s x * C.θ 3 (o.pr x) k ^ a, mul_ne_zero (s0 x) (pow_ne_zero _ n), fun x i =>
    (comp_aeval_apply _ _ _).symm.trans ((congrArg _ (q _)).trans ((e x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm])))⟩
theorem w562182 (Y : w947202) (w344810 : v132643.w120082) (w456816 : v132643.w968467) (pd : w234091.v499387) (lp : w234091.w689893) (w159225 : w234091.w628073) (sp : w234091.w792789) (w384715 : w234091.w356848) (w774495 : w594545) :
    w254529 := by
  intro D C M T o m p t is D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ w692829 α z l
  obtain ⟨T', m', e, can, w774495⟩ := w774495 D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ w692829
  obtain ⟨c, -⟩ := Y.w130284 D₁
  haveI := v132643.G.v202846 Y (D := D₁)
  haveI := v132643.G.w225675 c Y w344810
  choose τ w353366 using fun x => (o₁.im.2 _ x).1 (o₁.sc _ (w719578 x)).1
  have w603763 : ∀ {T D} (o : w057085 T D) (t : ℂˣ), ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun o t y k => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y k).1
  have w222759 : ∀ f, (fun y => T.ev (o.sec (w343542 α *ᵥ y + z)) f) ∈ D₁.w414667 := fun f => by simpa only [one_smul] using w966163 l Y (w623046 o 1 f)
  obtain ⟨S, s1, s2, w624511⟩ : ∃ S : v568754 m m₁ (v549765 D₁), (∀ y, S.σ y = o₁.sec y) ∧ (∀ x, S.π x = o₁.pr x) ∧ ∀ y, S.l y = o.sec (w343542 α *ᵥ y + z) :=
    ⟨⟨_, fun x => ⟨_, w719578 x⟩, τ, _, fun x => (w353366 x).symm, fun t y => ⟨Subtype.ext (w603763 o₁ t y y.2), (inv_mul_eq_one.1 (w701186.w091934 (m := m₁)
      (x := o₁.sec y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 ((w353366 _).trans (by rw [w603763 o₁ t y y.2]))]))⟩, fun t f => (mk (w623046 o₁ t f)).2,
      fun f => (mk (w222759 f)).2, fun x₁ => ⟨_, (w779923 l Y.w059456 pd lp w159225 sp w384715 C C₁ (w719578 (o := o₁) x₁)).image o.sec, fun x h => by
        refine ((o.im.2 _ x).1 (o.sc _ (w719578 x)).1).imp fun s q => ⟨_, ⟨_, ⟨w719578 x, fun n Q a b => ?_⟩, rfl⟩, q⟩
        obtain ⟨⟨B, u, u0, i⟩, B₁, v, v0, j⟩ := And.intro (w545642 w456816 p t is x) (w545642 w456816 p₁ t₁ w692829 x₁)
        have k : ∀ x₁ x, MvPolynomial.aeval (w476996 m m₁ x₁ x) (MvPolynomial.aeval (fun p => (B₁ p.1).rename .inl * (B p.2).rename .inr) Q) =
            MvPolynomial.aeval (fun p => C₁.θ 3 (o₁.pr x₁) p.1 * C.θ 3 (o.pr x) p.2) Q * (v x₁ * u x) ^ n := fun x₁ x => by
          rw [MvPolynomial.comp_aeval_apply, ← w176056 a]
          simp only [map_mul, MvPolynomial.aeval_rename, w476996, Sum.elim_comp_inl, Sum.elim_comp_inr, i, j, mul_mul_mul_comm]
        exact (mul_eq_zero.1 ((k _ _).symm.trans (h _ fun y t s => by
          rw [k, w603763 o₁ t y y.2, w603763 o s _ (l.mem y y.2), b y y.2, zero_mul]))).resolve_right (pow_ne_zero _ (mul_ne_zero v0 u0))⟩⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨b, w277002, N, W, ok, w511153⟩ := S.v738330
  choose ι n0 using fun y => m.w096560 (S.l y)
  obtain ⟨s, ws⟩ : ∃ s : Fin N → D₁.X → ℂ, ∀ a i y, W a i y = s a y * S.η i y :=
    ⟨fun a y => W a (ι y) y / S.η (ι y) y, fun a i y => (eq_div_of_mul_eq (n0 y) ((ok a).2 i _ y)).trans (mul_div_right_comm _ _ _)⟩
  have hs : ∀ a, DifferentiableOn ℂ (fun v => w541791 (s a) (c.pt v)) c.Ω := fun a v h => by
    have d := (w733708 c).1 (w222759 (m.z (ι ⟨_, (c.bij.1 v h).1⟩))).1 v h
    have n := w624511 _ ▸ n0 ⟨_, (c.bij.1 v h).1⟩
    refine (((w733708 c).1 (w408523 ⟨_, ((ok a).1 (ι ⟨_, (c.bij.1 v h).1⟩)).1⟩).1 v h).mul (d.inv n)).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [Tendsto.eventually_ne d.continuousWithinAt n, self_mem_nhdsWithin] with u q r
    refine (eq_mul_inv_iff_mul_eq₀ q).2 ?_
    simp only [w795995 _ (c.bij.1 u r).1, ws, v568754.η, w624511]
  have sc : ∀ (t : ℂˣ) y, S.π (e.x (t • y)) = S.π (e.x y) ∧ S.τ (e.x (t • y)) = t * S.τ (e.x y) := fun t y => by
    have := S.e' (t * S.τ (e.x y)) (S.π (e.x y)); rwa [mul_smul, S.e, ← (e.act y).1] at this
  let σ (a y) := (S.τ (e.x y)).1 ^ b * s a (S.π (e.x y))
  let Λ (a) : T.R →ₐ[w340002] (T'.X → ℂ) := Pi.algHom _ _ fun y =>
    (Polynomial.eval₂AlgHom (T.ev (S.l (S.π (e.x y)))) (σ a y) fun _ => .all _ _).comp T.w868153
  have ev : ∀ a j f, T.v593690 j f → ∀ y, Λ a f y = σ a y ^ j * T.ev (S.l (S.π (e.x y))) f := fun a j f d y =>
    (congrArg (Polynomial.eval₂ _ _) (w929262 d)).trans ((Polynomial.eval₂_monomial _ _).trans (mul_comm _ _))
  have hm : ∀ a j f, T.v593690 j f → w954675 (b * j) (Λ a f) := fun a j f d t y => by
    simp only [ev a j f d, σ, sc, Units.val_mul, mul_pow, pow_mul, mul_assoc]
  have k : ∀ a j f, T.v593690 j f → (E T').toRingHom.IsIntegralElem (Λ a f) → Λ a f ∈ (E T').range := fun a j f d ⟨P, q, r⟩ =>
    ((w774495 _ _ (hm a j f d)).2 ⟨(w733708 c).2 ((((hs a).pow j).mul ((w733708 c).1 (w222759 f).1)).congr fun v h => by
      have := S.e' 1 ⟨_, (c.bij.1 v h).1⟩
      rw [one_smul, s1] at this
      simp [ev a j f d, σ, this, w795995 _ (c.bij.1 v h).1, w624511]), P, q, fun y =>
      (Polynomial.hom_eval₂ P _ (Pi.evalRingHom (fun _ => ℂ) y) _).symm.trans (congrFun r y)⟩).imp fun _ => funext
  let ψ := (AlgEquiv.ofInjective (E T') fun _ _ q => w652441 (congrFun q)).symm
  have w208323 : ∀ u, E T' (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (E T').range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (E T').range := m.w349825 (S := ((E T').range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => let ⟨P, q, r⟩ := ((ok a).1 i).2
        k a 1 _ (m.w617143 i) ⟨_, q.map (e.r : T₁.R →+* T'.R), (Polynomial.eval₂_map _ _ _).trans ((Polynomial.eval₂_congr
          (RingHom.ext fun f => funext fun y => by exact (e.act y).2.2 f) (funext fun y => by simp [ev a 1 _ (m.w617143 i), σ, ws, v568754.η, mul_assoc]; rfl) rfl).trans
          ((Polynomial.hom_eval₂ P _ (Pi.ringHom fun y => Pi.evalRingHom (fun _ => ℂ) (e.x y)) _).symm.trans ((congrArg _ r).trans (map_zero _))))⟩
    obtain ⟨n, g, d, rfl⟩ := T.w779923 f
    letI := (E T').toRingHom.toAlgebra
    exact map_sum (Λ a) _ _ ▸ sum_mem fun j _ => k a j _ (d j) ((m.w159352 (g j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (E T').range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => w208323 ⟨_, u f f.2⟩) :)
  refine ⟨T', m', e, ⟨_, N, fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), σ, b, ⟨w277002, fun a j f d =>
    ⟨(w208323 ⟨_, r a f⟩).symm.subst (motive := w954675 _) (hm a j f d), fun y => (congrFun (w208323 _) y).trans (ev a j f d y)⟩⟩, fun y =>
      (w511153 (S.π (e.x y))).imp fun a ⟨i, n⟩ => mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (left_ne_zero_of_mul (ws a i _ ▸ n))⟩,
    can, fun y => ?_, fun j f d => ((w774495 j _ d).1 ⟨f, fun _ => rfl⟩).1⟩
  rw [← s2]
  exact (congrArg o.pr (w624511 _)).trans (o.sc _ (l.mem _ (S.π _).2)).1

end w581521.w243304.w095124
