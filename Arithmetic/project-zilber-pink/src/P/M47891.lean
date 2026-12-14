import P.M32333
import P.M86607
import P.M98796
import P.M93091
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.T
open Matrix w581521.w380013 w581521.w380013.w559729 w990750 K A MvPowerSeries Filter Topology
open w692049 (w042895)
section
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {Λ : w476069.v574918 e.l} {P U : w300491 e} {Δ : v930162 Λ P} {ρ : ℝ}
  {ev w521630 : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : w427199 e.s.N ℂ}
end
variable (ty : w372996) (nat : w123242) (w656176 : w186554) (fb : w010274) (w109143 : w476069.w271660) (w644784 : w460388) (red : w380013.w450873)
include ty nat w656176 fb w109143 w644784 red
theorem w860553 (lx : w314186) (w120220 : w886833) : w712578 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w732965 ty nat w656176 fb w109143 w644784 red lx D C g s
  obtain ⟨c2, -, h2⟩ := w120220 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ P Δ
  have E : w457959 e := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := w644784.2 p e.toLoc
  obtain ⟨o, w156992, pc⟩ := Δ.ok
  obtain ⟨f1, f2, φ, G, f, w207706, w816711⟩ := Δ.iso
  obtain ⟨i, P₀, w962180, u⟩ := Δ.w332229
  have w075445 : w231902 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have N : w027302 e.toLoc Δ.a (v157470 Δ.c) Δ.F Δ.k⁻¹ := fun A _ => K.nat _ _ _ o A _ _ _ ⊤ _ _ (v014755 u.1) fun i =>
    h2 Λ p _ v387606 (by omega) (w990750.w569586 e.tow681938) _ _ _ o _ _ _ _ ⊤ _ e.w836620 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (w219399 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (w156992 i).2, pc⟩ ⟨1, K.v122109 o (w612098 v387606 E.v371353 o.pad.1) _, (one_mul _).symm⟩ w207706
      (w832757 w816711 (w433939 w075445)) _ (w685942 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 MvPowerSeries.C (Δ.a.d i))
  clear h1 h2 w
  refine ⟨fun w384715 => ?_, fun ρ U ev g v => ⟨⟨(E.v905798 (e.K.subtype.comp e.W.subtype) v.2.2.2.2.1).1.1.1, _, _, _, (w179757 w075445 ev).1, w384863 f2 _,
    v.2.2.2.2.2⟩, fun r1 => ⟨fun z Q s w603763 m => ?_, fun B w521630 w858269 w247127 w187560 => ?_⟩⟩⟩
  · have := w237871 (E.eq w962180 w384715 ⟨w384715.1, _, _, _, (w179757 w075445 (e.ι.comp constantCoeff)).1, w384863 f2 _, u⟩)
    exact ⟨e.ι.comp constantCoeff, w374367 w962180.1 this, fun x => congrArg e.ι (constantCoeff_C x), fun j => by simp, zero_lt_one,
      (E.v905798 e.W.subtype i).2.2 e.K.subtype, w400288 u this⟩
  · obtain ⟨Z, rfl, t⟩ := w354424 s
    rw [pow_one] at w603763 m
    have t := w777485 t p
    obtain ⟨w521630, Y, -, y, -, f'⟩ := o097893 K o E.w165243 ev (w939312 (w321692 E.w113447 (w089824 t) (w734571.v480196 fun i z => m i fun q => z (Subtype.ext q))) w835229)
      (w415937 w906533)
    exact ⟨w521630, _, (E.on N r1 v y t f').2 Q w603763⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 w858269
  have pd := w901015 v387606 E.v371353 E.v B
  obtain ⟨⟨Y, y, -⟩, y'⟩ := K.ty _ _ _ o _ _ _ ev w521630 pd (w921476 E.v371353 v (pow_ne_zero _ v918797) w247127 fun i => v456779.2 ((w187560 i).trans (w444468 _).ge))
  obtain ⟨Z, ⟨z, fl⟩, -⟩ := (K.w656176 _ _ _ o _ _ _ ev pd).2 Y (y' Y y).1 fun i j l => by
    simpa [w906533 i j l] using Ideal.mem_span_singleton.1 ((y' Y y).2.1 i j)
  have t := (pow_three _).trans (E.w113447.w881442 z z z)
  have q := w237472 E.w113447 (w777485 t (p ^ (B + 1)))
  obtain ⟨⟨Q, s⟩, m⟩ := E.on N r1 v y (w777485 t _) (w603278 (by rw [mul_one, q]; exact w906533) fl (w433939 (y' Y y).1) (isUnit_det_of_left_inverse q))
  exact ⟨_, Q, _, fun i v => z i fun q => v (by simp [q]), w145191 t, s, m Q s⟩
theorem w467332 (lx : w314186) : w268244 := fun D C g s => (w732965 ty nat w656176 fb w109143 w644784 red lx D C g s).v817128 fun _ H => ⟨H.1, by
  rintro p _ e q l P h ⟨i, c, x, j, a, f, u⟩
  have E := H.2 p e q l
  have K := E.K ⊤
  have a : w231902 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  have pa := w769008 (σ := Fin e.s.m) E.v
  have G := K.w113447 _ _ pa.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i', f₀, co, -⟩ := e.w369873.fn _ c u.1
  obtain ⟨Z, w512847⟩ : ∃ Z : w295602 e.s.N (MvPowerSeries (Fin e.s.m) e.w.V), Z = ∑ k, Pi.single (e.s.low k).1 (X k) := ⟨_, rfl⟩
  have z : w135607 e.H e.μ ⊤ Z := fun r v => ⟨by
    rw [w512847, Finset.sum_apply] at v
    obtain ⟨k, -, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    obtain rfl : r = e.s.low k := by_contra fun q => v (Pi.single_eq_of_ne q _)
    have := e.hH.2.2 (e.s.low k); rw [(e.s.low k).2] at this; omega, trivial⟩
  have t := (pow_three _).trans (G.w881442 z z z)
  obtain ⟨ψ, Y, -, y, ay, fl⟩ := o097893 K (v014755 u.1) (w612098 v387606 E.v371353 pa) (MvPowerSeries.C.comp x)
    (w939312 (w321692 G (w089824 (w777485 t p)) fun _ _ => trivial) (w179757 a MvPowerSeries.C)) (w415937 (w384863 f _))
  have key : ∀ {A : Type} [CommRing A] (τ : _ →+* A) (ι : e.w.V →+* A), τ.comp MvPowerSeries.C = ι →
      w568236 e.H (v157470 c) (Ideal.span {(p : A)}) (ι.comp x) (τ.comp ψ) (Y.map τ) ∧
      w925180 e.H e.μ (ex e.H (-((p : A) • τ ∘ Z)) * j.map ι * (Y.map τ)⁻¹) := by
    rintro A _ τ _ rfl
    have := w384863 fl τ
    rw [Matrix.map_mul, Matrix.map_mul, w769529 (w433939 ay), G.w477719, show τ ∘ (-(_ • Z)) = -((p : A) • τ ∘ Z) by funext i; simp] at this
    exact ⟨w378780 τ y (w084451 τ), this⟩
  refine ⟨i', fun r => ψ (f₀ r), (injective_iff_map_eq_zero (mulVecLin _)).2 fun w hw => ?_, fun ev Q y' F w603763 r => ?_⟩
  · obtain ⟨w253539, w085608⟩ := key constantCoeff (.id _) constantCoeff_comp_C
    rw [show constantCoeff ∘ Z = 0 by funext i; simp [w512847, Pi.single_apply, apply_ite constantCoeff], smul_zero, neg_zero, w161820.w287139,
      one_mul, show j.map (RingHom.id _) = j from rfl] at w085608
    have a0 := w179757 ay constantCoeff
    have := w318516 (v165967 w085608 (w433939 (w939312 a (w860305 a0)))) f
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (w433939 a0), nonsing_inv_mul_cancel_right _ _ (w433939 a)] at this
    have x0 := K.w199536 (v014755 u.1) E.w165243 w253539.1 w253539 this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors e.w.V) w
    choose v w573381 using hb
    let d : MvPowerSeries (Fin e.s.m) e.w.V →+ e.w.V := .mk' (fun G => ∑ k, constantCoeff (pderiv k G) * v k) fun _ _ => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    have L : w084172 constantCoeff d := fun _ _ => by
      simp only [d, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    obtain ⟨s, s1, s2⟩ := e.w369873.eta _ c u.1 i' f₀ co
    have d0 := w420516 (x := constantCoeff.comp ψ) E.v s s1 s2 (d := d.comp ψ.toAddMonoidHom)
      (fun a b => (congrArg d (map_mul ψ a b)).trans (L _ _)) fun r => Subtype.val_injective (by
        have := congrArg (b.1 • ·) (congrFun hw r)
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.smul_sum, ← mul_smul_comm, ← w573381] at this
        simpa [d, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, -coeff_zero_eq_constantCoeff] using this)
    obtain ⟨w223984, f1⟩ := key L.v779951 (TrivSqZeroExt.inlHom _ _) (RingHom.ext fun r => TrivSqZeroExt.ext (constantCoeff_C r)
      (show d _ = 0 by simp [d]))
    have pd := w612098 v387606 E.v371353 (w029721 E.v)
    rw [show L.v779951.comp ψ = (TrivSqZeroExt.inlHom _ _).comp x from RingHom.ext fun r => TrivSqZeroExt.ext
      (DFunLike.congr_fun x0 r).symm (d0 r)] at w223984
    rw [(K.ty _ _ _ (v014755 u.1) _ _ _ _ _ pd w223984.1).1.unique w223984 (K.v122109 (v014755 u.1) pd _), inv_one, mul_one, ← smul_neg] at f1
    have := ((K.w656176 _ _ _ (v014755 u.1) _ _ _ ((TrivSqZeroExt.inlHom _ _).comp x) pd).2 1 w835229 fun i j l => by
      rw [w906533 i j l]; exact dvd_zero _).unique (y₁ := -(L.v779951 ∘ Z)) (y₂ := 0) ⟨fun i q => z i fun v => q (by simp [v]), by
        rw [one_mul]; exact w304167 (w384863 f _) (w433939 (w179757 a _)).isRegular f1⟩ ⟨fun _ q => (q rfl).elim, by
        rw [smul_zero, w161820.w287139, one_mul]; exact w906533⟩
    refine funext fun k => (smul_eq_zero.1 ((w573381 k).symm.trans ?_)).resolve_left (nonZeroDivisors.coe_ne_zero b)
    have : d (Z (e.s.low k)) = 0 := congrArg TrivSqZeroExt.snd (neg_eq_zero.1 (congrFun this (e.s.low k)))
    simpa [d, w512847, Pi.single_apply, Subtype.val_inj, pderiv_X, apply_ite constantCoeff] using this
  · obtain ⟨w223984, f1⟩ := key ev.toRingHom (.id _) (RingHom.ext ev.commutes)
    obtain ⟨F₀, o, -⟩ := w083970 E.v371353 dvd_rfl r ((E.mk' (w777485 (by rw [w093170, t, Matrix.map_zero _ (map_zero _)]) _) i a f u w223984 f1).2 Q (by
        convert w603763 using 1; funext i; simp [w512847, Pi.single_apply, apply_ite ev, Finset.mul_sum, apply_ite Subtype.val]))
    exact ⟨(co _ _ _ o).1.2.1, fun r => ((co _ _ _ o).2 r).symm⟩⟩
theorem w817513 : w644176 := fun _ _ _ lx w432474 w945699 w068744 w673130 w547500 _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := w732965 ty nat w656176 fb w109143 w644784 red lx D C g s
  obtain ⟨c2, -, h2⟩ := w547500 g.tow681938
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l M k P h y F z w L ⟨i, c₀, x₀, j₀, a₀, f₀, u₀⟩ r w942729 ln
  have E : w457959 e := h1 p e rfl (by omega)
  replace h2 := h2 p e.toLoc rfl (by omega)
  clear h1 w547500 l c0
  have h3 := E.v371353
  have bs := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨F₁, w737203, rfl⟩ := w083970 h3 L.2.1 r u₀
  obtain ⟨g, w894435, ξ, F₀, w836701, hξ⟩ := e.w672876.2.2.2.w511153 p v387606 e.fix.1 e.w y (w238020 w737203)
  obtain ⟨c, w871141, ι, x, hx, ht, -, on⟩ := e.w369873.w700060 g w894435 (ξ.codRestrict e.w.V hξ) y F₀ w836701
  have o : c.w662836 x y F₀ := (on _ _ _).2 (hx ▸ w836701)
  have lo := lx D _ _ _ (w296492 o)
  obtain ⟨q, -, rfl⟩ := w138891 lx (w296492 o) (w296492 w737203)
  rw [← Matrix.mul_assoc _ q] at r ln
  have u := r.2.elim fun _ v => w373776 w871141 v.2 (w459576 (w986572 L.2.1 v.1) r.1) o
  obtain ⟨j, a, f, v⟩ := E.v387518 u u₀
  rw [v, mul_assoc, show j₀.map _ * w321856 e j = _ from (map_mul (w321856 e) _ _).symm] at r ln u
  replace a := w939312 (Λ := ⊤) ⟨a₀, fun _ _ _ => trivial⟩ a
  replace f := w318516 f₀ f
  generalize j₀ * j = j at r ln u a f
  obtain ⟨Z, rfl, t⟩ := w354424 w942729
  have t' := w378686 (w860305 a) t
  replace ln : w433119 e.tow681938 F₀ (w340883 e ((p : e.w.V) ^ 1 • j⁻¹ *ᵥ Z)) w := ⟨(w145191 t').1, ln.2.mono fun ζ m => w568379.1 (by
    have := w892966 lx (w568379.2 m) (w179757 (w860305 a) e.w.V.subtype).1 (w384863 (v165967 f (w433939 a)) _)
    rwa [← Matrix.mul_assoc h⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), ← Matrix.mul_assoc,
      w635649 (w179757 (w860305 a) _), mulVec_neg, mulVec_smul, w045393, mulVec_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ F₀,
      show j⁻¹.map _ * w321856 e j = _ from (map_mul (w321856 e) _ _).symm, nonsing_inv_mul _ (w433939 a), map_one, Matrix.one_mul] at this)⟩
  rw [pow_one] at ln ⊢
  obtain ⟨ψ, rfl, -, w333840, w294099⟩ := h2 c.R (v157470 c) x _ (v014755 w871141) t'
  clear h2 u₀ w737203 v
  obtain ⟨ψ', a1, a2, w770936, w786356⟩ := w673130 D C e.tow681938 _ _ g ξ y F₀ _ w w836701 ln
  have a0 : ∀ r, ((ψ (ι r)).map e.w.V.subtype).constantCoeff = ξ r := fun r => congrArg Subtype.val (DFunLike.congr_fun hx r)
  obtain rfl := w068744 D C e.tow681938 _ _ g _ ψ' _ (fun r => (a0 r).trans (a1 r).symm) (fun b => (w220534 _ (map_isIntegral_int g.o
    (NumberField.RingOfIntegers.isIntegral b))).trans ((congrArg _ (a0 _)).trans (a2 b).symm)) (w128290 E.w113447 _ ι ht w333840) w770936
  have co : w933418.v209447 c g.i (ι ∘ g.f) := fun x y F o => by
    obtain ⟨m, -, v, -⟩ := g.fr _ _ _ ((on _ _ _).1 o)
    have z : C.θ 3 y g.i ≠ 0 := fun z => bs.model.ne y m (funext fun j => (v j).symm.trans (mul_eq_zero_of_right _ z))
    have v : ∀ j, (x (ι (g.f j)) : ℂ) = _ := fun j => eq_div_of_mul_eq z (v j)
    exact ⟨⟨m, z, fun j => v j ▸ Subtype.property _, g.w344779.imp fun T b => ⟨b.1, fun j m => v j ▸
      (e.w.V.valuation_eq_one_iff _).1 ((b.2 j m).map (x.comp ι))⟩⟩, v⟩
  have nb : ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, (∃ Q, v010796 P h ((ev .X).1 • w340883 e ((p : e.w.V) • Z)) Q) ∧
      ∀ Q, v010796 P h ((ev .X).1 • w340883 e ((p : e.w.V) • Z)) Q → ∃ h', w588642 Q c (ev.toRingHom.comp ψ) h' := fun ev => by
    obtain ⟨Y, y, f'⟩ := w294099 ev
    rw [show (ev .X).1 • w340883 e ((p : e.w.V) • Z) = w340883 e ((ev .X * p) • Z) from funext fun _ => (mul_assoc _ _ _).symm]
    exact (E.mk' (w777485 t _) i a f u y (w603278 (by
      rwa [mul_assoc, w635649 a, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (w433939 a), one_mulVec, ← mul_assoc, w237472 E.w113447 (w777485 t _),
        one_mul]) f' (w433939 (w990750.T.v905798 E.v (E.K ⊤) (v014755 w871141) ⟨p, w820050 h3, y⟩).1) (isUnit_det_of_left_inverse (w237472 E.w113447 (w777485 t' _))))).imp_right
      fun m Q s => ⟨_, m Q s⟩
  have val := fun n f => E.w488423 (k := k) (n := n) (f := f) w432474 (σ := Unit) L u co
  choose Q hQ using fun ev => (nb ev).1
  choose y' F' hy using fun ev => w178100 h3 L r (hQ ev).1.1
  choose h' hh using fun ev => (nb ev).2 _ (hQ ev)
  have w093081 := fun ev => (w083970 h3 L.2.1 (hy ev) (hh ev)).elim fun _ o => co _ _ _ o.1
  obtain rfl := lo.1 (w 0) (zero_smul ℂ (w340883 e _) ▸ ln.2.self_of_nhds)
  have w464246 : ∀ f ∈ D.w414667, AnalyticAt ℂ (fun ζ => f (w ζ)) 0 := fun f ⟨⟨φ, d, v⟩, _⟩ =>
    have n := ((lo.2.2.2.2 _ ln.1).2 w ln).1.eventually_analyticAt.and ln.2
    ((d.comp (fun _ m => m.1.differentiableAt.differentiableWithinAt) fun ζ m => ⟨_, m.2.1, rfl⟩).analyticAt n).congr
      (n.mono fun ζ m => (v _ m.2.1).symm)
  refine ⟨g.i, (co _ _ _ o).1, fun n φ w357546 => ?_⟩
  obtain ⟨S, hS⟩ := val n φ w357546
  let e0 : PowerSeries e.w.V →ₐ[e.w.V] e.w.V := ⟨PowerSeries.constantCoeff, PowerSeries.constantCoeff_C⟩
  exact ⟨S, w825155 w432474 w945699 s L E.v w464246 (ln.2.mono fun _ m => m.1) (co _ _ _ o).1.2.1 (ρ := fun j => ψ (ι (g.f j))) w786356 w093081 (fun n f w357546 =>
    (val n f w357546).imp fun T hT => ⟨(hT e0 P _ _ _ (w436521 h3 (hQ e0).1.1 (w178935 h3 (hQ e0).1.1)) u r).2, fun ev =>
      (hT ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2⟩) w357546 fun ev => (hS ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2,
    fun ev Q y F s v => ((nb ev).2 Q s).elim fun _ b => hS ev Q _ y F s.1.1 b v⟩
end w581521.w438664.T
