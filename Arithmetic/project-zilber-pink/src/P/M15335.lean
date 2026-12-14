import P.M55265
import P.M62225
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w442963
open w380013 w380013.w442963 Polynomial
open MvPowerSeries (constantCoeff)
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {W : Type} [CommRing W] {U : w798693 p W m}

variable (U) in
def w161148 (θ : U.S →+* w413510 m W) : Prop := U.w213904 (constantCoeff.comp θ) θ
variable (U) in
def w767388 (𝓡 : (U.S →+* w413510 m W) → w413510 m W → Prop) : Prop := ∃ (h : U.S) (V : w798693 p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ w954675 U V π ∧ ∀ θ u, 𝓡 θ u → w161148 U θ → IsUnit (θ h) → ∃ θ' : V.S →+* w413510 m W, θ'.comp π = θ ∧ θ' y = u
variable {𝓡 : (U.S →+* w413510 m W) → w413510 m W → Prop}

theorem w161148.v609327 (e2 : w914625) (w : w371044 p W) (d : U.w806956) {θ} (h : w161148 U θ) : v795985 p θ := fun a ha => by
  obtain ⟨s, s1, s2⟩ := (e2 p W m U w _ (show (constantCoeff.comp θ).comp U.j = _ by
    rw [RingHom.comp_assoc, h.1]; exact MvPowerSeries.constantCoeff_comp_C)).2 θ h a 0
    (Ideal.span_mono (by simp) (mem_span_singleton.2 ha))
  obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 s2
  by_contra h
  refine w098751 d (a := s) (fun h' => w780076 w.2.2.1.isPrime ?_) h ⟨x, by linear_combination -e⟩
  have := map_dvd (constantCoeff.comp θ) h'
  rw [map_natCast] at this
  exact this.trans s1.dvd

theorem w767388.v005054 (d : U.w806956) {α : Type} {s : Set α} (hs : s.Finite) (𝓢 : α → (U.S →+* w413510 m W) → w413510 m W → Prop)
    (h : ∀ a ∈ s, w767388 U (𝓢 a)) (c : ∀ θ u, 𝓡 θ u → w161148 U θ → ∃ a ∈ s, 𝓢 a θ u) : w767388 U 𝓡 := by
  haveI := hs.fintype
  choose g V π y h1 h2 h3 using fun a : s => h a a.2
  refine ⟨∏ a, g a, v361912 V, RingHom.pi π, y, Finset.prod_induction _ (fun x => ¬ (p : U.S) ∣ x) (fun _ _ => w098751 d) (w780076 d)
    fun a _ => h1 a, ⟨RingHom.ext fun x => funext fun a => RingHom.congr_fun (h2 a).1 x, fun i => funext fun a => (h2 a).2 i⟩,
    fun θ u a b e => ?_⟩
  obtain ⟨i, hi, a⟩ := c θ u a b
  obtain ⟨θ', e1, e2⟩ := h3 ⟨i, hi⟩ θ u a b (isUnit_of_dvd_unit (map_dvd θ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) e)
  exact ⟨θ'.comp (Pi.evalRingHom (fun a => (V a).S) ⟨i, hi⟩), e1, e2⟩

theorem w767388.pull (w : w371044 p W) (d : U.w806956) {V : w798693 p W m} {π} (hm : w954675 U V π) {h : U.S} (h0 : ¬ (p : U.S) ∣ h)
    (w962180 : ∀ b, ¬ (p : V.S) ∣ b → ∃ a c, ¬ (p : U.S) ∣ a ∧ (p : V.S) ∣ π a - b * c) {𝓢} (g : w767388 V 𝓢)
    (c : ∀ θ u, 𝓡 θ u → IsUnit (θ h) → ∃ θ' : V.S →+* w413510 m W, θ'.comp π = θ ∧ 𝓢 θ' u) : w767388 U 𝓡 := by
  obtain ⟨b, V', π', y, h1, h2, h3⟩ := g
  obtain ⟨a, x, a0, e⟩ := w962180 b h1
  refine ⟨h * a, V', π'.comp π, y, w098751 d h0 a0, w927557 hm h2, fun θ u r X un => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at un
  obtain ⟨θ', rfl, r'⟩ := c θ u r un.1
  replace e := map_dvd θ' e
  rw [map_natCast, map_sub, map_mul] at e
  obtain ⟨w498497, rfl, e2⟩ := h3 θ' u r' ⟨by rw [← hm.1]; exact X.1, rfl, fun i => by rw [← hm.2]; exact X.2.2 i⟩
    (isUnit_of_mul_isUnit_left (w841299 (v758983 w.2.1).2 un.2 e))
  exact ⟨w498497, rfl, e2⟩

def w816339 (N : ℕ) (P : U.S[X]) (y : U.S) (n : ℕ) (θ : U.S →+* w413510 m W) (u : w413510 m W) : Prop :=
  P.eval₂ θ u = 0 ∧ ¬ (p : w413510 m W) ^ N ∣ P.derivative.eval₂ θ u ∧ (p : w413510 m W) ^ n ∣ u - θ y

variable (el : w760503) (ex : w870515) (e1 : w842124) (e2 : w914625) (w : w371044 p W) (d : U.w806956)

include e1 e2 w d in
theorem v929462 (N : ℕ) (P : U.S[X]) (y : U.S) : w767388 U (w816339 N P y N) := by
  by_cases h : ∃ θ u, w816339 N P y N θ u ∧ w161148 U θ
  swap
  · exact .v005054 d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) fun θ u a b => (h ⟨θ, u, a, b⟩).elim
  obtain ⟨w930615, u₀, ⟨a1, a2, a3⟩, w560602⟩ := h
  have w184345 : w590302 p (w413510 m W) := v758983 w.2.1
  have n1 : ¬ (p : U.S) ^ N ∣ P.derivative.eval y := fun e => a2 (by
    have a := map_dvd w930615 e
    have b := a3.trans (sub_dvd_eval_sub u₀ (w930615 y) (P.derivative.map w930615))
    rw [eval_map, eval_map, eval₂_hom] at b
    rw [map_pow, map_natCast] at a
    simpa using dvd_add a b)
  obtain ⟨a, c, hc, c0⟩ := w701490 ⟨N, n1⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = a + r + 1 := Nat.exists_eq_add_of_lt (not_le.1 fun e => n1 (hc ▸ (pow_dvd_pow _ e).mul_right c))
  obtain ⟨H, hH⟩ := binomExpansion (P.map C) (C y) (C ((p : U.S) ^ (a + r + 1)) * X)
  have T : ∀ (θ : U.S →+* w413510 m W) v, P.eval₂ θ (θ y + p ^ (a + r + 1) * v) = θ (P.eval y) +
      p ^ (a + (a + r + 1)) * (θ c * v + p * (C ((p : U.S) ^ r) * H * X ^ 2).eval₂ θ v) := fun θ v => by
    have := congrArg (eval₂ θ v) hH
    rw [derivative_map, eval_map, eval_map, eval_map, eval₂_hom, eval₂_hom, hc, ← comp, eval₂_comp] at this
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] at this ⊢
    simp only [map_mul, map_pow, map_natCast] at this ⊢
    linear_combination this
  generalize C ((p : U.S) ^ r) * H * X ^ 2 = Q at T
  obtain ⟨b, hb⟩ : (p : U.S) ^ (a + (a + r + 1)) ∣ P.eval y := w414361 (w560602.v609327 e2 w d) w184345.1 _ (by
    obtain ⟨v, e⟩ := a3
    rw [sub_eq_iff_eq_add'.1 e, T, add_eq_zero_iff_eq_neg] at a1
    rw [a1, dvd_neg]; exact dvd_mul_right _ _)
  obtain ⟨V, π, hm, un, -, -, hV⟩ := (e1 p W m U w).2.2.2.2.1 c
  obtain ⟨c', hc'⟩ := un.exists_right_inv
  obtain ⟨v₀, w573381⟩ := w968583 V.pad.2 (fun (v : Unit → V.S) _ => -c' * (π b + p * Q.eval₂ π (v ()))) fun k v v' z _ => by
    have := (w442892.1 (z ())).trans (sub_dvd_eval_sub _ _ (Q.map π))
    rw [eval_map, eval_map] at this
    rw [w442892, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact (mul_dvd_mul_left _ this).mul_left _
  refine ⟨c, V, π, π y + p ^ (a + r + 1) * v₀ (), c0, hm, ?_⟩
  rintro θ u ⟨w747348, -, v, e⟩ - un
  obtain ⟨θ', rfl, -⟩ := hV _ θ w184345.2 un
  refine ⟨θ', rfl, ?_⟩
  rw [sub_eq_iff_eq_add'.1 e] at w747348 ⊢
  rw [T, hb, map_mul, map_pow, map_natCast, ← mul_add, (w184345.1.pow _).left.mul_left_eq_zero_iff] at w747348
  have w583709 := congrArg θ' (congrFun w573381 ())
  have w462446 := congrArg θ' hc'
  simp only [map_mul, map_add, map_neg, map_natCast, map_pow, hom_eval₂, map_one, RingHom.comp_apply] at w747348 w583709 w462446 un ⊢
  obtain ⟨s, hs⟩ := sub_dvd_eval_sub (θ' (v₀ ())) v (Q.map (θ'.comp π))
  rw [eval_map, eval_map] at hs
  have w810668 : IsUnit (θ' (π c) + p * s) := w841299 w184345.2 un ⟨-s, by ring⟩
  rw [sub_eq_zero.1 (w810668.mul_right_eq_zero.1 (show _ * (θ' (v₀ ()) - v) = 0 by
    linear_combination -w747348 - p * hs - θ' (π c) * w583709 - (θ' (π b) + p * eval₂ (θ'.comp π) (θ' (v₀ ())) Q) * w462446))]

include el ex e1 e2 w d in
theorem v791119 (N n : ℕ) (ih : ∀ V : w798693 p W m, V.w806956 → ∀ P y, w767388 V (w816339 N P y (n + 1))) (P : U.S[X]) (y : U.S) :
    w767388 U (w816339 N P y n) := by
  have w184345 : w590302 p (w413510 m W) := v758983 w.2.1
  set Q := P.comp (C y + C ((p : U.S) ^ n) * X) with hQ
  have ev : ∀ (F : U.S[X]) (θ : U.S →+* w413510 m W) v, (F.comp (C y + C ((p : U.S) ^ n) * X)).eval₂ θ v =
      F.eval₂ θ (θ y + p ^ n * v) := fun F θ v => by
    rw [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_pow, map_natCast]
  by_cases w828684 : Q = 0
  · refine .v005054 d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) ?_
    rintro θ u ⟨-, a, v, e⟩ -
    have := congrArg (fun F => (derivative F).eval₂ θ v) w828684
    simp only [hQ, derivative_comp, derivative_add, derivative_C, derivative_C_mul_X, zero_add, eval₂_mul, eval₂_C, ev,
      derivative_zero, eval₂_zero] at this
    rw [map_pow, map_natCast, (w184345.1.pow _).left.mul_left_eq_zero_iff, ← sub_eq_iff_eq_add'.1 e] at this
    exact (a (this ▸ dvd_zero _)).elim
  obtain ⟨a, Q₁, h1, h2⟩ := w701490 (π := C (p : U.S)) (x := Q) ((w837645 U.pad (leadingCoeff_ne_zero.2 w828684)).imp fun k h e =>
    h (by rw [← C_pow, C_dvd_iff_dvd_coeff] at e; exact e _))
  obtain ⟨k, _, _, _, q, hq⟩ := v163401 w
  haveI := Fact.mk w.1
  haveI := (e1 p W m U w).1
  haveI : IsDomain (w413510 m k) := NoZeroDivisors.to_isDomain _
  have ρ := hq.w488423 (m := m)
  have w413276 : Q₁.map (w246276 p _) ≠ 0 := fun e => h2 ((C_dvd_iff_dvd_coeff _ _).2 fun i => (w522315.2 _).1 (by
    rw [← coeff_map, e, coeff_zero]))
  refine .v005054 d (s := {I : Ideal (U.S ⧸ w584435 p U.S)[X] | (I.IsPrime ∧ Q₁.map (w246276 p _) ∈ I ∧ ∀ c, C c ∈ I → c = 0) ∧ ∃ G ∈ I, derivative G ∉ I})
    ((w131825 w413276).subset fun I h => h.1) (fun I θ u => w816339 N P y n θ u ∧ ∃ (v : _) (g : U.S ⧸ w584435 p U.S →+* w413510 m k), u = θ y + p ^ n * v ∧
      g.comp (w246276 p _) = (MvPowerSeries.map q).comp θ ∧ ∀ r ∈ I, r.eval₂ g (MvPowerSeries.map q v) = 0) ?_ fun θ u r X => ?_
  · rintro I ⟨⟨_, -, w399631⟩, G, w514551, w532452⟩
    obtain ⟨T, _, _, f, x, s, f1, s0, f2, w207706⟩ := w426472 w399631 w514551 w532452
    obtain ⟨B, _, i, t, w747348, w583709, w462446, w810668⟩ := ex p _ T f U.pad.1 f1
    have ht : w583508 p t := ⟨w583709, fun x => by rw [← RingHom.mem_ker, w462446, mem_span_singleton]⟩
    have w368920 : w377851 p i := (w309792 w522315 ht).2 ⟨f, f1, w810668.symm⟩
    obtain ⟨x, rfl⟩ := w583709 x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine .pull w d (V := ext U i w747348 w368920) (π := i) ⟨rfl, fun _ => rfl⟩ (mt (w522315.2 s).2 s0) (fun (b : B) w277002 => ?_)
      (ih _ (show (w584435 p B).IsPrime from w462446 ▸ RingHom.ker_isPrime t) (P.map i) (i y + (p : B) ^ n * x)) ?_
    · obtain ⟨a, a0, c, e⟩ := f2 _ (mt (ht.2 b).1 w277002)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, rfl⟩ := w583709 c
      exact ⟨a, c, mt (w522315.2 a).2 a0, ht.eq.1 ((RingHom.congr_fun w810668 a).trans (e.trans (map_mul t _ _).symm))⟩
    · rintro θ _ ⟨⟨r1, r2, -⟩, v, g, rfl, g1, g2⟩ un
      obtain ⟨g', rfl, w969539⟩ := w207706 _ g _ ((RingHom.congr_fun g1 s).symm ▸ un.map (MvPowerSeries.map q) :) g2
      obtain ⟨θ', t1, rfl⟩ := w083187 el w.1 w747348 w368920 w184345.2 ρ θ (g'.comp t) (by rw [RingHom.comp_assoc, w810668]; exact g1)
      refine ⟨θ', rfl, (eval₂_map i θ' _).trans r1, fun e => r2 ?_, ?_⟩
      · rw [← eval₂_map, ← derivative_map]; exact e
      · show _ ∣ θ' (i y) + _ - θ' (i y + (p : B) ^ n * x)
        rw [map_add, map_mul, map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub, pow_succ]
        exact mul_dvd_mul_left _ (ρ.eq.1 (w969539.symm.trans (RingHom.congr_fun t1 x).symm))
  · obtain ⟨v, e⟩ := r.2.2
    rw [sub_eq_iff_eq_add'] at e
    obtain ⟨g, g1⟩ := (w522315 (p := p)).v236714 ((MvPowerSeries.map q).comp θ) ρ.v665726
    have z : (Q₁.map (w246276 p _)).eval₂ g (MvPowerSeries.map q v) = 0 := by
      have := r.1
      rw [e, ← ev, ← hQ, h1, eval₂_mul, eval₂_pow, eval₂_C, map_natCast, (w184345.1.pow _).left.mul_left_eq_zero_iff] at this
      rw [eval₂_map, g1, ← hom_eval₂, this, map_zero]
    refine ⟨RingHom.ker (eval₂RingHom g (MvPowerSeries.map q v)), ⟨⟨RingHom.ker_isPrime _, z, fun c h => ?_⟩, ?_⟩,
      r, v, g, e, g1, fun _ h => h⟩
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (w522315.2 c).2 (X.v609327 e2 w d c ((ρ.2 _).1 ((RingHom.congr_fun g1 c).symm.trans ((eval₂_C g (MvPowerSeries.map q v)).symm.trans h))))
    · obtain ⟨f, f1, f2⟩ := (w309792 hq.w455305 w522315).1 U.w368920
      have w207706 : ∀ x, g (f (MvPolynomial.map q x)) = MvPowerSeries.map q (θ (MvPolynomial.eval₂Hom U.j U.t x)) := fun x =>
        (congrArg g (RingHom.congr_fun f2 x)).trans (RingHom.congr_fun g1 _)
      obtain ⟨P₀, P0, hP⟩ := w435807 f1 g _ w413276 z
      obtain ⟨G, w979360, G2⟩ := w842682 (p := p) (MvPowerSeries.pderiv (R := k)) (fun i => g (f (.X i))) (fun i j => by
        rw [← MvPolynomial.map_X q, w207706, MvPolynomial.eval₂Hom_X', X.2.2, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
          map_add, MvPowerSeries.pderiv_C, zero_add, MvPowerSeries.pderiv_X, Pi.single_apply]
        simp only [eq_comm]) _ (g.comp f) (fun c => by
        obtain ⟨c, rfl⟩ := hq.1 c
        rw [RingHom.comp_apply, ← MvPolynomial.map_C q, w207706, MvPolynomial.eval₂Hom_C,
          show θ (U.j c) = MvPowerSeries.C c from RingHom.congr_fun X.1 c, MvPowerSeries.map_C]; rfl) (fun _ => rfl) P0 hP
      exact ⟨G.map f, (eval₂_map f g _).trans w979360, fun h => G2 (by rw [← eval₂_map, ← derivative_map]; exact h)⟩

include el ex e1 e2 in
theorem w500014 : w485410 := fun p W _ m U w d P P0 => by
  have w184345 : w590302 p (w413510 m W) := v758983 w.2.1
  have all : ∀ N j n, n + j = N → ∀ V : w798693 p W m, V.w806956 → ∀ P y, w767388 V (w816339 N P y n) := fun N j => by
    induction j with
    | zero => rintro n rfl V d; exact v929462 e1 e2 w d n
    | succ j ih => exact fun n e V d => v791119 el ex e1 e2 w d N n (ih (n + 1) (by omega))
  haveI := v202846 U.pad d
  haveI := v202846 w.2.1 w.2.2.1.isPrime
  haveI : IsDomain (w413510 m W) := NoZeroDivisors.to_isDomain _
  haveI := (e1 p W m U w).1
  haveI : CharZero U.S := charZero_of_inj_zero fun n hn => by_contra fun n0 => by
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p, Nat.cast_mul, Nat.cast_pow, (U.pad.1.pow _).left.mul_left_eq_zero_iff] at hn
    have := (Nat.coprime_ordCompl w.1 n0).cast (R := U.S)
    rw [hn, isCoprime_zero_right] at this
    exact w780076 d this.dvd
  obtain ⟨h, V, π, y, a, b, c⟩ : w767388 U fun θ u => P.eval₂ θ u = 0 := by
    refine .v005054 d (w131825 P0) (fun I θ u => ∀ r ∈ I, r.eval₂ θ u = 0) ?_ fun θ u r X =>
      ⟨RingHom.ker (eval₂RingHom θ u), ⟨RingHom.ker_isPrime _, r, fun c h => v750018 U.pad.2 fun k => w442892.2
        (w414361 (X.v609327 e2 w d) w184345.1 k (by rw [(eval₂_C θ u).symm.trans h]; exact dvd_zero _))⟩, fun _ h => h⟩
    rintro I ⟨_, w674330, w399631⟩
    obtain ⟨G, g1, g2⟩ := w892642 w399631 P0 w674330
    obtain ⟨c, c0, b, e⟩ := w244899 P0 w674330 (mt Ideal.Quotient.eq_zero_iff_mem.1 g2)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq] at e
    obtain ⟨N, hN⟩ := w837645 U.pad c0
    refine .v005054 d (Set.finite_singleton ()) (fun _ => w816339 N G 0 0) (fun _ _ => all N N 0 (zero_add N) U d G 0) fun θ u r X =>
      ⟨(), rfl, r G g1, fun h => hN (w414361 (X.v609327 e2 w d) w184345.1 N ?_), by simp⟩
    have := r _ e
    rw [eval₂_sub, eval₂_C, eval₂_mul, sub_eq_zero] at this
    exact this ▸ h.mul_right _
  refine ⟨h, V, π, y, a, b, fun z _ un θ u e r => ?_⟩
  obtain rfl := e.2.1
  exact c θ u r e (MvPowerSeries.isUnit_iff_constantCoeff.2 un)

end w581521.w556393.w442963
