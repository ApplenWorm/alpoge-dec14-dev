import P.M54323

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.T
open Matrix w581521.w380013 w581521.w380013.w559729 w990750 K A MvPowerSeries Filter Topology
open w692049 (w042895)

theorem w220534 {R : Type} [CommRing R] (φ : R →+* PowerSeries ℂ) {a : R} (h : IsIntegral ℤ a) : φ a = .C (φ a).constantCoeff := by
  obtain ⟨r, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ (φ a) (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible
    (h.map_of_comp_eq (Int.castRingHom ℂ) φ (RingHom.ext_int _ _))))
  rw [← e]; exact congrArg _ (PowerSeries.constantCoeff_C r).symm
theorem w128290 {s : w681938} {m : ℕ} {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] {t : Fin m → R} {B t' B'}
    {ψ : R →+* PowerSeries A} {Z} (G : w161820 s.H s.μ A) (τ : A →+* A') (ι : R' →+* R)
    (e : ∀ i, ι (t' i) = t i ∧ ∀ c, ι (B' i c) = B i c) (h : w897359 s t B ψ Z) :
    w897359 s t' B' ((PowerSeries.map τ).comp (ψ.comp ι)) (τ ∘ Z) := by
  obtain ⟨Y, a, b, c⟩ := h
  have d : ∀ f : PowerSeries A, (f.map τ).derivativeFun = f.derivativeFun.map τ := fun f => PowerSeries.ext fun i =>
    (PowerSeries.coeff_derivative _ i).trans ((congrArg τ (PowerSeries.coeff_derivative f i)).trans (by simp)).symm
  have b := w384863 b (PowerSeries.map τ)
  have c := congrArg (Matrix.map · (PowerSeries.map τ)) c
  rw [Matrix.map_mul, (G.map PowerSeries.C).w477719] at b
  simp only [Matrix.map_mul, ← w600122] at c
  refine ⟨Y.map (PowerSeries.map τ), (congrArg τ.mapMatrix a).trans (map_one _), ?_, (Matrix.ext fun _ _ => d _).trans (c.trans ?_)⟩
  · convert b using 3; funext i; simp
  · congr 2; funext i; simp [d, e]

section
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {Λ : w476069.v574918 e.l} {P U : w300491 e} {Δ : v930162 Λ P} {ρ : ℝ}
  {ev w521630 : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : w427199 e.s.N ℂ}
theorem w921476 (h3 : 3 < p) (o : Δ.w662836 ρ U ev g) {t : e.w.V} (t0 : t ≠ 0) (w247127 : ∀ x, w521630 (.C x) = e.ι x) (w187560 : ∀ i, t ∣ w521630 (X i) - ev (X i)) :
    v974137 (Ideal.span {t}) ev w521630 := fun G => by
  obtain ⟨π, c, -, d⟩ := w382937 (e := e.toLoc) p fun i => ev (X i)
  obtain ⟨k, hk⟩ := v447657 (s := π) (c.elim (fun u => by rw [u]; exact (w820050 h3).v269580) fun ⟨i, u⟩ => by
    rw [u]; exact (o.2.2.1 i).trans_lt o.2.2.2.1) t0
  let q := Ideal.Quotient.mk (Ideal.span {t})
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun (w442963.v849161 (f := q.comp ev) (g := q.comp w521630) (I := (Ideal.span {π}).map q)
    (w971575 (J := ⊥) (k := k) inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (hk.trans Ideal.mk_ker.ge)))
    (fun i => Ideal.mem_map_of_mem q (Ideal.mem_span_singleton.2 (d i))) (fun x => congrArg q ((o.2.1 x).trans (w247127 x).symm)) fun i =>
    (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (w187560 i))).symm) G).symm
theorem w457959.on (E : w457959 e) (N : w027302 e.toLoc Δ.a (v157470 Δ.c) Δ.F Δ.k⁻¹) (r1 : (p : ℝ)⁻¹ ≤ ρ) (o : Δ.w662836 ρ U ev g) {Y Z}
    (y : w568236 e.H Δ.a (Ideal.span {(p : e.w.V)}) ev w521630 Y) (t : ad e.H.L _ Z ^ 3 = 0) (fl : w925180 e.H e.μ (ex e.H (-Z) * 1 * Y⁻¹)) :
    (∃ Q, v010796 U g (w340883 e Z) Q) ∧ ∀ Q, v010796 U g (w340883 e Z) Q → Δ.w662836 ρ Q w521630 (g * w321856 e Y⁻¹) := by
  obtain ⟨r, v1, v2, v3, w490815, w269817⟩ := o
  have w := E.w644784.2 p e.toLoc
  have w075445 : w231902 e.H ⊤ Δ.k := ⟨Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Y', y', -⟩ := ((E.K ⊤).ty _ _ _ (v014755 w269817.1) _ _ _ (ev.comp Δ.F) (w521630.comp Δ.F) E.w165243 fun f => y.1 _).1
  have q := N _ _ _ _ _ Y Y' E.w165243 y.1 y y'
  rw [w769529 (w433939 w075445), w769529 (w433939 w075445)] at q
  replace q := congrArg (·⁻¹) q
  simp only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (w433939 (w179757 w075445 _))] at q
  have ay := w990750.T.v905798 E.v (E.K Λ) Δ.ok.1 ⟨p, w820050 E.v371353, y⟩
  obtain ⟨_, w320304, w145921⟩ := E.G
  have gi := mul_mem w490815 ((E.v905798 e.ι (E.v905798 e.ι (w320304.w305471 (map_natCast e.ι _ ▸ w145921.map e.ι) ay.1 ay.2)).2.1).2.2 e.w.V.subtype)
  have pf := w323419 (x := e.ι) (x' := w521630.comp MvPowerSeries.C) w.2.2.2.1 w.2.2.2.2.1.2 E.v fun x => by rw [← v1]; exact y.1 _
  rw [mul_one] at fl
  refine (E.mk' t (E.v905798 (e.K.subtype.comp e.W.subtype) w490815).1.1.1 (w179757 w075445 ev) (w384863 Δ.iso.2.1 _) w269817 y' (by
    rw [mul_assoc, q, ← mul_assoc]; exact w318516 fl (w384863 Δ.iso.2.1 _))).imp_right fun m Q s =>
    ⟨w436521 E.v371353 r s.1.1, DFunLike.congr_fun pf, fun j => ?_, v3, gi, ?_⟩
  · rw [← sub_add_cancel (w521630 _) (ev (X j))]
    exact (e.v.w173738 _ _).trans (max_le ((v456779.1 (Ideal.mem_span_singleton.1 (y.1 _))).trans (v176317.trans_le r1)) (v2 j))
  · have := m Q s
    rwa [q, map_mul, ← mul_assoc] at this

theorem w825155 (w432474 : w195365) (w945699 : w007593) (s : Top.w976102 D) {M : ℕ} (L : w692049.v080436 p M) (w165243 : w590302 p e.w.V) {w : ℂ → w295602 D.n ℝ} {i}
    (w464246 : ∀ f ∈ D.w414667, AnalyticAt ℂ (fun ζ => f (w ζ)) 0) (w733626 : ∀ᶠ ζ in 𝓝 0, w ζ ∈ D.X) (z0 : C.θ 3 (w 0) i ≠ 0)
    {ρ : _ → PowerSeries e.w.V} (w786356 : ∀ j, w169058 (fun ζ => w810138.F.v343061 (C.θ 3) i (w ζ) j) ((ρ j).map e.w.V.subtype))
    {y : (PowerSeries e.w.V →ₐ[e.w.V] e.w.V) → _} (w093081 : ∀ ev, w933418.w151962 e.w C i (y ev) ∧ ∀ j, (ev (ρ j) : ℂ) = C.θ 3 (y ev) j / C.θ 3 (y ev) i)
    (val : ∀ n f, w042895 C e.v M n f → ∃ S : PowerSeries e.w.V, f (w 0) / C.θ 3 (w 0) i ^ n = S.constantCoeff ∧
      ∀ ev, f (y ev) / C.θ 3 (y ev) i ^ n = ev S) {n φ} (w357546 : w042895 C e.v M n φ) {S} (hS : ∀ ev, φ (y ev) / C.θ 3 (y ev) i ^ n = ev S) :
    w169058 (fun ζ => φ (w ζ) / C.θ 3 (w ζ) i ^ n) (S.map e.w.V.subtype) := by
  have bs := (C.base 3 three_pos dvd_rfl).1
  have nz := w733626.and ((w464246 _ (bs.w499379 i)).continuousAt.eventually_ne z0)
  obtain ⟨κ, wt⟩ := bs.full
  have w086941 := (w432474 D C p e.v κ M wt L.1 L.2.1).1
  obtain ⟨m, G, w327731, hG⟩ := w945699 D C κ M n φ i s wt L.1 L.2.1 ((w086941 n φ).1 w357546) _ w733626.self_of_nhds z0
  have : ∀ b, ∃ T, w169058 (fun ζ => G b (w ζ) / C.θ 3 (w ζ) i ^ (n + m)) T ∧
      (T, fun ev => G b (y ev) / C.θ 3 (y ev) i ^ (n + m)) ∈ w175482 e.w.V := fun b => by
    obtain ⟨w357546, R, r1, r2⟩ := hG b
    obtain ⟨β, w277002, w605472⟩ := (w086941 _ _).2 w357546
    obtain ⟨T, h0, hT⟩ := val _ _ w605472
    have q : ∀ {y} {v : ℂ}, (β • G b) y / C.θ 3 y i ^ (n + m) = v → β⁻¹ * v = G b y / C.θ 3 y i ^ (n + m) := fun v => by
      rw [← v, Pi.smul_apply, smul_eq_mul, mul_div_assoc, inv_mul_cancel_left₀ w277002]
    have mm := (w175482 _).smul_mem (w757262 T) β⁻¹
    rw [Prod.smul_mk, show β⁻¹ • (fun ev => _) = _ from funext fun ev => q (hT ev)] at mm
    have w093127 := fun j => w757262 (ρ j)
    simp only [(w093081 _).2] at w093127
    exact ⟨_, w634571 w786356 ((w464246 _ w357546.1).div ((w464246 _ (bs.w499379 _)).pow _) (pow_ne_zero _ z0)) (nz.mono fun ζ v => r1 _ v.1 v.2) r2
      (w170662 w165243 (rel _ (r := fun ev => w810138.F.v343061 (C.θ 3) i (y ev)) w093127 mm R) fun ev => r1 _ (w093081 ev).1.1 (w093081 ev).1.2.1) (q h0), mm⟩
  choose T t1 t2 using this
  have q : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → G true y / C.θ 3 y i ^ (n + m) - G false y / C.θ 3 y i ^ (n + m) = φ y / C.θ 3 y i ^ n :=
    fun y v z => by rw [← sub_div, ← w327731 y v, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ z)]
  have z := sub_mem (sub_mem (t2 true) (t2 false)) (w757262 S)
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk] at z
  rw [← sub_eq_zero.1 (w170662 w165243 z fun ev => sub_eq_zero.2 ((q _ (w093081 ev).1.1 (w093081 ev).1.2.1).trans (hS ev)))]
  exact w286196 (w611102.sub_mem (x := (T true, _)) (y := (T false, _)) (t1 true) (t1 false)) (nz.mono fun ζ v => q _ v.1 v.2)
end
variable (ty : w090124) (nat : w670887) (w656176 : w366161) (fb : w920562) (w109143 : w476069.w781405) (w644784 : w460388) (red : w380013.w883958)
include ty nat w656176 fb w109143 w644784 red
theorem w710985 (lx : w314186) (w120220 : w711959) : w604659 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w420966 ty nat w656176 fb w109143 w644784 red lx D C g s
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

theorem v132757 (lx : w314186) : w294052 := fun D C g s => (w420966 ty nat w656176 fb w109143 w644784 red lx D C g s).imp fun _ H => ⟨H.1, by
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

theorem v532100 : w683553 := fun _ _ _ lx w432474 w945699 w068744 w673130 w547500 _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := w420966 ty nat w656176 fb w109143 w644784 red lx D C g s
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
