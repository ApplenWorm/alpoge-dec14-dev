import P.M92596
import P.M43835

set_option autoImplicit false
noncomputable section
namespace w581521.w323815.N
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.w380013.A w581521.w380013.w990750 w581521.w397618
open w933418 (v921748 w289150 w940399 v159054 v083616 w277309 v209447)
open v169275 (w387077 w943200 w082618)
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : v568754 C p} {d : ℕ} {a : w289150 e.v C e.s 3} {α : w427199 D.n ℚ}
  {x : a.R →+* e.v.V} {y y' : w295602 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {u : ℕ → w427199 D.n ℤ}

theorem w081781 (m : a ∈ e.𝒜 3) (o : a.w662836 x y E) (h : C.w180751 e.σ y y' u) : ∃ E', a.w662836 (e.σ'.comp x) y' E' := by
  obtain ⟨-, X, s, -, q⟩ := (C.ex 3 _ three_pos dvd_rfl (e.w883369.fix _ (.inl e.w007366.1)).1).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨i, f, co, -⟩ := e.F.fn 3 a m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  exact w986271 co m X (s := s * e.σ (C.θ 3 y i)) fun l => by
    rw [q, RingHom.comp_apply, e.w007366.2, t, mul_assoc, ← map_mul, mul_div_cancel₀ _ n]; rfl
theorem w806980 {δ₀} (c : d.Coprime p) (h : w940399 D D d δ₀) (fx : v159054 δ₀ e.c = e.c) (hd : w940399 D D p e.δ) (w502884 : ∀ k, e.E₀ * v083616 δ₀ = w321856 e k * e.E₀ →
    ∃ g, (p : ℂ) • (e.E₀ * v083616 e.δ) = w321856 e (w237790 p e.H e.μ _ * g) * e.E₀) : ∃ E' G, e.a₀.w662836 (e.σ'.comp e.x₀) e.c E' ∧
      (p : ℂ) • (E' * v083616 e.δ) = w321856 e G * e.E₀ ∧ IsRegular G.det ∧ ∃ g, G = w237790 p e.H e.μ _ * g := by
  obtain ⟨m, o⟩ := e.w060248
  obtain ⟨u, mk⟩ := (e.w883369.fix _ (.inl e.w007366.1)).2
  obtain ⟨E', o'⟩ := w081781 m o mk
  obtain ⟨k, E₁, o₁, q₁⟩ := w787023 m c h (fx.symm ▸ o)
  obtain ⟨g, q⟩ := w502884 k (v584265 m (fx ▸ o₁) o ▸ q₁)
  obtain ⟨k', t⟩ := w787023 m c (w089934 h.1) ((w221738 e.c).symm ▸ o')
  have f := (v522024.v905798 ⟨d, 1, c, w089934 h.1, t⟩ m).2
  obtain ⟨E₂, o₂, q₂⟩ := t
  rw [w221738] at o₂
  rw [w501138, Matrix.mul_one] at q₂
  have z : (p : ℂ) • (E₂ * v083616 e.δ) = w321856 e (k' * (w237790 p e.H e.μ _ * g)) * e.E₀ := by
    rw [q₂, Matrix.mul_assoc, ← Matrix.mul_smul, q, ← Matrix.mul_assoc, ← map_mul]
  refine ⟨E₂, _, o₂, z, .of_ne_zero fun n => ?_, _, by
    rw [← mul_assoc, (e.K.w113447 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).w169585 f, mul_assoc]⟩
  obtain ⟨w, w579066, w247127⟩ := exists_vecMul_eq_zero_iff.2 ((e.v.V.subtype.map_det _).symm.trans ((congrArg _ n).trans (map_zero _)))
  have := congrArg (of (fun _ : Fin e.s.N => w) * · * v083616 e.δ⁻¹) z
  simp only [← Matrix.mul_assoc _ _ e.E₀, show of (fun _ => w) * w321856 e _ = 0 from Matrix.ext fun _ => congrFun w247127, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, w233892 hd, Matrix.mul_one, smul_eq_zero, Nat.cast_eq_zero, hd.1.ne', false_or] at this
  exact w579066 (funext fun i => congrFun₂ (w458016 o₂ (this.trans (Matrix.zero_mul _).symm)) i i)
theorem w104104 (w059429 : w943397) (hd : w940399 D D p e.δ) (fx : v159054 e.δ e.c = e.c) (w737203 : e.a₀.w662836 (e.σ'.comp e.x₀) e.c E')
    (q₀ : (p : ℂ) • (E' * v083616 e.δ) = w321856 e e.G₀ * e.E₀) : w934137 D e.δ ∧ ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → w940399 D D d α → w930534 a x α k →
      ∃ α' β, w940399 D D d α' ∧ β * α = α' * e.δ ∧ w934137 D β ∧ w915899 a β x k (v159054 α e.c) := by
  obtain ⟨u, mk⟩ := (e.w883369.fix _ (.inl e.w007366.1)).2
  refine (w059429 D C p _ _ _ _ _ _ _ u Fact.out e.K.hp.2 e.w883369 hd e.w007366.1 fx mk).imp_right fun t a m x d α k c h w => ?_
  obtain ⟨α', β, u', a1, a2, a3, w560602, w531508, w142267⟩ := t d α c h
  have r := w433939 (v522024.v905798 ⟨d, α, c, h, w⟩ m).1
  obtain ⟨E, o, q⟩ := w
  obtain ⟨F, o'⟩ := w081781 m o a2
  have s := e.F.sg _ _ (.inl e.w007366.1) e.w007366.2 _ e.w060248.1 a m d α α' _ _ _ _ _ _ _ _ _ _ _ h e.w060248.2 o mk a2 a3 w737203 o' q
  refine ⟨α', β, a1, w560602, w142267, w531508, E, F, o, by rwa [← w354353, w560602, w354353, fx], ?_⟩
  rw [← Matrix.mul_one E, ← mul_one (v083616 β), ← w233892 h, ← Matrix.mul_assoc E, q, ← Matrix.mul_assoc (w321856 e _), ← Matrix.mul_assoc (w321856 e _),
    ← map_mul, nonsing_inv_mul_cancel_right _ _ r, map_mul, Matrix.mul_assoc _ _ e.E₀, ← q₀, ← mul_assoc, ← w728465, w560602, w728465,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ E',
    show w321856 e (k.map e.σ') = (w321856 e k).map e.σ from Matrix.ext fun _ _ => e.w007366.2 _]
theorem w841412 {i f} (co : v209447 a i f) (o : a.w662836 x y E) {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : IsUnit (x (MvPolynomial.aeval f h))) :
    w933418.w265173 e.v C (h.map (Int.castRingHom _)) y := ⟨i, (co _ _ _ o).1, by
  have : (e.v.V.subtype.comp x).comp (MvPolynomial.aeval f).toRingHom = (MvPolynomial.aeval (R := e.v.V)
      fun j => C.θ 3 y j / C.θ 3 y i).toRingHom.comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => by simp [(co _ _ _ o).2]
  exact (congrArg _ (DFunLike.congr_fun this h)).symm.trans ((e.v.V.valuation_eq_one_iff _).1 n)⟩
theorem w054207 {V : ValuationSubring ℂ} {κ : Type} {F G : MvPowerSeries κ ℂ} (h : w387077 V F) (h' : w387077 V G) : w387077 V (F * G) := fun a => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (h _) (h' _)
theorem w733864 (w034652 : w508836) {T : w534253} {o : w057085 T D} {m : T.w558391} {ε : m.κ ≃ Fin (C.r 3)} {δ : T.G} (hδ : e.δ = o.mat δ) (is : Is o 1 C 3 m)
    (inj : ∀ x, (m.w300491 e.v.V x → ∃ I τ, w082618 m e.v.V x I τ) ∧ ∀ I τ, w082618 m e.v.V x I τ → ∀ a : m.A e.v.V ⊤, w387077 e.v.V (τ a.1))
    (w159904 : ∀ x, w933418.w605271 e.v C (o.pr x) → ∃ t : ℂˣ, m.w300491 e.v.V (t • x)) (w145165 : w572068.w348785 e.v C o m δ)
    (w236842 : ∀ y, m.w300491 e.v.V y → ∃ s : ℂˣ, m.w300491 e.v.V (s • δ • y)) (w845128 : a ∈ e.𝒜 3) {i f} (co : v209447 a i f)
    (exp : ∀ x y E I τ, a.w662836 x (o.pr y) E → w082618 m e.v.V y I τ → ∃ Θ : a.R →+* v169275.v071449 T ℂ, (∀ r, w387077 e.v.V (Θ r) ∧
      MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (ε.symm l)) = Θ (f l) * τ (m.z (ε.symm j)))
    {B : Type} [CommRing B] {ι : a.R →+* B} {w662836 g} (w130284 : w933418.w296146 a ι w662836 g o m ε.symm f) : w335949 a ι w662836 g i f :=
    fun s φ x y E γ c s1 l n s2 h q => by
  have X := (w238020 h).choose_spec.1
  obtain ⟨y, rfl, pt⟩ : ∃ z, o.pr z = y ∧ m.w300491 e.v.V z := by
    obtain ⟨z, rfl⟩ := o.im.1.ge X
    exact (w159904 z (w238020 h)).elim fun t u => ⟨_, ((o.im.2 _ _).2 ⟨t, rfl⟩).symm, u⟩
  obtain ⟨I, τ, w219048⟩ := (inj y).1 pt
  obtain ⟨Θ, t1, t2⟩ := exp x y E I τ h w219048
  obtain ⟨g', hg⟩ := (o.inj.2 _).2 ⟨1, w316940 c⟩
  have w894435 : g'⁻¹ ∈ m.Γ := inv_mem ((is.w499190 g').2 ⟨γ, c, (one_mul _).trans (hg.trans (mul_one _).symm)⟩)
  have w733844 : ∀ j, T.ρ g'⁻¹ (m.z j) = m.z j := fun j => (m.full _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ w894435
  have ev : ∀ (g : T.G) y f, T.ev (g • y) f = T.ev y (T.ρ g⁻¹ f) := fun g y f => by
    rw [← T.w231077 g (T.ρ g⁻¹ f), ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have w187845 : ∀ c, T.ρ g'⁻¹ (m.v454453 c) = m.v454453 c := fun c => by simp only [w534253.w558391.v454453, Finsupp.prod, map_prod, map_pow, w733844]
  have w189535 : m.w300491 e.v.V (g' • y) := by simpa only [w534253.w558391.w300491, ev, w733844, w187845] using pt
  have f1 : f i = 1 := (den w845128).eq e.pad.1 w951349 v180813 fun x ⟨_, _, _, _, _, _, u, _⟩ => Subtype.ext (((co _ _ _ u).2 i).trans
    ((div_self (co _ _ _ u).1.2.1).trans (by simp)))
  have s1' : ∀ r, s (ι r) = r := DFunLike.congr_fun s1
  have k := w130284 _ y (δ * g') I τ (Θ.comp s) (by rwa [map_mul, hg, ← hδ]) w219048 (fun r => (t1 _).2) (by
    simpa only [RingHom.comp_apply, s1'] using t2) i
  have w456038 : ∀ j, τ (T.ρ (δ * g')⁻¹ (m.z j)) = Θ (φ (f (ε j))) * τ (T.ρ (δ * g')⁻¹ (m.z (ε.symm i))) := fun j =>
    mul_left_cancel₀ (a := Θ (s (g i))) (fun z => n (Subtype.ext ((t1 _).2.symm.trans (z ▸ map_zero _)))) (by
      simpa only [RingHom.comp_apply, ε.symm_apply_apply, ← mul_assoc, ← map_mul, ← s2] using k (ε j))
  have w475049 : ∀ j, τ (m.z j) = Θ (f (ε j)) * τ (m.z (ε.symm i)) := fun j => by simpa [f1] using t2 i (ε j)
  have un : ∀ (g : T.G) {F : m.κ → _} {w}, (∀ j, τ (T.ρ g⁻¹ (m.z j)) = F j * w) → IsUnit w := fun g F w r => by
    obtain ⟨J, u, -⟩ := m.w729444 (g • y)
    rw [map_mul, ev, ← w219048.2.2.1, r, map_mul] at u
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (right_ne_zero_of_mul (left_ne_zero_of_mul u)).isUnit
  obtain ⟨w, hw⟩ := un _ w456038
  obtain ⟨t, ht⟩ := w236842 _ w189535
  rw [hδ]
  refine w034652 D C p _ _ _ X γ c ?_
  rw [← w149260, ← hg, ← o.eqv]
  refine w145165.w966871 1 (T.ρ δ⁻¹) _ I (τ.comp (T.ρ g'⁻¹)) (fun x f => by rw [one_smul, ev]) ⟨w189535, ?_, fun f => (w219048.2.2.1 _).trans (ev _ _ _).symm,
    fun b => by rw [ev, w733844]; exact (congrArg τ (w733844 _)).trans (w219048.2.2.2 b)⟩ ⟨τ (m.z (ε.symm i)) ^ p * w⁻¹.1, t,
    ((un 1 (by simpa using w475049)).pow p).mul w⁻¹.isUnit, ht, fun j a => ?_⟩
  · simpa only [v169275.v674267, ev, map_mul, w733844, w187845, m.w353905 I _ w894435] using w219048.2.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (l (f (ε j)))
  have : τ (m.z (ε.symm i)) ^ p * w⁻¹.1 * τ (T.ρ g'⁻¹ (T.ρ δ⁻¹ (m.z j))) - τ (T.ρ g'⁻¹ (m.z j)) ^ p =
      MvPowerSeries.C (p : ℂ) * (τ (m.z (ε.symm i) ^ p) * Θ r) := by
    rw [← AlgEquiv.mul_apply, ← map_mul T.ρ, ← _root_.mul_inv_rev, w456038, ← hw, w733844, w475049 j, eq_add_of_sub_eq hr, map_add, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    linear_combination τ (m.z (ε.symm i)) ^ p * (p * Θ r + Θ (f (ε j)) ^ p) * w.inv_mul
  refine (congrArg (fun F => e.v.V.valuation (MvPowerSeries.coeff a F)) this).trans_lt ?_
  rw [MvPowerSeries.coeff_C_mul, map_mul]
  exact (mul_le_of_le_one_right' ((e.v.V.valuation_le_one_iff _).2 (w054207 ((inj y).2 I τ w219048
    ⟨_, pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) p⟩) (t1 r).1 a))).trans_lt e.v.lt

theorem w324527 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w225675 : w568236.w820100) (sec : w568236.w283504) (inj : v169275.w256031) (w509494 : w691218) (w978243 : w804930) (w503544 : w837439)
    (w034652 : w508836) (w059429 : w943397) (w902666 : w715576) (ind : w226838) (w159904 : w399838.M.w363655 ℱ S) (w502884 : w399838.M.w836032 ℱ) : w399838.M.w364640 (w399838.w733626 ℱ) S := by
  intro D 𝔱 T o m x R w007793 z₀ _ ε _ s l H μ N K 𝒢 sh w942729 p hp n₀ v r m₀ δ g 𝒜 F
  have b := w007793.2.1
  have is := z₀.is
  let w662687 : w681938 := ⟨s, l, H, μ, sh.2.1, sh.1.symm, sh.2.2⟩
  obtain ⟨d, δ₀, dl, h₀, f₀, w502884⟩ := w502884 D _ 𝔱 R w007793
  replace w159904 := (w159904 D _ 3 T o m R z₀).2
  rw [sh.1] at w942729
  obtain ⟨c, cl, -, inc⟩ := w788365 w983202 _ _ H sh.2.1 R w007793.1.1 w942729
  have k := v457408 w568236.v685860 w568236.v284890 w568236.w656176
  have mor := w568236.w729893
  have can := w568236.v745273
  have ext := w568236.w423441
  have n : (¬ p ∣ d ∧ ℱ R < p) ∧ c + w236842 k w662687 + w236842 w568236.v795964 w662687 + w236842 mor w662687 + w236842 can w662687 + w236842 ext w662687 < p := by
    have := w983202.v157470 w007793.1.1
    have := w983202.mul (ℱ R) (a := 99) (c := ℱ R)
    have := (w399838.w476069.v743440 sh.2.1 w942729 (w399838.w476069.w794091 w007793.1.1)).trans (w399838.w476069.w310490 w983202 w007793.1.1)
    have : w236842 k w662687 ≤ _ := w733121 _ (w475995 _ _ H sh.2.1)
    have : w236842 w568236.v795964 w662687 ≤ _ := w733121 _ (w568236.w113232 _ _ H sh.2.1)
    have : w236842 mor w662687 ≤ _ := w733121 _ (w568236.w479029 _ _ H sh.2.1)
    have : w236842 can w662687 ≤ _ := w733121 _ (w568236.w974728 _ _ H sh.2.1)
    have : w236842 ext w662687 ≤ _ := w733121 _ (w568236.w612393 _ _ H sh.2.1)
    beta_reduce at cl
    exact ⟨⟨Nat.not_dvd_of_pos_of_lt h₀.1 (by omega), by omega⟩, by omega⟩
  obtain ⟨u, -, w285451⟩ := g.w729349.2
  have w007366 : v.w612089 u.σ := fun a h => by
    have := (u.fr a).2 ((w285451 a).1 h)
    by_cases z : u.σ a - a ^ p = 0
    · simp [z]
    rwa [← not_le, ← inv_le_one₀ (u.ν.pos z), ← map_inv₀, ← w285451, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).2 z), not_le] at this
  obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := g.w883369.w602365.2
  obtain ⟨a₀, m₀', x₀, E₀, w737203⟩ := F.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
  let e : _ → v568754 (S.C D) p := fun G => ⟨w662687, v, _, 𝔱, _, r, _, N, K, 𝒢, 𝒜, F.tow023148, g.w073250.1, g.w883369.tov265048,
    ⟨.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero), g.w729349.1⟩, u.σ, (u.σ.toRingHom.comp v.V.subtype).codRestrict v.V fun a =>
      (w285451 _).2 ((u.fr _).1.trans_le ((w285451 _).1 a.2)), ⟨w007366, fun _ => rfl⟩, a₀, x₀, E₀, ⟨m₀', w737203⟩, G, use k (by omega), w225675, mor, can,
    by omega, by omega, by omega⟩
  have st := fun β h => (g.w145165.w006465 β h).imp_left (pow_one p ▸ · : _ → w940399 D D p β)
  have hd := (st _ ⟨1, one_mem _, 1, one_mem _, by rw [show w277309 _ = _ from w658983, one_mul, mul_one]⟩).1
  obtain ⟨fx, w502884⟩ := w502884 p v _ _ hp.out n.1.1 g.w883369.w698839
  obtain ⟨E', G, o', q, w365639⟩ := w806980 (e := e 0) (hp.out.coprime_iff_not_dvd.2 n.1.1).symm h₀ f₀ hd fun k w =>
    w376899 (e := e 0) v.V ▸ w502884 s E₀ k (a₀.fr _ _ _ w737203).2.1 w
  obtain ⟨w514042, w557745⟩ := w104104 (e := e G) w059429 hd fx o' q
  obtain ⟨j, h, h1, h2, h3⟩ := g.w145165.one
  obtain ⟨j', h', h4, h5, w911673⟩ := w902666 D _ p v r _ _ _ g.w729349.2 w007366 (g.w883369.fix _ (.inl w007366)).1 g.w883369.dense.1 j h h1 h2
  obtain ⟨κ, cr⟩ := F.w800795
  refine ⟨_, v254319 (e := e G) ⟨⟨ext, (by omega : w236842 ext w662687 < p)⟩, sec, w509494, w978243, w557745, w365639, fun a w845128 i f co => ⟨_, F.w373349 a w845128 i f co j' h' h4 h5, fun x y E w z =>
    (h3 y (w911673 y (w841412 (e := e G) co w z))).imp fun _ t => ⟨t.1, t.2.2⟩⟩, fun β w => ⟨(st β w).1, (st β w).2.1, ?_⟩⟩ (fun a w845128 => ?_)
    w503544 w514042 ind fun R k k' _ _ _ _ x x' g t => inc ⊤ R k k' x x' g ?_⟩
  · obtain ⟨γ, g1, γ', g2, rfl⟩ := w
    exact ⟨1, _, _, Nat.coprime_one_left p, w991288 (w316940 g1), w316940 g2, by
      rw [mul_assoc, mul_assoc, show w277309 γ.1 * (w430843 γ)⁻¹ = 1 from w518282 (w316940 g1), mul_one]; rfl⟩
  · obtain ⟨i, f, co, -⟩ := F.fn 3 a w845128
    obtain ⟨B, _, ι, w662836, ε', g', c1, c2, w915672⟩ := cr 3 1 _ g.w145165.w006465 a w845128 i f co
    exact ⟨i, f, B, _, ι, w662836, g', κ, ε', co, c1, w915672 a w845128 i f co, w733864 (e := e G) w034652 rfl is (fun x => (inj T m _ p g.w072863.w113447 x).imp_right
      fun t I τ c a => (t I τ c a).1) (fun x => ((w159904 p hp.out n.1.2 v.V v.lt v.lt).2.1 x).1) g.w145165 (g.w072863.w236842 δ) w845128 co (F.exp a w845128 i f co) c2⟩
  · have := t.2
    exact w568236.w528742 (Ideal.mem_span_singleton_self _) (hp.out.coprime_factorial_of_lt (by omega)).symm

end w581521.w323815.N

