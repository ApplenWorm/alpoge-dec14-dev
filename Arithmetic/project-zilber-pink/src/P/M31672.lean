import P.M02054
import P.M01189

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w463224
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275 w581521.w243304.Q MvPowerSeries
open w581521.w243304.P hiding v836415
open w581521.w234091 (w277309 w608540 w125699 w964141)
open w581521.w933418 (v921748 w940399 Eqv v083616 v159054)
variable {D : w063846} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : w509195 T} {I : w529675 m} {τ : w213904 T} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}

theorem w395293 (t : ℂˣ) (x : T.X) (i) : T.ev (t • x) (m.z i) = t.1 * T.ev x (m.z i) := (m.w617143 i t x).trans (congrArg (· * _) (pow_one _))
theorem w115587 (h : m.w388782 V) (x : T.X) : ∃ t : ℂˣ, m.w300491 V (t • x) := by
  obtain ⟨c, k, n⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  obtain ⟨i₀, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.w872670.1.ne (by simpa using m.w872670.2 _ k))
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q' := V.valuation.pos_iff.1 ((V.valuation.pos_iff.2 (n _ r)).trans_le (l i₀ (Finset.mem_univ _)))
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [w395293, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, w395293, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (((V.valuation_le_one_iff _).2 (m.w321603 (K := ⊤) a _ (m.w583846 V c))).lt_of_ne fun z => k ⟨c, u, z⟩)
    ((V.valuation_le_one_iff _).2 (m.w321603 a _ (b c).2))
theorem w193368 (s : ℂˣ) (g : T.G) (y : T.X) (i) : T.ev (s • g • y) (m.z i) = s.1 * T.ev y (T.ρ g⁻¹ (m.z i)) := by rw [w395293, w001073, inv_inv]
theorem w091017 (b : w497977 s g Φ) (a : s.1 ∈ w340002) (i) : Φ (m.z i) = algebraMap w340002 _ ⟨_, a⟩ * T.ρ g⁻¹ (m.z i) := w652441 fun y => by
  rw [b, w193368, map_mul, AlgHom.commutes]; rfl
theorem w609579 (g : T.G) : o.mat g * o.mat g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem w430251 (h : w940399 D D d (o.mat g)) : w940399 D D d (o.mat g⁻¹) :=
  let ⟨_, a, b, _⟩ := w790773 h; left_inv_eq_right_inv b (w609579 g) ▸ a
theorem w406070 (g : T.G) : D.Hom D (o.mat g) := ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1
theorem w578470 (h : s • g • x = x) : v159054 (o.mat g) (o.pr x) = o.pr x := by rw [← o.eqv, ← w782745 s, h]
section
variable (G : w161820 m V p) (c : w082618 m V x I τ) (r : m.v542217 w340002 x) (z : T.ev x (m.z (I 0)) = 1)
include G c r z
theorem w587931 (h : s • g • x = x) : s.1 * constantCoeff (τ (T.ρ g⁻¹ (m.z (I 0)))) = 1 ∧ s.1 ∈ w340002 :=
  have a := (congrArg _ (c.2.2.1 _)).trans ((w193368 s g x _).symm.trans (h.symm ▸ z))
  ⟨a, eq_inv_of_mul_eq_one_left a ▸ inv_mem (w272340 G c r _ 0)⟩
omit r z in
theorem w275333 (f : w256086 C o m x σ) (n : C.w180751 σ (o.pr x) (o.pr x) u) {Ψ} (a : w696799 C o m 3 σ u Ψ) {F} (h : Ψ F = F) (b) :
    σ (coeff b (τ F)) = coeff b (τ F) := by
  obtain ⟨A, l, k⟩ := m.w668241 fun _ : Unit => F
  obtain ⟨N, w314287, q⟩ := (o.op A).1 l.op
  obtain ⟨t, w⟩ := a.2.2 N A w314287 q x x u n w608540
  obtain rfl := w091934 (t := t) fun i => by rw [← f.1, ← w _ (w154429 l.le (m.w053239 i)), a.2.1]
  exact (congrArg (coeff b) ((congrArg τ h).symm.trans (w731930 G c l.op l.le a.1.1 a.2.1 (by simpa only [one_smul] using w) F (k ())))).symm
end
theorem v182749 (fn : w365847) (w794109 : w566216) (w308860 : w563079) (is : Is o 1 C 3 m) (G : w161820 m V p) (B : w931005 m V p s g Φ x I τ) (z : T.ev x (m.z (I 0)) = 1)
    (f : ∀ σ, w335949 V 1 σ → w256086 C o m x σ ∧ ∃ u, C.w180751 σ (o.pr x) (o.pr x) u ∧ ∀ M : ℕ, M.Coprime p → w217210 M (u M) 1) : w271790 m V p Φ τ :=
  fun i j b => w794109 V p _ G.1 (w444376 G) (w272340 G B.w219048.1 B.w219048.2 _ b) ((B.fr i).2 j b) fun σ F => by
  obtain ⟨f, u, n, u1⟩ := f σ F
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  have k := w308860 D C 3 T o m three_pos dvd_rfl is σ _ _ u Ψ g g n (C.wf _ _ _ _ n).2.2.1 a (w787066 fn G.1 n (w406070 g) (w578470 B.pb.2) u1)
  obtain ⟨q, al⟩ := w587931 G B.w219048.1 B.w219048.2 z B.pb.2
  have hs : σ s.1 = s.1 := by
    rw [eq_inv_of_mul_eq_one_left q, map_inv₀]; exact congrArg _ (w275333 G B.w219048.1 f n a (k _) 0)
  rw [w091017 B.pb.1 al, w091017 B.pb.1 al j, mul_assoc, mul_assoc, ← mul_sub, map_mul, AlgHom.commutes, w229634, coeff_C_mul, map_mul, hs,
    w275333 G B.w219048.1 f n a (by simp only [map_sub, map_mul, map_pow, k, a.2.1])]
theorem v477196 (fn : w365847) (m0 : w234091.v132643) (is : Is o 1 C 3 m) (hp : p.Prime) (v : v921748 p) (w042049 : p ≠ 3) (f : w256086 C o m x σ)
    (n : C.w180751 σ (o.pr x) (o.pr x) u) (u1 : ∀ M : ℕ, M.Coprime p → w217210 M (u M) 1) {δ θ a : T.G} {i B} (h : w940399 D D (p ^ i) (o.mat δ))
    (h' : w940399 D D d (o.mat θ)) (c : d.Coprime p) (cm : Commute δ θ) (fx : s • θ • x = x)
    (b : (d : ℚ) • (o.mat θ - w277309 (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • w277309 B) (l : a ∈ m.Γ ⊓ w391106 θ m.Γ) :
    ∃ t : ℂ, ∀ j, σ (T.ev (δ⁻¹ • a • x) (m.z j)) = t * T.ev (θ • δ⁻¹ • a • x) (m.z j) := by
  obtain ⟨_, -, k⟩ := C.lin 3 σ _ _ u three_pos dvd_rfl n
  rw [← mul_smul δ⁻¹]
  obtain ⟨y, w, n', -⟩ := (k _ (w309754 (o := o) ((δ⁻¹ * a) • x))).1
  obtain ⟨β, hb, w265582, rfl⟩ := fn D D C C σ _ _ _ y u w (w406070 (o := o) (δ⁻¹ * a)) n (o.eqv _ x ▸ n' : C.w180751 σ (v159054 _ _) y w)
  obtain ⟨u', wf, -⟩ := (m0 D (w964141 C) σ _ _ u n).1
  obtain ⟨γ, -, e⟩ := (w160604 is).1 l.1
  obtain ⟨γ', r, e'⟩ := (w160604 is (g := a * (θ * a⁻¹ * θ⁻¹))).1 (mul_mem l.1 (inv_mem l).2)
  obtain ⟨A₁, a₁⟩ := w274327 (w430251 h)
  obtain ⟨A₂, a₂⟩ := w274327 h
  obtain ⟨T₁, t₁⟩ := w274327 h'
  obtain ⟨T₂, t₂⟩ := w274327 (w430251 h')
  obtain ⟨G, q, w731638⟩ := w868153 (α' := o.mat (δ⁻¹ * a)⁻¹) (A₁ := A₁ * γ.1) (A₂ := γ⁻¹.1 * A₂) hp v
    ((Nat.coprime_primes Nat.prime_three hp).2 w042049.symm) w265582 (w555095 n) (w555095 n') (C.wf _ _ _ _ n').2.2.1 u1
    (fun N z => ⟨_, (wf.inv N z).2⟩) (by rw [w234091.v747052.w418333, a₁, ← e, map_mul, smul_mul_assoc])
    (by rw [w234091.v747052.w418333, a₂, ← w686974 e, _root_.mul_inv_rev, inv_inv, map_mul, mul_smul_comm]) (w609579 _) t₁ t₂ c b (by
      have := w647292 (w338182 (w430251 h)) (w338182 h) (w418969 (w751940 r))
      rw [← e', w086039, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at this
      simp only [← map_mul]
      convert this using 2
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, cm.inv_right.eq])
  obtain ⟨η, r', rfl⟩ := w728312 (w402042 (q ▸ w110854 (w110854 (w406070 _) (w110854 (w406070 _) (w406070 _))) hb) w731638) w731638
  obtain ⟨g, r₁, e₁⟩ := w072620 is r'
  have y : v159054 β (o.pr x) = o.pr (g • θ • (δ⁻¹ * a) • x) := by
    rw [← mul_smul θ, o.eqv, o.eqv, e₁, q, ← w354353, mul_assoc β, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel_right, w354353, w578470 fx]
  obtain ⟨Ψ, a⟩ := f.2 _ _ w n'
  obtain ⟨t, mv⟩ := a.2.2 3 m.Γ three_pos (fun g γ r e => (w160604 is).2 ⟨γ, r, e⟩) _ _ w (y ▸ show C.w180751 σ _ (v159054 β (o.pr x)) w from n') w608540
  exact ⟨t, fun j => by rw [← mv _ (m.w053239 j), a.2.1, w395293, ← T.w231077 g (m.z j) (θ • (δ⁻¹ * _) • x), m.w053239 j g r₁]⟩
theorem w559951 : w080280 := by
  intro _ m0 fn t1 w845117 w053627 w454723 inj w025910 tan w905775 _ w663136 w664603 w425014 w648953 w794109 w156744 tor w308860 w331580 w249014 w072722 w753228 w553964 w966898 rc D C 𝔱 one
  obtain ⟨ρ⟩ := w025910 D 𝔱 one
  obtain ⟨T, o, m, is⟩ := w719260 w845117 C
  obtain ⟨x, w322294, r, h1, h2⟩ := w494009 inj w905775 w664603 w425014 tor w753228 w553964 one ρ is
  obtain ⟨N, w466947, hN⟩ := w770778 ρ.e ρ.alg
  refine w157990 (w531484 (w531484 h2 (w531484 (rc D C 𝔱 one).2 (w966898 D 𝔱 one))) (w575378 (w675419 (w675419 h1 (w675419 w112969
    (w035235 w331580 w249014 is r (w322294 ▸ (w072722 D _ 𝔱 one.1).1)).1)) (w675419 (w553964 D C 3 T o m three_pos dvd_rfl is).2.1
      (w376479 fun i => w376479 fun b => w675419 (w288929 (ρ.alg i b)) (w288929 (w466947 i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, w059037, w368920⟩, rc, w966898⟩, ⟨⟨G, cp, pt⟩, w042049, fx⟩, w553964, w554971⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((w680404 G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := w818590 c (t := (Units.mk0 _ z0)⁻¹) (by simp [(w680404 G c).2])
  obtain ⟨s, Φ, B⟩ := w059037 _ I τ c fun i => (w395293 _ x i).symm.subst (motive := (· ∈ w340002)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (w395293 _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (w782745 _ x) z
  have w254554 := (w782745 (Units.mk0 _ z0)⁻¹ x).trans w322294
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, w335949 v.V 1 σ → C.w180751 σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → w217210 M (u M) 1 := fun σ u F n M k =>
    w125699 (w666457 k (by simpa only [w086039, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, w482155⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y w254554
  obtain ⟨P, w237790, eg⟩ := w648953 T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := w482155 δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (w091934 (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (w964141 C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, w785716, q⟩ := w966898 u u' (2 * i + 1) wf (w991548 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := w482155 θ w785716
  have al := (w587931 G c B.w219048.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (w454723 T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := w553964 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := w553964 _ 0 (k.pow_left 2)
  have E := w368920 _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := w053627 T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (w430251 hθ) r)
    fun x => iff_of_true (w115587 cp _) (w115587 cp _)
  have w583643 := (w663136 T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have w457948 := w156744 T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (v182749 fn w794109 w308860 is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [w322294] at n; exact ⟨w254554.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' w237790, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using w132972 ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) w583643 hπ pb f₂ (fun j => w583643 _ (by
      obtain ⟨j', t⟩ := w741062 ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, w395293, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.w708764.2 ⟨w154429 (le θ hθ) (w995280 pb (m.w053239 j)), (m.w708764 (A := ⊥)).1 ?_ |>.2⟩
      rw [w091017 pb al]
      exact mul_mem (m.w152723 bot_le (m.w320738 this)) ((iso.1 _).1 (by rw [v074746]; exact m.w152723 bot_le (m.w643224 _ j)))))
    F (fx' σ F).1 fun a r => v477196 fn m0 is hp v w042049 (fx' σ F) (w254554.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ w785716) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have w942729 : ∀ {X : w427199 D.n ℂ}, w806956 v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (w599955.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := v083616 (o.mat θ)) (g' := v083616 (o.mat θ⁻¹)) (fun i a => (w554971 i a).1) (w942729 ?_) (w883293 (Rat.castHom ℂ) hθ.2.1.1) (by rw [← w728465, w609579, w501138])
      (fun _ => w124237 w785716 (ρ.tor _)) e₂ (fun j => w991774 w237790 (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) w457948 (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (w554971 j b).2))
  · have t : o.mat θ - w277309 (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • w277309 W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((w486065 (show w217210 (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact w555095 n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (w806956.v480196 ⟨_, w603763 (w891789 hp k _) (w044465 W), ((congrArg v083616 t).trans (w315169 _ _)).trans (by rw [pow_one]; rfl)⟩)).v376620 ?_
    rw [w642257]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [w642257, w501138, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))

end w581521.w243304.w463224
