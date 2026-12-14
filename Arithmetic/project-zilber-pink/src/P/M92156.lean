import P.M32777
import P.M30748

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w256058
open Matrix MvPowerSeries w581521.w397618 w581521.v169275
open w581521.w397618.w534253 hiding X ext
open w933418 (v921748 w940399 Eqv w014786 w524132 w277309 v083616 v159054 w015331 w605271 w151962 w488775 w265173 v527894 v025341)
open Filter Topology
variable {D : w063846} {C : D.v410370} {T T' : w534253} {o : w057085 T D} {m : T.w558391} {m' : T'.w558391} {M r p : ℕ} {Δ : Subgroup T.G} {x : T.X} {y : T'.X} {t : ℂˣ}
  {V : ValuationSubring ℂ}

theorem w782745 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem w719260 (w845117 : w930257) (C : D.v410370) (M0 : 0 < M) (w654583 : 3 ∣ M) : ∃ (T : w534253) (o : w057085 T D) (m : T.w558391), Is o 1 C M m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := w845117 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => M) one_pos fun _ =>
    ⟨⟨1, one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩, M0, w654583⟩
  ⟨T, o, h 0⟩
theorem w159508 (lv : F.w249175) (is : Is o 1 C M m) (g : w265480 o (w851664 D r M) Δ) : m.Γ ≤ Δ := fun a h => (g a).2 (by
  have e : ∀ a ∈ m.Γ, ∃ γ ∈ D.w499190 M, o.mat a = w277309 γ.1 := fun a h => by simpa using (is.w499190 a).1 h
  obtain ⟨γ, k, e1⟩ := e a h
  obtain ⟨γ', -, e2⟩ := e _ (inv_mem h)
  obtain ⟨d, -, h1, β, h2, h3, h4, -⟩ := (o.inj.2 _).1 ⟨a, rfl⟩
  obtain rfl : β = o.mat a⁻¹ := left_inv_eq_right_inv h3 (by rw [← map_mul, mul_inv_cancel, map_one])
  choose A hA using (((lv D M).1 γ).1 k).2
  refine ⟨⟨0, one_pos, h1, _, h2, h3, h4, fun i j => by simp [e1, e2]⟩, 0, of A, Matrix.ext fun i j => ?_⟩
  simpa [e1, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hA i j))
theorem w558869 (w460962 : w828008) {S} (al : w933418.w588762 S) (M0 : 0 < M) (w654583 : 3 ∣ M) (is : Is o 1 (S.C D) M m) (hr : r.Prime) :
    v783488 fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, w940399 D D (r ^ j) (o.mat η)) → w646443 m v.V Δ := by
  obtain ⟨N, w314287, h⟩ := al D D
  refine w157990 (w531484 (w531484 (w809396 (w460962 _ _ _ _ o m M0 w654583 is)) (w251995 D.n hr.pos)) (w098533 w314287)) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a (h p hp c v).2.1 _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem w573037 (M0 : 0 < M) (is : Is o 1 C M m) (i) : D.w750543 fun y => T.ev (o.sec y) (m.z i) := ((o.w357546 M 1 _ M0).2
  ⟨1, 1, fun _ => m.z i, fun _ => ⟨m.w617143 i, fun a γ h e => m.w053239 i a ((is.w499190 a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩).1.1
variable (L : w779333 T T')
theorem v929462 (ry : m'.v542217 w340002 y) (w949345 : m.v542217 w340002 x) (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), m'.v542217 w340002 (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨a, a0⟩ := L.w511153 y
  obtain ⟨i, i0⟩ := w096560 m x
  have w := L.ev.2 a 1 _ (m.w617143 i)
  have g : T'.ev y (L.lam a (m.z i)) ≠ 0 := by
    obtain ⟨u, rfl⟩ := h 1
    rw [w395293, one_smul] at i0
    exact w.2 y ▸ mul_ne_zero (pow_ne_zero _ a0) (right_ne_zero_of_mul i0)
  have w277002 := Nat.mul_pos L.ev.1 one_pos
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (m.z i) / T'.ev y (L.lam a (m.z i))) w277002
  have s1 : s ∈ w340002 := mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (e ▸ div_mem (w949345 i) (v343061 ry _))).of_pow w277002)
  lift s to ℂˣ using (ne_zero_pow w277002.ne' (e ▸ div_ne_zero i0 g)).isUnit
  obtain ⟨u, rfl⟩ := h s
  refine ⟨s, u, a, fun k => w395293 s y k ▸ mul_mem s1 (ry k), mul_right_cancel₀ (right_ne_zero_of_mul (w395293 u _ i ▸ i0)) ?_, rfl⟩
  rw [← w395293, ← pow_one (L.s a _), ← w.2, show T'.ev (s • y) _ = _ from w.1 s y, e, div_mul_cancel₀ _ g]
theorem v489123 (u0 : w647341) (G : w161820 m' V p) {I₁ τ} (c : w082618 m' V y I₁ τ) {a} (e : t.1 = L.s a y) (I : w529675 m) {κ : ℂˣ} (hx : t • L.l y = κ • x)
    {W : Submodule ℂ (Fin (T.n + 1) → ℂ)} (hW : ∀ k, (fun b => coeff (.single k 1) (τ (L.lam a (m.z (I b))))) ∈ W) :
    (fun b => T.ev x (m.z (I b))) ∈ W ∧ ∀ (γ : ℂ → T'.X) (β : ℂ → T.X), γ 0 = y → β 0 = x →
      (∀ j f, T'.v593690 j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) → (∀ i, DifferentiableAt ℂ (fun s => T.ev (β s) (m.z i)) 0) →
      (∀ᶠ s in 𝓝 0, ∃ u : ℂˣ, L.l (γ s) = u • β s) → (fun b => deriv (fun s => T.ev (β s) (m.z (I b))) 0) ∈ W := by
  have k : ∀ γ : ℂ → T'.X, γ 0 = y → (∀ j f, T'.v593690 j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) →
      (fun b => deriv (fun s => T'.ev (γ s) (L.lam a (m.z (I b)))) 0) ∈ W := fun γ g d => by
    convert W.sum_mem fun k (_ : k ∈ Finset.univ) => W.smul_mem (deriv (fun s => T'.ev (γ s) (m'.z (I₁ k))) 0) (hW k) using 2 with b
    simp only [v592540 u0 G c g d (L.lam a _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have w := fun i => L.ev.2 a 1 _ (m.w617143 i)
  have v : ∀ i, T'.ev y (L.lam a (m.z i)) = κ * T.ev x (m.z i) := fun i => by rw [w488643 L e, hx, w395293]
  have d : ∀ j f, T'.v593690 j f → HasDerivAt (fun s => T'.ev (Units.mk0 _ (Complex.exp_ne_zero s) • y) f) (j * T'.ev y f) 0 := fun j f h => by
    simpa [show ∀ s, T'.ev (s • y) f = _ from (h · y)] using ((Complex.hasDerivAt_exp 0).fun_pow j).mul_const (T'.ev y f)
  have r : (fun b => T.ev x (m.z (I b))) ∈ W := (W.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_pos L.ev.1 one_pos).ne') κ.ne_zero)).1 (by
    convert k _ (by simp) fun j f h => (d j f h).differentiableAt using 2 with b
    rw [(d _ _ (w _).1).deriv, v, ← mul_assoc]; rfl)
  refine ⟨r, fun γ β g g' d d' ev => ?_⟩
  obtain ⟨i, i0⟩ := w096560 m x
  refine (W.smul_mem_iff (mul_ne_zero κ.ne_zero i0)).1 ?_
  convert W.add_mem (W.smul_mem (T.ev x (m.z i)) (k γ g d)) (W.smul_mem (κ * deriv (fun s => T.ev (β s) (m.z i)) 0 -
    deriv (fun s => T'.ev (γ s) (L.lam a (m.z i))) 0) r) using 1
  funext b
  have := EventuallyEq.deriv_eq (f := fun s => T'.ev (γ s) (L.lam a (m.z i)) * T.ev (β s) (m.z (I b)))
    (f₁ := fun s => T'.ev (γ s) (L.lam a (m.z (I b))) * T.ev (β s) (m.z i)) (ev.mono fun s ⟨u, h⟩ => by simp only [(w _).2, h, w395293]; ring)
  rw [deriv_fun_mul (d _ _ (w _).1) (d' _), deriv_fun_mul (d _ _ (w _).1) (d' _), g, g', v, v] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

theorem w613167 (ch : N.w722121) (w109143 : N.w781405) (w557745 : N.w943397) (lv : F.w249175) (tm : w701186.w193571) (w663136 : w158891) : w174887 := by
  intro w845117 w282052 w124419 _ u0 sub inj w025910 cp w844965 w430715 w729256 w883369 w979282 w426179 w159904 w072722 w176918 w451419 ext w562182 w460962 S al D c 𝔱 M T o m w774495 M0 w654583 is
  have := (w072722 D c 𝔱 w774495).2.1.to_subtype
  refine w157990 (w748473 (R := fun (U : {U | w014786 c 𝔱 U}) r _ => w773420 (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_) fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, w141602, φ, z, l⟩ := w451419 D c 𝔱 U w774495 rk
  obtain ⟨T₁, o₁, m₁, w692829⟩ := w719260 w845117 (S.C D₁) three_pos dvd_rfl
  obtain ⟨ρ⟩ := w025910 _ _ l.one.1
  obtain ⟨T', m', e, L, can, lp, w499379⟩ := w562182 _ _ _ _ o m M0 w654583 is _ _ _ _ o₁ m₁ three_pos dvd_rfl w692829 _ z l.w384715.1
  refine w157990 (w531484 (w426179 _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl w692829) (w098533 three_pos)) fun r _ hr ⟨den, w080042⟩ x w322294 w949345 I => ?_
  have c1 : c = w343542 (φ.map Int.cast) *ᵥ D₁.y₀ + z := w608088 (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, w978985, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.v542217 w340002 y ∧ o₁.pr (e.x y) = D₁.y₀ ∧ t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (w159904 _ _ _ _ o₁ m₁ three_pos dvd_rfl w692829).1 _ (w072722 _ _ _ l.one.1.1).1
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := v929462 L (m' := m') (y := y) (fun i => by rw [e.w457948.1, (e.act y).2.2]; exact r1 _) w949345 fun t =>
      (o.im.2 _ _).1 (by rw [lp, (e.act y).1, w782745, p1, w322294, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, w782745, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := w708894 (w282052 T' m' can) ((w124419 T' m' m').2 y ry)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _,
    by rintro _ ⟨k, rfl⟩ b; exact (w844965 _ _ _ _ G₀ y I₁ τ₁ c₀).1 ry _ _, ?_, ?_⟩
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c w774495.1.1).1.trans w322294.symm)
    obtain ⟨w247127, w187560⟩ := v489123 L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, w579066, k, rfl⟩)
    · exact w247127
    obtain ⟨w₁, w277002, w747348, w583709⟩ := w001378 ch w109143 w557745 l a w579066 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans w978985.symm)
    refine w187560 (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, w277002, h']))
      (congrArg _ w579066) (fun j f d => ?_) (fun i => w441321 (w573037 M0 is i) a.2.1 (w329186 a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (w583709 _ (w499379 j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, w782745, e.x.apply_symm_apply, (o₁.sc _ (w747348 s u).1).1, (o.sc _ (a.2.1 s u)).1, w608088, (w747348 s u).2])
  obtain ⟨A, w053395, w427552⟩ := m'.w668241 fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2)
  obtain ⟨u, u1, w780697⟩ := c₀.2.1
  obtain ⟨Δ₁, -, g₁, -⟩ := (w176918 _ _ _ _ o₁ m₁ three_pos dvd_rfl w692829).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (fun t => w080042 t.dvd) M0
  refine w157990 (w531484 (w531484 (w531484 (w809396 (w159904 _ _ _ _ o m M0 w654583 is).2) (w531484 (w378871 (w282052 T₁ m₁ o₁.can.1)) (w378871 (w282052 T' m' can))))
    (w531484 (w378871 (w883369 T T' m m' L).1) (w531484 (w378871 (cp _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl w692829)) (w378871 ((w124419 T m m).2 x w949345)))))
    (w531484 (w531484 (w378871 ((w124419 T' m' m').2 y ry)) (w531484 (w760419 (v343061 ry (v674267 m' u I₁)) fun t => by simp [t] at w780697)
      (w098533 (Nat.pos_of_ne_zero (m'.op.2 A w053395.op))))) (w531484 (w558869 w460962 al M0 w654583 is hr) (w531484 (w558869 w460962 al three_pos dvd_rfl w692829 hr) den))))
    fun p v hp ⟨⟨⟨⟨G, w059037, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, w028937⟩, ⟨w309431, w991243, n⟩, K, K₁, den⟩ => ?_
  have w583643 : ∀ a i y I τ, w082618 m' v.V y I τ → w387077 v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (w663136 T' m' _ p G' A w053395.op w053395.le (tm T' m' _ p G' A ⟨w053395.op, w053395.le, w053395.w225675⟩ n)).1 y I τ c _
      (m'.w708764.2 ⟨w427552 (a, i), (m'.w708764.1 (b a _ (m.w152723 bot_le (m.w643224 _ i)))).2⟩)
  obtain ⟨f1, f2, w207706⟩ := w979282 _ _ m₁ m' e _ p G₁ G'
  have w384715 : ∀ y' ∈ D.v460018 U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.w300491 v.V y ∧ t.1 = L.s a y ∧ m.w300491 v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := w115587 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [w782745, lp, (e.act _).1, w782745, e.x.apply_symm_apply, (o₁.sc _ k').1, w608088]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f w747348 f' w583709 d d' h w684590 => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := w384715 y' k
    exact (w059037 _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : w082618 m' v.V y I₁ τ₁ := ⟨w309431, ⟨u, u1, w991243⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.v593690 j f → (∀ y I τ, w082618 m v.V y I τ → w387077 v.V (τ f)) → (∀ a, w146726 m' v.V (L.lam a f)) →
      (∀ y, m.w300491 v.V y → o.pr y ∈ D.v460018 U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, w082618 m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f w747348 d h w110838 =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := w384715 _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [w546204 d (w640040 h3 P), ← w488643 L h2]
      exact (w729256 T' m' _ p G').1 _ (b a f w747348) (w110838 a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := w430715 T' m' _ p G' y I₁ τ₁ c₁
      rw [← (w883369 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (w720645 L sub inj G q w583643 d h a c₁)).2.1 (w110838 a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (v509967 L sub inj G b q w583643 w729256 G' (Δ' := w145145 o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) w028937
    ((w207706 Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => w159508 lv w692829 g₁ ((e.w457948.2.1 a).1 k)) w309431 ((w207706 Δ₁).2 y (den Δ₁ _ g₁ w978985 ((f1 y).1 w309431)))
    (f2 cp) ry (v498322 (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    w747348 w583709 d d' h w684590).elim (fun n => ⟨f, .inl rfl, fn j f w747348 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' w583709 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, w782745, (e.act _).2.1, o.eqv, o₁.eqv, w322294, w978985, c1]
    show w343542 _ *ᵥ _ = _ *ᵥ w343542 (μ η') *ᵥ _ + _
    rw [mulVec_add, w957844 l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← w581521.L.w932100, ← w581521.L.w932100, w]

end w581521.w243304.w256058
