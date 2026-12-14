import P.M97992
import P.M92156
import P.M26238
set_option autoImplicit false
noncomputable section
namespace w399838.M.w632733
open w581521 Matrix MvPowerSeries w581521.w397618 w581521.v169275 w581521.w243304 w060607
open w581521.w397618.w534253 hiding X ext
open w581521.w243304.w256058 hiding w378871 w809396 w157990 w748473 w531484 w098533 w338999 w760419 w251995 w558869
open w933418 (v921748 w940399 w014786 w277309 v083616 v159054 w015331 w605271)
open Filter Topology

theorem v072991 {n : ℕ} {W : Set (Fin n → ℂ)} (h : Submodule.span ℂ W = ⊤) : ∃ E E' : Matrix (Fin n) (Fin n) ℂ, (∀ i, E i ∈ W) ∧ E' * E = 1 := by
  obtain ⟨s, a, b, c⟩ := exists_linearIndependent ℂ W
  let B := Module.Basis.mk c (by rw [Subtype.range_coe, b, h])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun ℂ _))
  refine ⟨.of B', .of fun i => B'.repr (Pi.single i 1), fun i => a ?_, Matrix.ext fun i j => ?_⟩
  · change B' i ∈ s
    simp [B', B]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (B'.sum_repr (Pi.single i 1)) j
theorem w375114 {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (σ := Empty) (x i)) P = .C (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
variable {F : ℕ → ℕ} {S : w911996} (w779923 : w265480 F) {R M r : ℕ} {D : w063846} {T T' : w534253} {o : w057085 T D} {m : T.w558391} {m' : T'.w558391} {x : T.X} {y : T'.X} {f : T.R}
include w779923
theorem w457686 (z : v132643 m R) (h : w220291 m R x) (k : w467740 m R f) : w123946 (F R) (T.ev x f) := by
  obtain ⟨P, p, rfl⟩ := k
  have := (w012922 (σ := Empty) (by simp) z.2.1 (K.P.v224196 z.1) (fun i => w907492 (x := (⟨_, w476998 (h.v599770 i)⟩ : w340002))
    (K.P.w661304 (algebraMap w340002 ℂ) (h.v599770 i))) p).2 0
  rw [w375114, MvPolynomial.coeff_zero_C] at this
  have e := K.P.w174985 (algebraMap w340002 ℂ) this
  rw [← MvPolynomial.aeval_algebraMap_apply ℂ] at e
  rw [MvPolynomial.comp_aeval_apply]
  exact w758391 e ((w461592 z.1).trans w779923.w636913)
theorem w364567 (z : v132643 m R) (h : w220291 m R x) (k : v785579 m R f) : w123946 (F (F R)) (T.ev x f) := by
  obtain ⟨Q, a, b, c, e⟩ := k
  have B : w524132 (F R) := z.1.trans (w779923.m768693 R)
  refine w758391 (w084747 (p := Q.map (T.ev x : T.R →+* ℂ)) (K.P.v224196 B) (a.map _).ne_zero (Polynomial.natDegree_map_le.trans (b.trans (w779923.m768693 R)))
    (fun i => ?_) ?_) ((w461592 B).trans w779923.w636913)
  · rw [Polynomial.coeff_map]; exact w457686 w779923 z h (c i)
  · exact (Polynomial.eval_map_apply (T.ev x : T.R →+* ℂ) f).trans (by rw [e, map_zero])
theorem w962425 {s : ℂ} {b : ℕ} (h : w123946 R (s ^ b)) (w277002 : 0 < b) (l : b ≤ R) (B : 65536 ≤ R) : w123946 (F R) s := by
  obtain ⟨P, a, d, c, e⟩ := h
  refine ⟨Polynomial.expand ℤ b P, (Polynomial.expand_ne_zero w277002).2 a, (Polynomial.natDegree_expand ..).trans_le (w779923.mul R), fun i => ?_,
    (Polynomial.expand_aeval ..).trans e⟩
  rw [Polynomial.coeff_expand w277002]
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 (w779923.m768693 R))
  · simp
theorem w234655 (L : w779333 T T') (z : v132643 m' R) (ry : w220291 m' R y) (w949345 : w220291 m R x) (w222901 : w046264 m' R m L) (lb : L.b ≤ R)
    (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), w220291 m' (F (F (F (F (F R))))) (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨s, t, a, -, e, k⟩ := v929462 L ry.v343061 w949345.v343061 h
  have := w779923.v157470 z.1
  obtain ⟨i, n⟩ := w096560 m x
  have q : T.ev x (m.z i) = s ^ (L.b * 1) * T'.ev y (L.lam a (m.z i)) := by
    rw [k, ← w488643 L e]; exact (L.ev.2 a 1 _ (m.w617143 i)).1 s y
  have u := w779923.w909664 ((w949345.v599770 i).up (R' := F (F R))) (w364567 w779923 z ry (w222901.2 a i))
  rw [q, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (q ▸ n)), mul_one] at u
  exact ⟨s, t, a, .v376620 fun j => w395293 s y j ▸ w779923.w939312 (w962425 w779923 u L.ev.1 (by omega) (by omega)) (ry.v599770 j).up, e, k⟩
theorem w075100 (z : w618418 m R) (h : w220291 m R x) {c I} (n : T.ev x (v674267 m c I) ≠ 0) : Ab (F R) fun _ V => V.valuation (T.ev x (v674267 m c I)) = 1 := by
  simp only [v674267, map_mul, mul_ne_zero_iff] at n ⊢
  intro p hp t V v
  have l := (w779923.m768693 R).trans_lt t
  rw [w428288 (h.v599770 _) n.2.1 p hp l V v, w428288 (w457686 w779923 z.1 h (z.2 I)) n.2.2 p hp t V v, mul_one, mul_one]
  simp only [w558391.v454453, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [w428288 (h.v599770 i) ((m.w168800 (T.ev x : T.R →+* ℂ)).1 n.1 i q) p hp l V v, one_pow]
theorem w807879 (w460962 : w828008 F S) (al : w588762 F S) (z : Z S r o (S.C D) M m) (hr : r.Prime) :
    w053045 (F r) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, w940399 D D (r ^ j) (o.mat η)) → w646443 m v.V Δ := by
  refine w157990 (w531484 (w531484 (w809396 (w460962 _ _ _ _ o m r z)) (w251995 w779923 r D.n hr.pos z.w570199.2.2.2.2 le_rfl z.sd.1))
    (w809396 (w663470 al rfl z.sd))) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)

theorem w012358 (ch : N.w722121) (w109143 : N.w781405) (w557745 : N.w943397) (lv : w581521.F.w249175) (tm : w243304.w701186.w193571) (w663136 : w243304.w158891) (u0 : v169275.w647341) (sub : v169275.w456900) (inj : v169275.w256031)
    (w430715 : w243304.w348657) (w729256 : w243304.w252635) (w321513 : w243304.w792789) (w979282 : w243304.w987805) (w072722 : w243304.w909851) (w176918 : w243304.w256755) (ext : w243304.w745613) (w845117 : w415626 F S) (w282052 : w337583 F)
    (w025910 : w057177 F) (cp : w162231 F S) (w883369 : w792789 F) (w426179 : w848704 F S) (w159904 : w363655 F S) (w451419 : w329620 F) (w562182 : w233585 F S) (w460962 : w828008 F S)
    (al : w588762 F S) (w786356 : w785269 F) (w499190 : w681056) : w207121 (w733626 F) S := by
  intro D c 𝔱 M T o m R w774495 w476996
  classical
  have := w779923.v157470 w774495.1.1
  obtain ⟨M0, -, is, -⟩ := w476996.w570199
  refine w157990 (w748473 (b := w733626 F R) (P := fun (U : {U // w014786 c 𝔱 U}) r _ => w773420 r (w733626 F r) (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_)
    fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, w141602, φ, z, l, b₁, w848444, sz⟩ := w451419 D c 𝔱 R w774495 U rk
  obtain ⟨T₁, o₁, m₁, z₁⟩ := w845117.w731930 rfl b₁.1 w043570
  have w692829 := z₁.is
  obtain ⟨ρ, w768456⟩ := w025910 _ _ _ l.one.1 b₁
  obtain ⟨T', m', e, L, -, ms, w222901, lb, lp, w499379⟩ := w562182 _ _ _ _ o m (F (F R)) w476996.up _ _ _ _ o₁ m₁ _ z z₁ (w999189 w848444) (w763140 sz) l.w384715.1
  refine w204748 (w426179 _ _ ρ _ _ _ o₁ m₁ _ w768456 z₁) fun r _ hr w059037 den x w322294 w949345 I => ?_
  have := w779923.v157470 (show w524132 r from show 65536 ≤ r by omega)
  have c1 : c = w343542 (φ.map Int.cast) *ᵥ D₁.y₀ + z := w608088 (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, w978985, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), w220291 m' (F (F (F (F (F r))))) y ∧ o₁.pr (e.x y) = D₁.y₀ ∧
      t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (w159904 _ _ _ _ o₁ m₁ _ z₁).1 _ (w072722 _ _ _ l.one.1.1).1 z₁.sd.2.2
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := w234655 w779923 L (y := y) ms.1.up (.v376620 fun i => by rw [e.w457948.1, (e.act y).2.2]; exact (r1.v599770 _).up) w949345 w222901.up
      (by omega) fun t => (o.im.2 _ _).1 (by rw [lp, (e.act y).1, w782745, p1, w322294, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, w782745, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := w708894 (w695383 (w282052 T' m' _ ms)) (w695383 ry.v749107)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  obtain ⟨u, u1, w780697⟩ := c₀.2.1
  replace w780697 : T'.ev y (v674267 m' u I₁) ≠ 0 := fun t => by simp [t] at w780697
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ b
    exact (w786356 T' m' _ ms.1.up y I₁ τ₁ _ k ry (right_ne_zero_of_mul (map_mul (T'.ev y) _ _ ▸ w780697)) c₀.2.2 (w222901.2 a _).up).up
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c w774495.2.1.1.1).1.trans w322294.symm)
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
  obtain ⟨A, w053395, w427552, dA⟩ := w499190 T' m' _ (Finset.univ.image fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2))
    (Finset.forall_mem_image.2 fun q _ => w222901.2 q.1 q.2)
  obtain ⟨Δ₁, -, g₁, -⟩ := (w176918 _ _ _ _ o₁ m₁ three_pos dvd_rfl w692829).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (by omega) M0
  refine w157990 (w531484 (w531484 (w531484 (w978375 (b := w733626 F r) (w809396 (w159904 _ _ _ _ o m _ w476996).2)) (w531484 (w978375 (b := w733626 F r)
    (w378871 (w282052 T₁ m₁ _ z₁.v388347))) (w978375 (b := w733626 F r) (w378871 (w282052 T' m' _ ms))))) (w531484 (w978375 (b := w733626 F r) (w378871 (w883369 T' m' r ms.1.up T m L
    w476996.v388347.1.up w222901.up))) (w531484 (w978375 (b := w733626 F r) (w378871 (cp _ _ ρ _ _ _ o₁ m₁ _ w768456 z₁))) (w978375 (b := w733626 F r) (w378871 w949345.v749107)))))
    (w531484 (w531484 (w978375 (b := w733626 F r) (w378871 ry.v749107)) (w531484 (w978375 (b := w733626 F r) (w378871 (w075100 w779923 ms.up ry w780697)))
      (w978375 (b := w733626 F r) (w550606 (F (F (F R))))))) (w531484 (w978375 (b := w733626 F r) (w807879 w779923 w460962 al w476996.up hr))
      (w531484 (w978375 (b := w733626 F r) (w807879 w779923 w460962 al z₁.up hr)) (w978375 (b := w733626 F r) den)))))
    (fun p v hp ⟨⟨⟨⟨G, w059037, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, w028937⟩, ⟨w309431, w991243, n⟩, K, K₁, den⟩ => ?_) (by simp only [max_self, le_refl])
  have w583643 : ∀ a i y I τ, w082618 m' v.V y I τ → w387077 v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (w663136 T' m' _ p G' A w053395.1 w053395.2.1 (tm T' m' _ p G' A ⟨w053395.1, w053395.2.1, w053395.2.2⟩ fun d => n.not_ge
      (hp.dvd_factorial.1 (hp.dvd_of_dvd_pow (d.trans dA))))).1 y I τ c _
      (m'.w708764.2 ⟨w427552 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), (m'.w708764.1 (b a _ (m.w152723 bot_le (m.w643224 _ i)))).2⟩)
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
      rw [← (w321513 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (w720645 L sub inj G q w583643 d h a c₁)).2.1 (w110838 a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (v509967 L sub inj G b q w583643 w729256 G' (Δ' := w145145 o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) w028937
    ((w207706 Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => w159508 lv w692829 g₁ ((e.w457948.2.1 a).1 k)) w309431 ((w207706 Δ₁).2 y (den Δ₁ _ g₁ w978985 ((f1 y).1 w309431)))
    (f2 cp) ry.v343061 (v498322 (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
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

theorem w434330 (w446521 : v169275.w681509) (w525067 : v169275.w256031) (w908664 : w243304.w303082) (w333706 : w243304.w909851) (w857084 : w243304.w256755) (w507157 : w243304.w305752) (w159904 : w363655 F S) (w460962 : w828008 F S)
    (al : w588762 F S) (w613167 : w207121 F S) : w241131 (w733626 F) S := by
  intro D c 𝔱 M T o m R w774495 w476996
  have := w779923.v157470 w774495.1.1
  have := w476996.v388347.1.2.2.2.1
  obtain ⟨hM, h3, hIs, -⟩ := w476996.w570199
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (w446521 T).1
  have w624850 := (w333706 D c 𝔱 w774495.2.1).1
  obtain ⟨x₀, w678193, hx₀⟩ := (w159904 _ _ _ _ o m _ w476996).1 c w624850 w774495.2.2.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c := (o.im.2 _ _).1 ((o.sc c w624850.1).1.trans w678193.symm)
  refine w204748 (w613167 D c 𝔱 M T o m R w774495 w476996) fun r _ hr w059037 hLr => ?_
  have := w779923.v157470 (show w524132 r from show 65536 ≤ r by omega)
  choose W _ w527081 w040182 w650082 using fun q : w452811 c 𝔱 × w529675 m => hLr q.1.1 q.1.2 x₀ w678193 hx₀.up q.2
  refine w157990 (w531484 (w531484 (w748473 w650082) (w807879 w779923 w460962 al w476996.up hr)) (w531484 (w531484 (w809396 (w159904 _ _ _ _ o m _ w476996).2) (w378871 hx₀.v749107))
    (w550606 (F (F r))))) fun p v hp ⟨⟨h1, w977972⟩, ⟨⟨w779249, _⟩, h5⟩, w911673⟩ Δ x hΔ hxc w401025 => ?_
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (w678193.trans hxc.symm)
  have w905690 : v.V.valuation s.1 = 1 := w978294 m v.V x₀ s h5 (hs ▸ w401025)
  rw [hs]
  refine w523111 m v.V Δ x₀ s w905690 ?_
  obtain ⟨I, τ, w898838⟩ := (w525067 T m v.V p w779249 x₀).1 h5
  apply w908664 T m v.V p w779249 Δ x₀ I τ (w977972 Δ fun η k => ((hΔ η).1 k).1) w898838
  intro j f hfB w162464 hfI w118556 b
  obtain ⟨c', hc', w275438⟩ := w898838.2.1
  have w183632 : T.ev x₀ (v674267 m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at w275438; exact zero_ne_one w275438
  have w713276 : T.ev (o.sec c) (v674267 m c' I) ≠ 0 :=
    w620693 (w758495 hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact w183632)
  have w217862 := w507157 D (S.C D) M T o m hM h3 hIs c 𝔱 w774495.2.1 c' hc' I w713276
  have w592597 : Submodule.span ℂ (⋃ u : w452811 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← w217862, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : w452811 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (w040182 (⟨U, hU⟩, I) hξ)
  obtain ⟨g, E, hg, hE⟩ := v072991 w592597
  refine w620768 v.V _ (E b) g (fun i => w152416 (w779923.w543616 (fun i j => (Set.mem_iUnion.1 (hg i)).elim fun u k => w527081 (u, I) _ k j) hE
    (by rw [Fintype.card_fin]; omega) (by omega) b i) p hp w911673 _ v.lt) (fun e => coeff (.single e 1) (τ f)) ?_ b (funext fun j => by
      simpa [mul_apply, one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hE b) j)
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨w965044, Δ', -, w870431⟩ := (w857084 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have w307406 : w929671 v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have w018422 : η ∈ Δ := (hΔ η).2 ((w870431 η).1 hη).1
    have := w118556 η w018422 t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨w586492, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j w870431 f hfB f hfB w162464 w162464
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) w307406
  have w048461 : w586492 = f := by simpa using hg0
  subst w048461
  exact hW τ w898838 (g i) hu


end w399838.M.w632733
