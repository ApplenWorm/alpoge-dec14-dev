import P.M01524
import P.M15348
import P.M54618

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w882884
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.v169275.P w581521.w243304 w581521.w243304.Q
open w581521.w234091.v747052 (w418333)
open w581521.w234091 (w277309 w608540 w125699 w917721 w587449 w825642 w964141)
open w933418 (v921748 w940399 Eqv w524132 v159054)
open w572068 (v549765 w710034)
variable {D : w063846} {p M : ℕ} {γ : w473129 D.n} {δ β : w427199 D.n ℚ}
theorem w314862 {ℱ : ℕ → ℕ} (S : w911996) (cn : w399838.M.w069206 ℱ) : w399838.M.w986006 ℱ S := by
  classical
  intro D C M T o m R z₀ c 𝔱 w007793
  have is := z₀.is
  refine w399838.M.w157990 (cn D c 𝔱 M R w007793 z₀.v836415) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (w160604 is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact w083399 b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (w160604 is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem w040037 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (w072722 : w909851) (en : w399838.M.w612598 ℱ) (w774495 : w399838.M.w363655 ℱ S) (w331580 : w399838.M.w453791 ℱ) (w249014 : w399838.M.w481760 ℱ S)
    (w553964 : w399838.M.w256755 ℱ S) (mk : w399838.M.w692771 ℱ S) (rec : w399838.M.w220669 ℱ S) (w895915 : w399838.M.w557007 ℱ S) : w399838.M.w597563 (w399838.w733626 ℱ) S := by
  rintro D c 𝔱 _ T o m R w007793 z₀ rfl
  obtain ⟨M0, w654583, is, -⟩ := z₀.w570199
  have := w983202.v157470 w007793.1.1
  have w641148 := w007793.2.1
  obtain ⟨x₀, rfl, xs⟩ := (w774495 D _ 3 T o m R z₀).1 c (w072722 D c 𝔱 w641148).1 w007793.2.2.1
  have r := xs.v343061
  obtain ⟨E, ev⟩ := w320543 w983202 f670928 e2 w317680 en w774495 w553964 mk z₀
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (rec D (S.C D) _ 𝔱 R rfl w007793).1.2 (w895915 D _ 𝔱 3 T o m R w007793 z₀))
    (w399838.M.w531484 (w399838.M.w575378 ev) (w252324 w983202 w331580 w249014 z₀.up xs (w072722 D _ 𝔱 w641148).1 (w399838.M.w763140 w007793.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, w368920⟩, ev, fx⟩ δ x y i ty w322294 w617143 pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.w553964 N j k
  have F' : w335949 v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ w322294 w617143
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((w105710 hp ev.w042049).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← w322294] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (w501846 ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (w368920 N j A k l)
  obtain ⟨γ, d, d'⟩ := (w160604 is).1 b.1
  obtain ⟨γ', f, f'⟩ := (w160604 is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (w977447 hp k)) (pow_pos hp.pos j)
  have w617143 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, w188269, n₂, c⟩ := (w964141 (S.C D)).tot _ σ _ _ u₀ w617143 (Dvd.intro _ rfl) n₀ _ (w309754 (g • y))
  obtain ⟨β, q, rfl, c'⟩ := w355095 n₂ (w019438 d' y ▸ w840864 n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (w941702 ev.P ev.i l) _ x₂ w188269 n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (w558391.w263381 (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := w072620 is q
  have e : w277309 β.1 * o.mat δ * w277309 γ.1 = w277309 (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, w418333, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.w774495 N j A k l (w368920 N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.w067924] using w032800 L r cg⟩
  rw [w019438 r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← w354353, ← w354353, e] at sp
  have w412269 := w991668 ev.P ev.i γ d (w950208 ev.P ev.i (w340137 ev.P ev.i β.1 rc) (w418333 β.1 _ ▸ w478941 ev.P ev.i (w125699
    (w917721 (c' _ z0) (w587449 w608540 (w917721 (w555095 n₂ _ _ w617143 (Dvd.intro_left _ rfl)) (w917721 (w825642 (Dvd.intro_left _ rfl) c)
      (w125699 (w555095 n₀ _ _ w617143 (Dvd.intro_left _ rfl))))))))))
  rw [← w418333, Units.inv_mul_cancel_right, e] at w412269
  exact ⟨_, mul_mem q f, by rwa [← w149260, ← w354353], (w445694 ev.P ev.i hp (Nat.mul_pos three_pos (w977447 hp k)) (w555095 n)).1 w412269⟩
theorem w098196 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w779923 : w681509) (n1 : w966260) (al : w399838.M.w588762 ℱ S) (hb : w399838.M.w986006 ℱ S) (w557745 : w399838.M.w943397 ℱ S) (w774495 : w399838.M.w363655 ℱ S) (w553964 : w399838.M.w256755 ℱ S)
    (w374330 : w399838.M.w828008 ℱ S) : w399838.M.w240465 (w399838.w733626 ℱ) S := by
  intro D C M T o m R z₀ c 𝔱 r w007793 rec w460362 _ den
  have := w983202.v157470 w007793.1.1
  have := w007793.1.2.1.1
  have w641148 := w007793.2.1
  obtain ⟨Δ, -, w305798, -⟩ := (w553964 D C M T o m R z₀).1 r M ⊤
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 den (w399838.M.w531484 (hb D C M T o m R z₀ c 𝔱 w007793) (w557745 D C M T o m R z₀ c 𝔱 w007793 rec))) (w399838.M.w575378 (w399838.M.w675419
    (w399838.M.w675419 (w399838.M.w663470 al z₀.eq w007793.1) (w374330 D C M T o m R z₀)) (w399838.M.w675419 (w774495 D C M T o m R z₀).2 (w399838.M.w736680 (w399838.M.w336578 w983202 R D.n w460362.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, w557745⟩, ⟨w236842, w374330⟩, w774495, al⟩ δ x I τ ty w322294 w022064 w130284
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, w322294, w361862 w641148.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.w096560 (δ • x)
  obtain ⟨Φ, b⟩ := (w779923 T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (w558391.w395293 s _ i).symm, ← e]
    exact div_mem (w022064 i) (mem_algebraicClosure_iff.2 (by simpa only [w001073, inv_inv] using w558391.w873009 w022064 (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p w774495.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm w130284 w022064 (den Δ x w305798 w322294 w130284.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((w305798 η).1 l).1
  have q := w105710 hp (w619242 al j)
  have k := w374330 w236842 _ q (.inl (w619242 al j))
  obtain ⟨η', h', a⟩ := w557745 δ η x _ ty w322294 w022064 q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 w130284.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem w637514 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w842588 : w256031) (ub : w803620) (fg : w006957) (w971534 : w995858) (w072722 : w909851) (al : w399838.M.w588762 ℱ S) (hb : w399838.M.w986006 ℱ S) (st : w399838.M.w296086 ℱ S)
    (w331580 : w399838.M.w597563 ℱ S) (w236842 : w399838.M.w240465 ℱ S) (w774495 : w399838.M.w363655 ℱ S) (fx : w399838.M.w453791 ℱ) (w553964 : w399838.M.w256755 ℱ S) (w374330 : w399838.M.w828008 ℱ S) (rec : w399838.M.w220669 ℱ S) (w807418 : w399838.M.w241131 ℱ S) :
    w399838.M.w824036 (w399838.w733626 ℱ) S := by
  rintro D c 𝔱 _ T o m R w007793 z₀ rfl
  obtain ⟨M0, w654583, is, -, _⟩ := z₀.w570199
  have := w983202.v157470 w007793.1.1
  have w641148 := w007793.2.1
  obtain ⟨x, i, rfl, xs, z⟩ : ∃ x i, o.pr x = c ∧ w399838.M.w220291 m (ℱ (ℱ R)) x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (w774495 D _ 3 T o m R z₀).1 c (w072722 D c 𝔱 w641148).1 w007793.2.2.1
    obtain ⟨i, n⟩ := m.w096560 x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (w782745 _ x).trans a, .v376620 fun l => (w558391.w395293 _ x l).symm ▸
      w983202.w939312 (w399838.w060607.w128281 (b.v599770 i)) (b.v599770 l), (w558391.w395293 _ x i).trans (inv_mul_cancel₀ n)⟩
  have w022064 := xs.v343061
  obtain ⟨r, -, w460362, -, w072722, den⟩ := fx.ex (w807418 D _ 𝔱 3 T o m R w007793 z₀) (ℱ R)
  have := w983202.mono w072722
  obtain ⟨Δ, -, w305798, -⟩ := (w553964 D _ 3 T o m R z₀).1 r 3 ⊤
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w531484 den (w236842 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r w007793.up (rec D _ _ 𝔱 R rfl w007793).up w460362 (by omega) den.up))
    (w399838.M.w531484 (hb D _ 3 T o m R z₀ _ 𝔱 w007793) (w399838.M.w531484 (st D (S.C D) _ 𝔱 R rfl w007793) (w331580 D _ 𝔱 3 T o m R w007793 z₀ rfl)))) (w399838.M.w575378 (w399838.M.w675419
    (w399838.M.w675419 (w399838.M.w663470 al rfl w007793.1) (w374330 D _ 3 T o m R z₀)) (w399838.M.w675419 (w774495 D _ 3 T o m R z₀).2 (w399838.M.w675419 (w399838.M.w736680 (w399838.M.w336578 w983202 (ℱ (ℱ R)) D.n w460362.pos))
      (w399838.M.w736680 xs.v749107)))))) ?_
  rintro p v hp ⟨⟨⟨den, w059037⟩, hb, st, w331580⟩, ⟨w236842, w374330⟩, w774495, al, pt⟩ δ ty
  obtain ⟨I, τ, w130284⟩ := (w842588 T m v.V p w774495.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := w059037 δ x I τ ty rfl w022064 w130284
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => w331580 δ x y i ty rfl z c.1
    (fg T m v.V p w774495.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p w774495.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (w774495.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x w305798 rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((w305798 η).1 l).1
    have := (((w374330 w236842 _ (w105710 hp (w619242 al j)) (.inl (w619242 al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).v791575 u
    exact w891295 (m.w321603 this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, w978985⟩ := (w774495.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← w782745 t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ w978985 ((f2 _ w978985).1 un)
  obtain ⟨γ, q, e⟩ := (w160604 is).1 a
  replace w971534 := fun y' => w971534 D _ 3 T o m M0 w654583 is rfl p v _ y' hp w978985
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (w971534 _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (w160604 is).1 (d β l ((w971534 _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩
end w581521.w882884
namespace w581521.w882884
open Matrix w581521.L w581521.w397618 w581521.v169275.P w581521.w243304 w581521.w243304.Q w581521.w933418.w959494
open w581521.w234091 hiding k
open w933418 (v921748 w940399 Eqv w524132 v159054 v083616)
open LT.A (w369817 w442634 w532108)
variable {D : w063846} {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {δ : w427199 D.n ℚ}
theorem w427209 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) {R} (B : w399838.w524132 R) {a : ℂ} (h₀ : w399838.w123946 R a) : w399838.M.w912200 (ℱ R) fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  have := w983202.v157470 B
  have h := w399838.M.w039467 h₀
  refine w399838.M.w423463 (w399838.M.w675419 (w399838.M.w288929 h₀) (w399838.M.w376479 fun b : {b : ℂ // w399838.w123946 R b} => w399838.M.w288929 (w399838.w060607.w128281 (w983202.w392811 b.2 h₀))))
    fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := w620971 hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (w768150 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (w768150 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := v599491.2 ((v599491.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((v599491.1 this).resolve_right fun z => z (k ⟨σ a, (w399838.K.v783589.w085240 R a h₀).2.2.2.1 σ⟩))
theorem w274562 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) {R} (B : w399838.w524132 R) : w399838.M.w053045 (ℱ R) fun _ v => ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → ∀ a ∈ w399838.M.w976467 R, σ a = a :=
  w399838.M.w157990 (w399838.M.w531484 (w399838.M.w373280 R) (w399838.M.w575378 (w399838.M.w376479 fun a : {a : ℂ // w399838.w123946 R a} => w427209 w983202 B a.2))) (fun _ _ _ ⟨s, h⟩ σ k =>
    w399838.M.w095633 fun a t => (h ⟨a, t⟩).2 σ k (s _ (w399838.M.w355405 t) (h ⟨a, t⟩).1)) (max_le (w983202.m768693 R) le_rfl)
theorem w154108 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (fn : w365847) (w482155 : w700457) (w072722 : w909851) (cn : w399838.M.w069206 ℱ) (w249014 : w399838.M.w481760 ℱ S) : w399838.M.w296086 (w399838.w733626 ℱ) S := by
  intro D C c 𝔱 R e₀ w007793
  have := w983202.v157470 w007793.1.1
  have w641148 := w007793.2.1
  have fx := w249014.at e₀ w007793.1 w399838.M.w043570 (w072722 D c 𝔱 w641148).1 w007793.2.2.1
  refine w399838.M.w157990 (w399838.M.w531484 (cn D c 𝔱 3 R w007793 w399838.M.w043570) (w274562 w983202 (show 65536 ≤ ℱ R by omega))) ?_
  rintro p v hp ⟨cn, w331580⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (w083399 (w083399 h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (w331580 σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (v674970 D (w964141 C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (v674970 D (w964141 C) σ _ _ u n).1
  have m₁ := w840864 n a
  have m₂ := w840864 n'' (inv_mem a')
  rw [← w149260, ← w354353, ← mul_assoc, (w745033 γ').1, one_mul, w354353, w149260, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (w964141 C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := w581521.w701186.v481252 fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (w665273 w482155 w641148 n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using w587449 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := w355095 m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := w355095 n₃ m₂
  replace e₁ := w254000 e₁
  replace e₂ := w254000 e₂
  rw [w394899 (w555095 n₂) (w555095 n₃)] at l
  rw [w394899 (w555095 n) (w555095 n'')] at li
  simp only [w001372, w302944] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, w230366 ?_⟩
  rw [← mul_one (w693447 β), ← w'.i, ← mul_assoc, ← li, w700150, w700150, w700150, w700150, ← mul_assoc (v080706 u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (v080706 r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (w693447 (w277309 γ⁻¹.1)), ← w700150, (w745033 γ).1, w035830,
    one_mul, w'.i, mul_one]
end w581521.w882884
namespace w581521.w882884.w915899
open Matrix w581521.w397618 w581521.w243304 w581521.L
open w933418 (v921748 w940399 Eqv w524132 w277309 v083616 v159054 v261831)
open w234091 (w966720 v080706 w693447 w001372 w302944 w254000 w762015 w490111 w545402 w394899 w700150 w035830 w230366)
theorem w849157 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (fn : w365847) (ex : w572068.w688226) (w072722 : w909851) (cn : w399838.M.w069206 ℱ) (w331580 : w399838.M.w453791 ℱ) (w249014 : w399838.M.w481760 ℱ S) (nm : w399838.M.w050441 ℱ S) :
    w399838.M.w943397 (w399838.w733626 ℱ) S := fun D C M T o m R z₀ c 𝔱 w007793 r => by
  obtain ⟨M0, w654583, is, _, -⟩ := z₀.w570199
  have := w983202.v157470 w007793.1.1
  have b := w007793.2.1
  have k := w249014.at z₀.eq w007793.1 z₀.v836415 (w072722 D c 𝔱 b).1 w007793.2.2.1
  have fx : w399838.M.w053045 (ℱ (ℱ R)) fun p v => ∀ σ, w335949 v.V p σ → σ (C.ζ M) = C.ζ M ∧ ∀ a ∈ w399838.M.w976467 (ℱ R), σ a = a :=
    w399838.M.w157990 (w399838.M.w531484 (w399838.M.w373280 (ℱ R)) (w399838.M.w809396 (w331580.v817048 (ℱ R)))) fun _ _ _ h σ s =>
      ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (w399838.M.w355405 (nm D C R z₀.eq w007793.1 M z₀.v836415).ζ), h.2 σ (.inr ⟨h.1, s⟩)⟩
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 fx (w399838.M.w550606 M)) (w399838.M.w531484 r.1.2 (cn D c 𝔱 M R w007793 z₀.v836415)))
    fun p v hp ⟨⟨fx, w641148⟩, rc, hh⟩ δ η x d ty e w425014 co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 w654583 (fx σ s).1
  obtain ⟨z, w, w383109, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := w783540 fn h mu w383109
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' w641148 hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := w104452 (w104452 (w300222 q (w991203.1 h').2.2.2.2.1.choose_spec (w991203.1 h).2.2.2.2.2.choose_spec)
    (w092154 h h' (w555095 mu) (w555095 w383109) l M0)) (w418969 g)
  obtain ⟨t, ht⟩ := w644741 (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ w383109 g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, w060461]
    exact ⟨w597554 hp v co h' (w991288 h) (hh _ ty).1.1 q, w086039 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, w840396 h, mul_one]⟩
  · have := m.w873009 w425014 (T.ρ η⁻¹ (m.z i))
    rwa [← T.w231077 η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
end w581521.w882884.w915899
