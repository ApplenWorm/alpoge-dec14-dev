import P.M75136
import P.M72457
import P.M63792

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w882884
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.v169275.P w581521.w243304 w581521.w243304.Q
open w581521.w234091.v747052 (w418333)
open w581521.w234091 (w277309 w608540 w125699 w917721 w587449 w825642 w964141)
open w933418 (v921748 w940399 Eqv w524132 v159054)
open w572068 (v549765 w710034)
variable {D : w063846} {p M : ℕ} {γ : w473129 D.n} {δ β : w427199 D.n ℚ}

theorem w745033 (γ : w473129 D.n) : w277309 γ⁻¹.1 * w277309 γ.1 = 1 ∧ w277309 γ.1 * w277309 γ⁻¹.1 = 1 :=
  ⟨by rw [← w418333, Units.inv_mul, w086039], by rw [← w418333, Units.mul_inv, w086039]⟩
theorem w578897 (h : γ ∈ D.w499190 M) : w940399 D D 1 (w277309 γ.1) := ⟨one_pos, (w508714 h).choose_spec.2.1, w277309 γ⁻¹.1, (w508714 (inv_mem h)).choose_spec.2.1,
  (w745033 γ).1, (w745033 γ).2, fun i j => by simp⟩
theorem w083399 (b : β ∈ v549765 D p M δ) (h : γ ∈ D.w499190 M) : w277309 γ.1 * β ∈ v549765 D p M δ ∧ β * w277309 γ.1 ∈ v549765 D p M δ := by
  obtain ⟨a, b, d, η, η', c, k, k', e⟩ := b
  have q : Eqv p M (w277309 γ.1) 1 := w086039 (n := D.n) ▸ w418969 (w751940 h)
  exact ⟨⟨one_mul p ▸ w830886.w138600 (w578897 h) a, w830886.w043492 q b, d, η, _, c, k, one_mul d ▸ w830886.w138600 (w578897 h) k', by rw [mul_assoc, e, mul_assoc]⟩,
    mul_one p ▸ w830886.w138600 a (w578897 h), w830886.w043492 b q, d, _, η', c, one_mul d ▸ w830886.w138600 (w578897 (inv_mem h)) k, k', by
      rw [mul_assoc, ← mul_assoc (w277309 _), (w745033 γ).2, one_mul, e]⟩
theorem w521748 : w145021 := by
  classical
  intro _ cn D C M T o m M0 w654583 is c 𝔱 w641148
  refine w157990 (cn D c 𝔱 M w641148 M0 w654583) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (w160604 is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact w083399 b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (w160604 is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem w618986 {ι : Type} [Fintype ι] {V : ValuationSubring ℂ} {a b : ι → ℂ} (h : ∀ i, a i ∈ V ∧ b i ∈ V ∧ V.valuation (a i - b i) < 1) :
    V.valuation (∏ i, a i - ∏ i, b i) < 1 := by
  have := Finset.prod_induction (s := Finset.univ) (fun i => (a i, b i)) (fun q => q.1 ∈ V ∧ q.2 ∈ V ∧ V.valuation (q.1 - q.2) < 1)
    (fun x y u v => ⟨mul_mem u.1 v.1, mul_mem u.2.1 v.2.1, by
      convert V.valuation.map_add_lt (w582571 u.1 v.2.2) (small u.2.2 v.2.1) using 2
      simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩) ⟨one_mem _, one_mem _, by simp⟩ fun i _ => h i
  simpa only [Prod.fst_prod, Prod.snd_prod] using this.2.2
theorem w268451 : w995858 := by
  classical
  rintro D C _ T o m - - is rfl p v x x' hp pt
  obtain ⟨a, e, w644741, -, χ⟩ := is.w644741
  simp only [w221738] at w644741
  have k : ∀ y i, C.θ 3 (o.pr y) i ≠ 0 → ∀ l, T.ev y (m.z l) = T.ev y (m.z (e.symm fun _ => i)) *
      ∏ j, C.θ 3 (o.pr y) (e l j) / C.θ 3 (o.pr y) i := fun y i n l => by
    obtain ⟨s, h⟩ := w644741 y
    simp only [h, Equiv.apply_symm_apply, Finset.prod_div_distrib, mul_assoc]
    rw [mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n)]
  refine ⟨fun ⟨_, u, h⟩ => ?_, fun ⟨i, c, c', h⟩ => ⟨pt, T.ev x (m.z (e.symm fun _ => i)) ^ p / T.ev x' (m.z (e.symm fun _ => i)), fun l => ?_⟩⟩
  · obtain ⟨c, c1, c2⟩ := (w558391.w074953.1 pt).2
    obtain ⟨l, l1⟩ := w558391.v928440 c1
    obtain ⟨i, i0, w674330⟩ := v563462 v.V (C.θ 3 (o.pr x)) ⟨e l 0, fun z => (w626910.1 (c2 l l1)).1 (by
      obtain ⟨s, h⟩ := w644741 x
      rw [h, Finset.prod_eq_zero (Finset.mem_univ 0) z, mul_zero])⟩
    have q := fun l r => w262505 (pt.1 _) (prod_mem fun j _ => w674330 (e l j)) (k x i i0 l ▸ c2 l r)
    have u1 := w305471 (by rw [map_pow, (q l l1).1, one_pow]) (h (e.symm fun _ => i))
    have w399631 : C.θ 3 (o.pr x') i ≠ 0 := fun z => (w626910.1 u1).1 (by obtain ⟨s, h⟩ := w644741 x'; simp [h, z])
    have f : ∀ j, v.V.valuation (C.θ 3 (o.pr x') j / C.θ 3 (o.pr x') i - (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) ^ p) < 1 := fun j => by
      have := h (e.symm (Fin.cons j fun _ => i))
      rw [k x i i0, k x' i w399631] at this
      simp only [Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, div_self i0, div_self w399631, Finset.prod_const_one,
        mul_one] at this
      rw [← w747653 u1]
      convert v.V.valuation.map_sub_lt this (small (h (e.symm fun _ => i)) (pow_mem (w674330 j) p)) using 2
      ring
    obtain ⟨A, A1, A2⟩ := ((χ c).1 c1).2
    have t : ∀ j ∈ A, v.V.valuation (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) = 1 := fun j r => by
      obtain ⟨l, r', n, rfl⟩ := A2 j r
      have := (q l r').2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)] at this
      exact (w262505 (w674330 _) (prod_mem fun j _ => w674330 _) this).1
    exact ⟨i, ⟨w309754 x, i0, w674330, A, A1, t⟩, ⟨w309754 x', w399631, fun j => by simpa using add_mem (w424625 (f j)) (pow_mem (w674330 j) p), A, A1,
      fun j r => w305471 (by rw [map_pow, t j r, one_pow]) (f j)⟩, f⟩
  obtain ⟨n, n0⟩ := m.w096560 x'
  rw [k x i c.2.1 l, k x' i c'.2.1 l, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul (k x' i c'.2.1 n ▸ n0)), mul_pow, ← mul_sub,
    ← Finset.prod_pow]
  exact w582571 (pow_mem (pt.1 _) p) (w618986 fun j => ⟨c'.2.2.1 _, pow_mem (c.2.2.1 _) p, h _⟩)
theorem w000942 (f670928 : w240050.w612598) (e2 : w240050.w348088) : w189368 := by
  rintro _ _ w317680 w774495 w331580 w249014 w072722 w553964 mk rec w895915 S al D c 𝔱 _ T o m w641148 M0 w654583 is rfl
  obtain ⟨x₀, rfl, r⟩ := (w774495 D _ 3 T o m M0 w654583 is).1 c (w072722 D c 𝔱 w641148).1
  obtain ⟨E, ev⟩ := w448947 f670928 e2 w317680 w774495 w553964 mk is
  refine w157990 (w531484 (w531484 (rec D (S.C D) _ 𝔱 ⟨S⟩ w641148).1.2 (w895915 S al D _ 𝔱 3 T o m w641148 M0 w654583 is))
    (w531484 (w575378 ev) (w035235 w331580 w249014 is r (w072722 D _ 𝔱 w641148).1).2)) ?_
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
theorem w361862 {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} (h : c ∈ w398963 𝔱) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) : v159054 (D' := D) δ c = c :=
  (Submodule.span_le.2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm.trans (congrArg (Rat.cast : ℚ → ℝ) (congrFun (k a r) i))) :
      w398963 𝔱 ≤ LinearMap.eqLocus (δ.map (Rat.cast : ℚ → ℝ)).mulVecLin .id) h
theorem w404101 (S : w911996) (al : ∀ S, w933418.w588762 S) : w572068.w820824 := fun D C => by
  classical
  simpa only [Function.update_self] using w663470 (al ⟨Function.update S.C D C⟩) D
theorem w893470 (w779923 : w681509) : w298028 := by
  intro n1 hb w557745 w236842 w774495 w553964 w374330 D C M T o m M0 w654583 is c 𝔱 r w641148 rec w460362 _ den
  obtain ⟨Δ, -, w305798, -⟩ := (w553964 D C M T o m M0 w654583 is).1 r M ⊤
  refine w157990 (w531484 (w531484 den (w531484 (hb D C M T o m M0 w654583 is c 𝔱 w641148) (w557745 D C M T o m M0 w654583 is c 𝔱 w641148 rec))) (w575378 (w675419
    (w675419 (w236842 D C) (w374330 D C M T o m M0 w654583 is)) (w675419 (w774495 D C M T o m M0 w654583 is).2 (w736680 (w336578 D.n w460362.pos)))))) ?_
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
theorem w145165 : w329757 := by
  rintro w124419 w842588 ub fg hb st w971534 w331580 w236842 w774495 fx w072722 w553964 w374330 rec w807418 - S al D c 𝔱 _ T o m w641148 M0 w654583 is rfl
  obtain ⟨x, i, rfl, w022064, z⟩ : ∃ x i, o.pr x = c ∧ m.v542217 w340002 x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (w774495 D _ 3 T o m M0 w654583 is).1 c (w072722 D c 𝔱 w641148).1
    obtain ⟨i, n⟩ := m.w096560 x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (w782745 _ x).trans a, fun l => (w558391.w395293 _ x l).symm ▸ mul_mem (inv_mem (b i)) (b l),
      (w558391.w395293 _ x i).trans (inv_mul_cancel₀ n)⟩
  obtain ⟨r, -, w460362, w080042, den⟩ := fx.2 _ (w807418 S al D _ 𝔱 3 T o m w641148 M0 w654583 is) 3 M0
  obtain ⟨Δ, -, w305798, -⟩ := (w553964 D _ 3 T o m M0 w654583 is).1 r 3 ⊤
  refine w157990 (w531484 (w531484 (w531484 den (w236842 D _ 3 T o m M0 w654583 is _ 𝔱 r w641148 (rec D _ _ 𝔱 ⟨S⟩ w641148) w460362 w080042 den))
    (w531484 (hb D _ 3 T o m M0 w654583 is _ 𝔱 w641148) (w531484 (st D (S.C D) _ 𝔱 w641148) (w331580 S al D _ 𝔱 3 T o m w641148 M0 w654583 is rfl)))) (w575378 (w675419
    (w675419 (w663470 al D) (w374330 D _ 3 T o m M0 w654583 is)) (w675419 (w774495 D _ 3 T o m M0 w654583 is).2 (w675419 (w736680 (w336578 D.n w460362.pos))
      (w736680 ((w124419 T m m).2 x w022064))))))) ?_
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
