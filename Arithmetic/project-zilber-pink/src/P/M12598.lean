import P.M36625
import P.M44305
import P.M13139
import P.M05083
import P.M02019

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w175273.w915989
open w581521 w581521.w234091 w892357
open w810138 (w478944 w300491)
open w810138.F (v089376)
open w399838 (w123946 w265480)
variable {F : ℕ → ℕ} {S : w911996} {g M R n : ℕ}

theorem v708161 (a : w481439) (y : w281848) {c 𝒯 r} {𝔲 : w228282.Sub r} (hg : w228282.w767388 g M c 𝒯) (w894543 : 3 ∣ M) (𝒟 : w228282.v974137 g r M 𝔲) (B : w892357 g)
    {σ : ℂ ≃+* ℂ} (s1 : σ (w810138.w882505 M) = w810138.w882505 M) (s2 : σ ((S.C B.D).ζ M) = (S.C B.D).ζ M) (w624511 : σ ((S.C B.E).ζ 3) = (S.C B.E).ζ 3)
    (x : B.P r) (hx : x ∈ B.X r) : (∃ x', v089376 (B.X r) (w892357.w228768 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧
      ∀ x', v089376 (B.X r) (w892357.w228768 𝒟.θ ((S.C B.D).θ M)) σ x x' → ∃ u, (S.C B.E).w180751 σ (B.v687841 x) (B.v687841 x') u := by
  have M0 := hg.w441847.1
  obtain ⟨w925231, -⟩ := (S.C B.D).base M M0 w894543
  obtain ⟨T, -, -, c1⟩ := a.b.w094850 g r M M0 hg.w670872 σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 w894543 s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := w469259 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := w523322 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.v164908 h.2.1.1) (w925231.model.ne _ h.2.1.2)
    (w864450 (w203803 c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, w731638, e'⟩ := (w925231.sep p c2.2.1 _ h.2.1.2).1 h2
  have w110838 : ∀ T ∈ w228282.w982834 g r, w810138.w814753 M (w228282.v918804 T) = fun k => w228282.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have w731930 : w228282.v918804 w = w228282.v918804 T := by
    rw [(((a.l.w556812 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [w228282.v918804, w228282.v394629]
  obtain ⟨v, m1, w915672⟩ := w575726 a.G hg w894543 s1 (τ := w228282.v918804 x.1) (τ' := w228282.v918804 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine w864450 (y := w810138.w814753 M (w228282.v918804 T)) ?_ ?_
    · rw [w110838 _ hx.1, w110838 _ c1.2.1]; exact w399228 _ c1.2.2
    · rw [← w731930, w110838 _ g2.1, w110838 _ h.2.1.1, e]; exact w399228 _ ((((a.b.w860498 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨w879484, t1, t2⟩ := y.w606828 g _ _ _ B.w979631
  obtain ⟨u1, w066881, -⟩ := t2 σ _ _ v m1 w915672
  obtain ⟨z', w780697, w258653, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl w624511).1 (B.v687841 x) (w105584 hx)
  have w743280 := ((y.m0 _ (w964141 (S.C B.D)) σ _ _ u m).2.2.1 δ (w912113 w894543 w731638)).1
  rw [← e'] at w743280
  exact v227210 y B.w938532 (P := w964141 (S.C B.E)) (y.w603763 g _ _ _ B.w979631 w879484 t1 _ _) (y.pc _ _ _ (S.C B.D)) w066881 w743280 w258653
theorem w043570 (h : w056784.v080436 n g M) : 3 ∣ M :=
  (Nat.dvd_factorial three_pos (le_trans (by omega) (w299695.w633640 n (g + 65536)))).trans h.2
theorem w023577 (h : 0 < M) : w123946 (2 * M ^ 2) (w810138.w882505 M) := by
  have p : 0 < 2 * M ^ 2 := by positivity
  refine ⟨_, Polynomial.X_pow_sub_C_ne_zero p 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · refine le_trans ?_ (Int.ofNat_le.2 p)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp
  · have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero, w810138.w882505, w810138.ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
variable (w779923 : w265480 F) (nm : w399838.w451509 F S)
include w779923 nm
theorem w264657 (lv : w056784.v080436 n g M) {i : w529675 g M} (h : w837530.w863139 i R) :
    ∀ z ∈ ({w810138.w882505 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), w123946 (F R) z := by
  have b := h.2.1.1
  have l := (w299695.w633640 95 M).trans h.1.1.1
  rintro _ (rfl | rfl | rfl)
  · exact w837530.w802943 (w023577 lv.1) ((w399838.w693945.v665522 b (w399838.w693945.w220534 b (by decide)) (w399838.w693945.w857491 (j := 7) b (w399838.w693945.v381367 l)
      (w399838.w693945.w220534 b (by decide)))).trans (w779923.le R))
  · exact (nm.nm _ M R h.2.1 ⟨lv.1, w043570 lv, l⟩).ζ
  · exact (nm.nm _ 3 R h.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).ζ
theorem w514789 (a : w481439) (y : w281848) (w113447 : w228282.w928204 8) : w837530.w536742 F S := fun g M lv i _ R h σ s x x' c => by
  obtain ⟨_, _, hg⟩ := w113447 g M lv
  have k := fun z u => s z (w264657 w779923 nm lv h z u)
  exact (v708161 a y hg (w043570 lv) i.𝒟 i.B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) x c.1).2 x' c
theorem w249577 (a : w481439) (y : w281848) (w113447 : w228282.w928204 8) : w837530.w536742 (w399838.w733626 F) S := fun g M lv i f R h σ s =>
  w514789 w779923 nm a y w113447 g M lv i f R h σ fun z u => s z (w837530.w802943 u (w837530.w805401 (m := 1) (n := 99) w779923 (by norm_num) R))
theorem w933047 (a : w481439) (y : w281848) (w391106 : w573373) (l1 : w436873) (fl : w399838.K.w663842) (w113447 : w228282.w928204 n) (al : w740358.w809032 n)
    (lv : w056784.v080436 n g M) {i : w529675 g M} (f : w417289 S i) : ∃ f' : w417289 S i, ∀ R, w837530.w863139 i R → w123946 (F (F R)) f'.ζ := by
  classical
  by_cases ex : ∃ R, w837530.w863139 i R
  swap
  · exact ⟨f, fun R h => (ex ⟨R, h⟩).elim⟩
  have h := Nat.find_spec ex
  obtain ⟨-, -, ζ, w617143, w020316, -, w209388, -⟩ := fl _ _ (h.2.1.1.trans (w837530.w576097 w779923 _).le) (w264657 w779923 nm lv h)
  refine ⟨⟨f.𝒯, ζ, f.model, ⟨f.spec.1, f.spec.2, f.spec.3, fun σ s p hp => ?_, f.spec.5⟩, (w020316.tower_top (A := ℚ)).isAlgebraic,
    f.orbit, f.arith⟩, fun R u => w837530.w802943 w617143 (((w837530.w599283 (by norm_num) _).trans (w779923.le _)).trans
      (w779923.mono (w779923.mono (Nat.find_min' ex u))))⟩
  have k : ∀ z ∈ ({w810138.w882505 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), σ z = z := fun z u => by
    obtain ⟨q, -, -, rfl⟩ := w209388 z u
    exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) s)
  obtain ⟨r, 𝔲, 𝒟, B⟩ := i
  obtain ⟨_, _, hg⟩ := w113447 g M lv
  have w894543 := w043570 lv
  replace al := al g M lv r 𝔲 𝒟 w894543 B _ _ _ ((S.C B.D).base M lv.1 w894543).1
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, w892357.w668408 l p → w892357.w496948 l p := fun h => ((L2 _ _).1 h).1
  obtain ⟨T, u, m, c1⟩ := a.b.w094850 g r M lv.1 hg.w670872 σ (k _ (.inl rfl)) p.1 hp.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ lv.1 w894543 (k _ (.inr (.inl rfl)))
  obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
  have c0 := w469259 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
  obtain ⟨w, n⟩ := (v708161 a y hg w894543 𝒟 B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) p hp).2 _ c0
  have w456038 := (L1 p hp).2.2.2
  have w475049 := (L1 _ c0.2.1).2.2.2
  rw [(a.b.w878281 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (w391106 S B.E σ _ _ w n).1, ← w456038] at w475049
  exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel w475049).trans
    (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
end w175273.w915989
