import P.M75002
import P.M68469
import P.M44305
import P.M94266
import P.M54975
import P.M78705

set_option autoImplicit false
noncomputable section
namespace w837530.C
open w581521 w175273 w175273.w892357 MvPolynomial Filter Topology w399838 w399838.v999912
open w810138 (w300491)
open w810138.w468798 (sym w074208 w612121 w809892 w339855 w401125 w620206)
open w299695.w061498 (w927711 w789916 w954601 w347708)
open w056784.C.w008321 (v655071 w360852 w768645 w387751)
open w581521.N.w082629 (w808087 w499379)
variable {g r M n Z b : ℕ} {B : w892357 g} {κ : Type} {θ : w295602 B.D.n ℝ → κ → ℂ} {𝔉 : w295602 B.D.n ℝ → Prop}

theorem w031905 : w056596 fun 𝔉 c => v834915 r M B θ 𝔉 n c where
  un ι _ 𝔉 c k h hk e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := by
    obtain ⟨i, T', u, w, x⟩ := w228282.N.w546767 (fun _ : ι => (c : ℝ)) (fun i p => 𝔉 i p.2) (fun p m => (hT p m).2.1)
      ((mul_le_mul_of_nonneg_right (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right c hk)
        (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)
    obtain ⟨p, m, p', m', k⟩ := h i e ι' L β Y T' v f Q e0 e1 c1 y hf hQ (fun p m => ⟨(hT p (u m)).1, w p m, (hT p (u m)).2.2⟩) x
    exact ⟨p, u m, p', u m', k⟩
  up _ _ _ _ h u l e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := h e ι' L β Y T v f Q e0 e1 c1 y hf hQ
    (fun p m => ⟨(hT p m).1, u _ (hT p m).2.1, (hT p m).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)

theorem w458914 [Fintype κ] (w364621 : w510821.w549130) (coe : w056784.C.w264051) (w482889 : w056784.C.w144527) (w030712 : w810138.w468798.w710860) (w721814 : w746444) (w113447 : w299695.w767388 (g + 1) M b)
    (h1 : b ≤ Z) (h2 : g + r ≤ Z) (h3 : n ≤ Z) (w654880 : w524132 Z) (ce : w823596 B.D θ Z 𝔉) : v834915 r M B θ 𝔉 n (A 22 Z) := by
  classical
  intro e ι w915273 β _ Y S v f Q he en w301920 hY hf hQ hS hc
  have w055909 := w299695.w933413.w638166
  obtain ⟨a, w627666, w, u, w247127, w187560, w850106⟩ := ce
  obtain ⟨I, _, _, L₀, τ, z, s, c1, c2, w915672, w905775, w383179, w550517, w548892, w421463⟩ := w721814 g r a M b (A 1 Z) w113447 (w693945.v381367 h1) (w693945.ad (j := 0) w654880 h2 w627666)
  rw [w693945.w400815] at c1 c2 w915672 w548892 w421463
  obtain ⟨L, l1, w079641, w166225, w285968, w924829⟩ := w850106 I L₀ z _ _ (w693945.v381367 le_rfl) w915672 c2
  rw [w693945.w400815] at w079641 w166225 w285968 w924829
  have w277002 : A (9 + 1) Z ≤ A 16 Z := w693945.w743159 (by decide)
  have w747348 : 16 ≤ A 16 Z := w693945.w220534 w654880 (by decide)
  have w583709 : 2 * (n * (A 16 Z + A 16 Z)) ≤ A 19 Z := w693945.v665522 w654880 (w693945.w220534 w654880 (by decide)) (w693945.v665522 w654880 (w693945.v381367 h3) (w693945.ad w654880 le_rfl le_rfl))
  have w462446 : n + A 16 Z ≤ A 19 Z := w693945.ad w654880 (w693945.v381367 h3) (w693945.w743159 (by decide))
  have w810668 : w920401.w731930 (Fintype.card ι + (20 + 7) + 11) (A 19 Z) ≤ A 22 Z := by
    rw [← w299695.w284523, w693945.w160126 (j := 21)]
    exact (w837530.w470592 _ _).trans (ack_le_ack (by decide) (w693945.ad w654880 (w693945.w743159 (by decide))
      (le_trans (by omega) (w693945.ad w654880 (w693945.v381367 h3) (w693945.w220534 w654880 (show 38 ≤ _ by decide))))))
  obtain ⟨K, hK⟩ := w299695.w933413.w305216 I L _ _ w747348 (by decide) w079641 w166225
  obtain ⟨F, f1, f2⟩ := w299695.C.w446852 (Set.range f)
  obtain ⟨F', w087246, w105579⟩ := w299695.C.w446852 (Set.range Q)
  have w419095 : ∀ t, sym (w074208 (τ t)) = τ t := fun t => w809892 (w383179 t).1.1
  choose k w303567 w824431 using fun n' : F => show ∃ k ≤ n, n'.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n'.2
    exact hj ▸ (hf j).1
  have w470490 : ∀ x ∈ w720778 a, ∀ T (P : F), eval (w228768 (w228282.co M) θ ((T, w x) : B.P r)) P.1 = 0 ↔
      eval (fun i => w228282.co M T i.1 * u x i.2) P.1 = 0 := fun x m T P => by
    obtain ⟨c, c0, q⟩ := (w187560 x m).2.2.2.1
    rw [show w228768 (w228282.co M) θ ((T, w x) : B.P r) = fun i => c * (w228282.co M T i.1 * u x i.2) from funext fun i => by
      rw [w228768, q]; exact mul_left_comm _ _ _, w299695.C.w145791 (w824431 P), mul_eq_zero_iff_left (pow_ne_zero _ c0)]
  choose! tt ht using fun p hp => show ∃ t, ((τ t, w (z t)) : B.P r) = p from
    let ⟨x, m, q⟩ := w247127 _ (hS p hp).2.1
    let ⟨t, t1, t2⟩ := w550517 _ (hS p hp).1 x m
    ⟨t, Prod.ext t1 ((congrArg w t2).trans q)⟩
  have a1 : ∀ ξ, AnalyticAt ℂ (fun ξ : w612121 (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inl) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a2 : ∀ ξ, AnalyticAt ℂ (fun ξ : w612121 (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inr) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a3 : ∀ ξ : w612121 (g + r) ⊕ Fin a → ℂ, ξ ∘ Sum.inr ∈ w720778 a → AnalyticAt ℂ
      (fun ξ : w612121 (g + r) ⊕ Fin a → ℂ => v811181 ((sym (ξ ∘ .inl), w (ξ ∘ .inr)) : B.P r)) ξ := fun ξ m => analyticAt_pi_iff.2 (by
    rintro (i | i)
    exacts [w339855 (a1 ξ) _ _, ((w187560 _ m).2.1 i).comp_of_eq (a2 ξ) rfl])
  obtain ⟨_, m1, _, w066881, d, ζ, g1, g2, w731638, w969539, w120277, w393090, w002667⟩ := v655071 (N := F ⊕ F') (B := w612121 (g + r) ⊕ Fin a)
    (ψ := Sum.elim (fun P p => eval (fun i => w228282.co M (sym (p.2 ∘ .inl)) i.1 * u (p.2 ∘ .inr) i.2) P.1)
      fun P p => eval (Sum.elim p.1 (v811181 ((sym (p.2 ∘ .inl), w (p.2 ∘ .inr)) : B.P r))) P.1)
    w299695.C.w925138 w920401.A.w356135 w055909 w364621 K (L := L) (y := fun t => Sum.elim (w074208 (τ t)) (z t)) (continuous_pi (by
      rintro (i | i)
      exacts [((w347708 w055909 (w548892 _ _) w915672.w853816).1 0).continuous, (continuous_apply i).comp w915672.w464246.continuous]))
    (fun t t' h => w905775 (Prod.ext ((w419095 t).symm.trans ((congrArg sym (funext fun i => congrFun h (.inl i))).trans (w419095 t')))
      (funext fun i => congrFun h (.inr i)))) (by
      rintro (P | P) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          ((w360852 coe w482889 M ((w419095 t).symm ▸ (w383179 t).1) i.1).comp_of_eq ((a1 _).comp analyticAt_snd) rfl).mul
            (((w187560 _ (w915672.w279451 t)).2.2.1 i.2).comp_of_eq ((a2 _).comp analyticAt_snd) rfl))
      · refine (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analyticAt_pi_iff.1
          ((a3 (Sum.elim (w074208 (τ t)) (z t)) (w915672.w279451 t)).comp_of_eq analyticAt_snd rfl) i])
    (Sum.elim (fun i t => s t * w228282.co M (τ t) i.1 * u (z t) i.2) fun i t => v811181 ((τ t, w (z t)) : B.P r) i)
    (Sum.elim (fun P => rename (.inr ∘ .inl) P.1) fun P => rename (Sum.map id .inr) P.1) (D := A 16 Z + A 16 Z) (by
      rintro (i | i | i)
      exacts [w954601 (w927711 (w789916 l1 (w421463 i.1)) w277002) (w285968 i.2), w927711 (w789916 l1 (w548892 i.1 i.2)) (by omega), w927711 (w924829 i) le_self_add]) (by
      rintro (P | P) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (w824431 P).totalDegree_le.trans (w303567 P)
      · obtain ⟨j, hj⟩ := w087246 P.2
        exact hj ▸ hQ j) (by
      rintro (P | P) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, w419095]
      · exact (congrArg (eval · P.1 = 0) (funext fun i => mul_assoc _ _ _)).to_iff.trans
          ((congrArg (· = 0) (w299695.C.w145791 (w824431 P) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (w383179 t).2)))
      · exact (congrArg (eval · P.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (by omega) w583709 (hK _ .inr _ (le_of_add_le_right w462446) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t, w (z t))) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (P | P) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, w419095]
      · obtain ⟨j, hj⟩ := f1 P.2
        rw [← w470490 _ (w915672.w279451 _), ht p hp]
        exact hj ▸ (hS p hp).2.2.1 j
      · obtain ⟨j, hj⟩ := w087246 P.2
        rw [ht p hp]
        exact hj ▸ (hS p hp).2.2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans
        ((congrArg (fun t => ((τ t, w (z t)) : B.P r)) h).trans (ht q hq))]
      exact (mul_le_mul (Nat.cast_le.2 w810668) (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le (Nat.cast_pos.2 he)
        (Nat.cast_le.2 (by omega)))) (Real.rpow_nonneg (zero_le_one.trans hY) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 m1) (Finset.mem_image.1 w066881)
  choose H H0 hH using w002667
  have z0 : ζ 0 ∘ .inr ∈ w720778 a := w731638 ▸ w915672.w279451 _
  have s0 : sym (ζ 0 ∘ .inl) = τ (tt p) := w731638 ▸ w419095 _
  have op : IsOpen (w720778 a) := by
    rw [w720778, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨ρ, r1, r2⟩ := w808087 ((((a3 _ z0).comp g2).eventually_analyticAt.and g1.eventually_analyticAt).and
    (((((a2 _).comp g2).continuousAt.eventually ((op.eventually_mem z0).and (eventually_nhdsWithin_iff.1 (w187560 _ z0).2.2.2.2))).and
      (((w768645 _).comp ((a1 _).comp g2)).continuousAt.eventually_mem ((w030712 g).1.mem_nhds ((w387751 (w620206 _)).2
        (Set.mem_of_eq_of_mem s0 (w383179 _).1))))).and (w393090.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))
  have o := w499379 fun t ht => (r1 t ht).1.1
  rw [← w731638] at w120277
  refine ⟨p, hp, p', hp', fun t => (sym (ζ (ρ * t) ∘ .inl), w (ζ (ρ * t) ∘ .inr)), fun t => d (ρ * t),
    ⟨⟨fun i => o (.inl i), fun t ht => (w387751 (w620206 _)).1 (r1 t ht).2.1.2⟩, fun i => o (.inr i),
      fun t ht => (w187560 _ (r1 t ht).2.1.1.1).1, by_contra fun q => w120277 (r2 (fun s => ζ s = ζ 0) fun t ht => ?_)⟩,
    w499379 (f := d) fun t ht => (r1 t ht).1.2, ?_, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht =>
      ⟨fun k => f2 _ (fun P => (w470490 _ (r1 t ht).2.1.1.1 _ P).2 ((r1 t ht).2.2.1 (.inl P))) _ ⟨k, rfl⟩,
        fun l => w105579 _ (fun P => (r1 t ht).2.2.1 (.inr P)) _ ⟨l, rfl⟩⟩⟩
  · have := of_not_not fun m => q ⟨t, ht, m⟩
    simp only [mul_zero, Prod.mk.injEq] at this
    exact funext (Sum.rec (congrFun (w401125 this.1)) (congrFun (of_not_not fun m => (r1 t ht).2.1.1.2 m this.2)))
  · show ((sym (ζ (ρ * 0) ∘ .inl), w (ζ (ρ * 0) ∘ .inr)) : B.P r) = p
    rw [mul_zero, s0, w731638]
    exact ht p hp
  · show d (ρ * 0) = _
    rw [mul_zero, w969539, ht p' hp']
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem w333859 (H : w839784.w947202) (ho : v568754.w444342) (ce : w550986) (w942977 : w153551) (li : w152322) (w375114 : w675701) (w384715 : w976268) (un : w460411) (no : w759576) (w557745 : v999912.w943397)
    (sg : w820545) (ac : w463310.w199933) (w364621 : w510821.w549130) (coe : w056784.C.w264051) (w482889 : w056784.C.w144527) (w030712 : w810138.w468798.w710860)
    (w113447 : ∀ g M, w056784.v080436 5 g M → w299695.w767388 g M (w299695.E 20 M)) (F S) : w776404 F S := fun w721814 G ge w857745 g M lv r B R w785716 sd => by
  have l : v080436 M R := ⟨lv.1, lv.v177035 three_pos (le_trans (by omega) (w299695.w633640 6 _)), (w299695.w633640 95 M).trans w785716.1⟩
  obtain ⟨K, ζ, z, b₀, w277002, i⟩ := w857745 B.D M R sd l
  have u := J.v124077 G.tow265480
  have w971503 : w524132 (F R) := sd.1.trans (u R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (w693945.w743159 h).trans (G.le x)
  have w544219 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (G.w085608 x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have w747348 : F R ≤ b := hb ▸ w693945.v381367 le_rfl
  have w583709 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have w199456 : R ≤ F^[5] R := w837530.w805401 G.tow265480 (m := 0) (by decide) R
  have w764634 : w524132 (F^[5] R) := sd.1.trans w199456
  have := v738330 H ho w942977 w384715 un no w557745 w375114 l.1 l.2.1 ((S.C B.D).base M l.1 l.2.1).1
    (li 1 ![ζ] _ w971503 (le_trans (by decide) w971503) fun i => by rwa [Subsingleton.elim i 0]) (ge B.D R b sd w747348).1 ce sg
    (ac B.D _ K M 1 _ _ b i (hb ▸ w463310.w676590 3 w277002)) (w031905 (r := r) (M := M) (n := R)) (Z := F^[5] R)
    ((w463310.w609006 (w971503.trans w747348) w747348).trans ((w544219 _).trans (G.mono ((w544219 _).trans (G.mono ((fa _ (by decide)).trans (G.mono w583709)))))))
    fun _ => w458914 w364621 coe w482889 w030712 w721814 (w113447 _ M lv.v639272) (((w299695.w848451 (by norm_num) M).trans w785716.1).trans w199456) (w785716.2.trans w199456) w199456 w764634
  refine w031905.up _ _ _ _ this (fun y ⟨P, p1, p2⟩ => ⟨P, w463310.w023416 p1 ((u R).trans w747348), w463310.w272269 p2 (one_div_le_one_div_of_le
    (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) sd.1)) (Nat.cast_le.2 ((u R).trans w747348)))⟩) ?_
  exact (w693945.v665522 w764634 (w693945.v381367 le_rfl) (w693945.v665522 w764634 (w693945.v381367 le_rfl) (w693945.v665522 w764634 (w693945.v381367 le_rfl) le_rfl))).trans ((w693945.w743159 (k := 9 * 3) (by decide)).trans
    ((w837530.w283641 G.tow265480 3 _).trans ((Function.iterate_add_apply F 3 5 R).ge.trans (w837530.w805401 G.tow265480 (by decide) R))))
end w837530.C
