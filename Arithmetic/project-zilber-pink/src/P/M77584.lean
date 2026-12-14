import P.M31625

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w300739
open Matrix w581521.L w581521.E.w590302 Finset
open w692049 (w277309 w962158 v080436)
open E (v734540)
open w209888 (w732326 w490593 w827376 v657442)
open w608183 (w682678 w476069 w872068 w733344 w858857)
open w608183.Ab (w399875)
open A (w791763 w051035 w550453 w312257 v142819 w815327)
open w172155 (w488112 w726870 w596272 w615437)

theorem w059429 (ta : w878625) (w150603 : w794137) (w557745 : w430145) (w265582 : w413910) (w902116 : w802107) (st : w775030) (S : w911996) : w164586 S := fun w537118 ty D => by
  classical
  obtain ⟨c₁, ta⟩ := w172155.tor ta D
  obtain ⟨c₂, w150603⟩ := w150603 D
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (w825663 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ w356495 h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := ta h
  have nm := (w172155.v574921 st G h).2 _ ((ta.ker _).1.2 (w567354 _))
  obtain ⟨w042049, r₀, γ, c, e', δ, mk, w426998, w592866⟩ := h
  rw [w356495] at mk
  obtain ⟨d₂, d2, d3, w150603⟩ := w150603 𝔱 x _ z f d₁ w426998.tor.1 ta
  obtain ⟨N₁, n1, w807418⟩ := G.w336717.2
  obtain ⟨tg, ce, -⟩ := st D U y G.w336717.1.1
  have w649723 : ∀ M, v080436 p M → w858857 (w M) ∈ w399875 D := fun M q => ((w229411 D 3).2 _ (((w229411 D 3).1 _).1 (w426998.w555095 M q).1).1).2.2
  have h1 : ∀ M, v080436 p M → ∀ a ∈ v657442 D U, w277309 (w M).1 *ᵥ a ∈ v657442 D U := fun M q => by
    rw [← ((w902116 D).choose_spec y U t B G (ty D U y G.w336717.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.w107538 _).comap (w277309 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (w592866.2.2.1 M q).2 a i, _, (w592866.2.2.1 M q).2 b j, w954675.w059037 (w649723 M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (w476069 D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ w399875 D ∧ g.1 *ᵥ w684624 t = w684624 t :=
    ⟨⟨⟨{g | g ∈ w399875 D ∧ g.1 *ᵥ w684624 t = w684624 t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set w682678, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, w119390 p w W ∧
    ¬ w287700 (2 * D.n) (w076561 l (v657442 D U)) ((w076561 l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have w641148 : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : w872068 D.n l, (w496364 u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * w733344 l α ∈ w216463 D.n l ∧
        ∀ l' : w682678, l' ≠ l → w733344 l' α ∈ w216463 D.n l' ∧ ‖(w733344 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ w399875 D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ w962158 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • w277309 A ∧
        ¬ ‖(u⁻¹ * w733344 l s * u).1‖ ≤ 1) ∧ ∀ N, v080436 p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((w733344 l (w858857 (w N)))⁻¹.1 * v734540 (w277309 (γ N)) * (w733344 l (w858857 (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 w335936 => by
    obtain ⟨nd, W, w247127, w072722⟩ := (hB l).1 m
    obtain ⟨W', w570230, w187560, -, -, w850106⟩ := w265582 D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ w042049 mk w426998 l (w641148 l m).2
    obtain rfl := w204920 w247127 w570230 v.hp.1 w042049 (w641148 l m).2
    have w392929 := w172155.w344757 w247127 v.hp.1 w042049 (w641148 l m).2 _ fun M q => w172155.w111245 (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, w624511, w886459, w407511, w215507⟩ := w150603 l M nd.1.1.1.2 M0 w335936
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 w886459.2.1.isUnit
    have w550863 := w219224.1 (w466916 w886459 (l.2.coprime_iff_not_dvd.1 (w624511.of_dvd_right (dvd_mul_right _ _)).symm))
    obtain ⟨π, pj⟩ := w172155.v424999 (l := l) tg.1.2.1 w807418 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, w617143, w020316, w209388⟩ := w557745 _ D.L l ⟨_, D.mem⟩ (by have := (w641148 l m).1; omega) (by
        rw [← w367697 (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (w733344 l s).1 (w172155.w753228 ta nd.1.1.1.1) pj (w172155.w295108 nm) (w172155.w459576 (w172155.w459576 (w172155.w520097 w187560) r1) w187560)
      (w815327.2 ⟨w473014 (Rat.castHom ℚ_[l]) s1.1, w550863.1, _, (w733344 l s).mul_inv, w550863.2⟩)
      (w172155.w227655 (l := l) ta ▸ w172155.w942674 (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ w827376 b = w827376 b by rw [← mulVec_mulVec, ← mulVec_mulVec, w850106 b a, mulVec_mulVec, (w615437 w187560.1.1).2, one_mulVec],
          (w172155.w310217 _ b).trans (congrArg w827376 (s2 b a))⟩) (w172155.w227655 (l := l) ta ▸ w215507) fun a => w072722 fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict w392929) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 w187560.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, w747348, w583709⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨w392929 _ w747348.1, _, w172155.w227655 (l := l) ta ▸ w747348.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (w051035 (w596272 w187560).1 _).trans (w583709.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (w051035 (w596272 w187560).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (w615437 w187560.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := w020316.isUnit_exp
    simp only [← hu, ← coe_units_inv, w791763 zero_le_one, w791763 (pow_nonneg l.1.cast_nonneg D.n)] at w209388
    refine ⟨u, ⟨⟨w209388.1, w209388.2.1⟩, fun M M0 w335936 => ?_⟩, ⟨s, s1, q, A, s2, w624511, w886459, w407511, w209388.2.2.2⟩, fun N lv w269440 => ?_⟩
    · have w702372 : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, w560602, -, w531508⟩ := w537118 D _ y l M Z tg M0 w335936 w617143 w020316 _ (inv_pos.2 w702372)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : w682678, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, w560602 _ (ce ▸ G.w524655.1.1)⟩, w305471 ?_, fun l' a => ⟨w466916 a2 (nd l' a j), w770535 (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le w209388.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ w702372).1 (by rw [mul_one]; exact (w015743 (inv_pos.2 w702372)).2 w531508))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = w733344 l (w858857 (w N)) := ⟨_, rfl⟩
      have w802905 : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨w488112 _, w488112 _, (w791763 (norm_nonneg _)).1 (w247127 N lv)⟩
      rw [← o, show ω⁻¹.1 * v734540 (w277309 (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - v734540 (w277309 (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (w615437 w187560.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact w550453 w209388.2.2.1 (w985953 ⟨w209388.1, w209388.2.1⟩ (((w110838 w802905.2.1 _).trans (w312257 ((w962180 (w596272 w187560).1 _).trans ((w962180 (w596272 r1).1 _).trans
        ((w962180 (w596272 w187560).2 _).trans w802905.2.2))) (w550453 ((w110838 (w596272 r1).1 _).trans w802905.2.2) ((w962180 w802905.1 _).trans
          ((w791763 (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((w726870 w269440).trans_eq (mul_one _).symm)))
  have w361913 : ∀ T : Finset w682678, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 w780697 w991243 using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (w641148 l (hT m)).1; omega)).mul_left (w073250 (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : v080436 p N := hN ▸ w172155.w043570 v.hp.1 w042049 (v.hp.1.coprime_iff_not_dvd.1 (w073250 (l := ⟨p, v.hp.1⟩) (fun a => (w641148 _ (hT a)).2 rfl) _).symm)
    have w256362 : v080436 p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have w225860 : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : w682678 => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := v569708 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (w476069 D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ w399875 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ w962158 d s.1 :=
      ⟨⟨⟨{s | s ∈ w399875 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ w962158 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', w478365 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [w277309], by simp [w277309]⟩, fun _ => Iff.rfl⟩
    have w544947 := v896483 𝒮 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, w624511, w886459, w407511, w215507⟩ := w780697 l m
      have w269440 : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : w682678 => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have w729349 : ∀ a ∈ T, q.Coprime a := fun a b => w624511.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (w269440 a b c)).mul_left _)
      exact ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (w624511.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (w729349 a b).pow_right _), w886459⟩, w215507, fun a b c =>
          w391923 (u1 a b).1 (w269440 a b c) (w770535 w407511 (a.2.coprime_iff_not_dvd.1 (w729349 a b).symm))⟩
    clear w780697 hB w265582 w150603 ta w902116 st w557745
    obtain ⟨ω, o⟩ : ∃ ω, ω = w858857 (w (N ^ 2)) := ⟨_, rfl⟩
    have w802905 : ∀ l : w682678, w733344 l ω ∈ w216463 D.n l := fun l => o ▸ w219224.2 ⟨w488112 _, w488112 _⟩
    have w731638 := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨w649723 _ w256362, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg w684624 (w592866.2.2.1 _ w256362).1)⟩)) g1)
    have w969539 : ∀ l : w682678, ‖(N : ℚ_[l])‖ * ‖(w733344 l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(w733344 l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (w726870 (w225860 l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (v324100 (inv_mem (w802905 l)) (w193343 (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (w193343 (w802905 l) (v324100 ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (w219224.1 (mul_mem (w802905 l) ((g2 l).2 m))).imp (mul_le_one₀ (w608183.w123324.w539718 N) (norm_nonneg _)) (mul_le_one₀ (w608183.w123324.w539718 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := w379001 fun l => (w449934 N (ω * g).1).trans_le (w969539 l).1
    obtain ⟨A₂, e2⟩ := w379001 fun l => (w449934 N (ω * g)⁻¹.1).trans_le (w969539 l).2
    obtain ⟨A₃, w694113⟩ := w379001 (X := (ω * g)⁻¹.1 * w277309 (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [w401602, map_mul]
      by_cases m : l ∈ T
      · have := (w962180 (w219224.1 ((g2 l).1 m)).1 _).trans ((w110838 (w219224.1 ((g2 l).1 m)).2 _).trans (w991243 l m _ w256362 (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (w225860 l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := w219224.1 (mul_mem (w802905 l) ((g2 l).2 m))
        exact (w962180 this.1 _).trans ((w110838 this.2 _).trans (w488112 _))
    have := w592866.2.2.2 N _ lv w731638.1 w731638.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [w694113, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (w427199 D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * v734540 B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := w544947 J (mem_powerset.1 m)
    obtain ⟨w624511, w886459, d, w407511, w215507⟩ := (hS s).1 s1
    have w033666 : s.1 * w277309 (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s * (w858857 (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [← o, mul_assoc, inv_mul_cancel_left])
    have w574061 : ∀ l, (u l)⁻¹.1 * v734540 (s * g).1 = ((u l)⁻¹ * w733344 l s * u l * ((u l)⁻¹ * w733344 l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * w733344 l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s.1, d, w624511, w886459, w407511, w215507, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (w193343 ((g2 l).1 (mem_powerset.1 m a)) (w574061 l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [w033666]; simp [w277309]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (w968726 zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (w962180 (w488112 A) _).trans (w219224.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← w574061, mul_assoc, show v734540 _ * v734540 _ = _ from (map_mul (v083616 ℚ_[l]) _ _).symm, ← w033666, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, w172155.w873529 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (w225860 l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (w361913 T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have w223984 : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.w566004.1 d2) w807418.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => w084195 (R := ℚ) D.mem ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (w361913 _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.w566004.2.1.trans w223984) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end w581521.w248003.w300739
