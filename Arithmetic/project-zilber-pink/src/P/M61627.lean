import P.M13224
import P.M15755
import P.M44693

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w543396
open Matrix w581521.L w581521.w234091 w581521.w234091.w475849 w581521.w234091.w006108
open w692049 (w962158)
open W (w039537 v200799)
open w240050.w769822 (w930330)
variable {D : w063846}
theorem w767116 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {S : w911996} (sz : w399838.w693945.w117227 D w608293) (w456816 : w399838.v683949.w015360 S D D.n w608293) (c : w926680.v782114 D) :
    ∃ w r z, ∃ Δ ≤ w399838.A 9 w608293, v200799 D 3 w (r := r) z Δ := by
  have := w399838.w693945.w957665 w774495 sz
  obtain ⟨_, _, _, _, h⟩ := w456816
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((w825663 D.L ℤ).det.natAbs + 3) 3 c.cut.w996675.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) w261683).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, e⟩
theorem w521062 (cn : w964983.w731612) (w537118 : w964983.w388141) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w599009 : F.w997614) (w504903 : w432984) (S : w911996) : w399838.v683949.w262085 S := by
  intro fr D w608293 cr w833574 w456816
  have w774495 := w833574.w641148
  have := w833574.sz.1
  have : w608293 ≤ w608293 := le_rfl
  obtain ⟨w, r, z, Δ, _, E⟩ := w767116 w774495 w833574.sz w456816 cr
  obtain ⟨c, PP, re, -, w222901, -⟩ := w399838.v683949.B.v040221 w833574.red
  obtain ⟨c1, _, w153357⟩ := w833574.w727795
  obtain ⟨c2, _, el⟩ := w833574.w777923
  obtain ⟨w915672, _, fx⟩ : ∃ c ≤ w399838.A 9 w608293, w399838.v683949.w531565 D.n 1 c := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, (fr D.n).2.2.2.2 1⟩
  obtain ⟨s, _, hs⟩ := w399838.v683949.B.w723186 w774495 w833574.sz
  obtain ⟨Y, hY, w864074⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (w608293 * T ^ 2 + D.n + 2) ^ c1) ∧ v505362 Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow⟩
  have : Y 2 ≤ w399838.A 9 w608293 := by rw [hY]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  obtain ⟨e, w702372, he⟩ := w399838.w693945.w205280 (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ w915672)
    (by repeat' first | exact w864074 | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow)
  refine ⟨e, w702372.trans (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun y U B M o de w093127 M0 w654583 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := v783488.w851393.w206181 hγ
  refine w084234 cn w537118 lv w599009 hγ (w924829 D U y o).2.2.2.1 ?_
  replace o := (v286093.v159054 lv w599009 g o).1
  replace de := v286093.w497516 g de
  replace w093127 : w581521.E.w202300 D (U.map (w430843 γ).mulVecLin) := w093127.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : w656176 ℚ γ *ᵥ w656176 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (w619373 γ).1, one_mulVec]
    rw [← w543918 g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (w619373 γ).2, ← mulVec_mulVec, w954675.w059037 (w787498 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [w543918 g]
  generalize U.map (w430843 γ).mulVecLin = U at o de w093127
  generalize v089970 γ y = y at o hr
  obtain ⟨G, g1, g2, w731638⟩ := gen w924829 o w093127
  obtain ⟨t, x, m, p, n, b⟩ := w153357 U y _ _ G o (w475849.mono (w222901 P hP U y B hr o de).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, w570428, w074350, -, w809400⟩ := (el x m.1 t _ (v505063 p)).2 (w475849.w236842 b fun i => w475849.w236842 (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := w074350.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨w570428, w074350, w126926 (fun b => (w809400 b).2) (v505063 p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ w647417 (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [w647417, sub_mulVec, sub_eq_zero]) (w809400 b)
  obtain ⟨l1, w079641⟩ := v117186 w924829 w497427 ((w497427 D U y o).1 x m).1 p (w115923 (d2 0).1) z fun b q => w731638 _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [w407988, ← l1, ← w079641] at k
  rw [Fin.sum_univ_one] at d1
  refine w280441 (w504903 D w r _ Δ M _ y x _ E M0 w654583 (w924829 D U y o).2.2.2.1 ⟨m.1, w156905.2 (w153599 le_rfl) m.2⟩
    (w280441 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr
end w581521.w209888.w543396
namespace w581521.w209888.w543396
open Matrix w581521.L w581521.w234091 w581521.w234091.w475849 w581521.w234091.w006108 w581521.w234091.w566471
open w810138 (w163463)
open w810138.w645496.T (w798397 v655071)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : w063846}
theorem w107460 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w883369 : w792789) (_ : D.n ≤ w608293)
    (w942729 : ∃ c ≤ w608293, w399838.w693945.w789735 D c) {Cb : ℝ} (_ : ⌈Cb⌉₊ ≤ w608293) (c : ℝ) : ∃ k ≤ w399838.A 20 w608293, ∀ P P', w399838.v683949.B.w307743 D P c w608293 → w399838.v683949.B.w307743 D P' c w608293 →
    w399838.v683949.B.w071136 D P P' c Cb → w399838.v683949.B.w071136 D P' P' c Cb → ∀ y U (B : ℕ), D.v035323 P c y → D.v970510 U y → D.v699124 U B →
    ∃ S : Finset (w295602 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.v460018 (D.w481399 U) y, ∀ γ ∈ D.w499190 3, w234091.w290982 D (D.w481399 U) t x →
      |v027078 D t t| ≤ B → D.v035323 P' c (v089970 γ x) → v089970 γ x ∈ S := by
  obtain ⟨a, _, ha⟩ := w942729
  have : w608293 ≤ w608293 := le_rfl
  obtain ⟨k, kl, hk⟩ := w399838.w693945.w817717 ((2 * (C w608293 * (((C w608293 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈Cb⌉₊ * (.X + 1) + C ⌈Cb⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk kl
  simp only [Fintype.card_prod, Fintype.card_fin] at kl
  refine ⟨k, kl.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun P P' h1 h2 h3 h4 y U B r w109547 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, w138154, -⟩ := w924829 D U y w109547.1
  obtain ⟨s, v, w165243, -⟩ := h1 U y B r w109547.1 d
  obtain ⟨N, nb, w833574⟩ := (ha (D.w481399 U) _ ((ha U _ s).2 ⊥ (show (⊥ : w508236 D.n) ≤ _ from bot_le)).2).1 y w138154
  obtain ⟨S, S1, w649985⟩ := v655071 (w608293 * N ^ 2 + ⌈Cb⌉₊ * (B + 1) + ⌈Cb⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : w295602 D.n ℝ) => ∃ V t, D.w496948 V p ∧ D.v547096 V N (of fun i j => d (0, i, j)) ∧
      w234091.w290982 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - w163463 (of fun i j => d (2, i, j)) *ᵥ y ∈ w398963 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, w560602, w531508⟩ ⟨V', t', w747348, w583709, w462446, w810668, w623347⟩
    obtain rfl := le_antisymm (w487574 a2 a1 fun _ => (w583709.2 _).1) (w487574 w583709 w747348 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (w304938 D.mem
      (by rw [w773200, w773200, w560602, w810668] : ad D.L ℚ (w684624 t) = ad D.L ℚ (w684624 t'))) i)
    refine w224287 w497427 w747348 ⟨a1.1, ((w398963 V).smul_mem_iff (v918797 w165243).ne').1 ?_⟩ a3 w462446
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem w531508 w623347)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (v286093.v159054 lv w599009 g ((w497427 D _ y w138154).1 x m).1).1
  obtain ⟨-, v', w133115, w747348⟩ := h2 _ _ N r' o' (v286093.w497516 g w833574)
  have p' := w921872 g pi
  have w583709 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (w313531 (v505063 p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← w891079, ← v027078, w956568 g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have w462446 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [w798397, w798397, transpose_mul, mul_assoc, w713683 g, ← mul_assoc, w182631 w165243 (w983705 w109547 m).1, ← mul_assoc]
    refine congrArg (· * _) (w307637 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, v286093.w928618, v286093.w928618, v286093.w344376 (w924829 D _ y w138154).2.2.2.1 m.2
      (w156905.2 (w153599 le_rfl) (v527400 w165243 b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact w682313 w165243 w109547.1)
  refine w649985 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', w133115, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(w747348 i j).trans (Nat.cast_le.2 (by omega)), (v276023 (w583709 i j)).trans (Nat.cast_le.2 (by omega)),
      (v276023 (w462446 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := v253188 w109547.1 (v527400 w165243 (y - u)) fun z k => (v638756 w165243 _ k).trans (mul_eq_zero_of_right _ ((w198395 _ _).trans
      (((w883369 D).2 y w109547.1.1).2.2 U ((w485162 D U y).2 w109547).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, w042049 w165243 w109547.1 hu] at e
    change (B : ℝ) • w163463 γ.1 *ᵥ x - w163463 (γ.1 * v) *ᵥ y ∈ _
    rw [w798397, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact v286093.w035153 (Submodule.smul_mem _ _ (add_mem m.2 hz))
theorem w568742 (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (c2 : F.w171972) (m0 : v132643) (c1 : v739701) (w130284 : w825489) (w654577 : w706953)
    (w883369 : w792789) (w265582 : w692049) (pc : w516496) (w088828 : w424230) (w748634 : w276988) (S : w911996) : w399838.v683949.w069435 S := by
  classical
  intro D w608293 w833574
  have w774495 := w833574.w641148
  obtain ⟨c, PP, re, _, w222901, Cb, w246440, bs⟩ := w399838.v683949.B.v040221 w833574.red
  obtain ⟨K, _, w823203⟩ := w107460 w774495 lv w924829 w497427 w485162 w599009 w883369 w833574.sz.1 w833574.w942729 w246440 c
  obtain ⟨e, el, he⟩ := w399838.w693945.w817717 (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun y k₀ U t x B hk w109547 de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have w846300 := (w599009 D D _ U y ((lv D 3).2 γ g) w109547.1).2.2.2.2 w109547
  rw [v286093.w555126] at w846300
  choose! Q w430135 hQ using fun P' (h' : P' ∈ PP) => w823203 P P' (w222901 P hP) (w222901 P' h') (bs P hP P' h') (bs P' h' P' h') _ _ B hr w846300 (v286093.w497516 g de)
  obtain ⟨k₁, i₁, d₁⟩ := (w748634 D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (w748634 D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, w454046, w321856, -⟩ := w709553 w924829 w485162 c2 m0 c1 w130284 w654577 m w109547 h
    obtain ⟨t', p, q⟩ := w802797 m0 w265582 pc w088828 mv (k D v' v w454046.symm U U w321856).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (v286093.w688049 g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' _ _ (w543918 g ▸ (v286093.v159054 lv w599009 g (w924829 D U y w109547.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (w543918 g ▸ w921872 g p) (by rwa [w956568 g, q]) r⟩, _, v286093.w963817 β γ x' ▸
        ((m0 D (w964141 _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (w430135 P' h').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) le_rfl)))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => w083164 lv w924829 w497427 w485162 w599009 c2 m0 c1 w130284 w654577 m m' w109547 h⟩
end w581521.w209888.w543396
