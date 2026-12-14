import P.M41017
import P.M00925
import P.M90223

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w234091.w006108
open Matrix w581521.L w581521.w063846 w581521.w234091.w475849
open w581521.v286093 (w680328 w928618)
open w810138 (w163463)
open w810138.w645496.T (w798397 v908891 v252668 v655071)
variable {D : w063846}
theorem w659440 {P : w473129 D.n} {c : ℝ} {C : ℕ} (H : w399838.v683949.w739753 D P c C) : ∀ U y N, D.v035323 P c y → D.w496948 U y → D.v699124 U N →
    w591806 U (C * N ^ 2) ∧ ∃ v, D.v547096 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨w487574 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
end w581521.w234091.w006108
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)
theorem w305085 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {D : w063846} (sz : w399838.w693945.w117227 D w608293) (t : w295602 D.n ℤ) (ht : ∀ i, |t i| ≤ w608293) : ∃ B ≤ w399838.A 9 w608293, ∀ (v : w427199 D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |v027078 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (w825663 D.L ℤ i j))
  have := sz.1
  have : w608293 ≤ w608293 := le_rfl
  have : T ≤ w399838.A 1 w608293 := (Int.ofNat_le.1 (hT.symm.trans_le (w399838.v683949.w708321 ht))).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have : K ≤ w399838.A 6 w608293 := (Int.ofNat_le.1 (hK.symm.trans_le ((Finset.sum_le_sum fun i _ => le_abs_self _).trans (w399838.v683949.w708321 fun i =>
    (abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)).trans_le (w399838.v683949.w708321 (w399838.v683949.w050323 sz i)))))).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨T ^ 2 * K, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ w547074 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(w825663 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (w547074 w _ a)
  refine (w547074 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
end w581521.w234091.w566471
namespace w581521.w209888.R
open Matrix Module w581521.L w581521.w234091 w581521.E w581521.E.w344946 w810138.w250134
open Top (w042895 w488272)
theorem w154746 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w924829 : F.w311857) (w485162 : F.w814132) (t1 : v999912) {D : w063846} (w833574 : w399838.v683949.w094225 D w608293) (p0 : w399838.w764516.w365036 D w608293) {P : w473129 D.n} {c : ℝ}
    {C : ℕ} (_ : C ≤ w608293) (w222901 : w399838.v683949.w739753 D P c C) : ∃ k ≤ w399838.A 40 w608293, ∀ y U W (B : ℕ), 2 ≤ B → D.v035323 P c y → y ∈ w398963 W → w042895 D W → U ≤ W → w767836 D U y → (∃ N ≤ B, D.v699124 (v657442 D U) N) →
      (∃ N ≤ B, D.v699124 W N) → ∃ t x, x ∈ D.v460018 (D.w481399 U) y ∧ x ∈ w398963 W ∧ w997872 D x U t (B ^ k) ∧ |w234091.v027078 D t t| ≤ (B ^ k : ℕ) := by
  have hC := w006108.w659440 w222901
  obtain ⟨a, _, w942729⟩ := w833574.w942729
  obtain ⟨t₀, t0, p0⟩ := p0
  obtain ⟨K, _, hK⟩ := w566471.w305085 w774495 w833574.sz 1 fun _ => Int.ofNat_le.2 (le_trans (by decide : 1 ≤ 65536) w774495)
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have := w833574.sz.1
  have : T ≤ w399838.A 1 w608293 := (Int.ofNat_le.1 (hT.symm.trans_le (w399838.v683949.w708321 t0))).trans (w399838.w693945.v665522 (j := 0) w774495 this le_rfl)
  have s2 : ∀ {A V X}, w591806 A X → w591806 V X → w591806 (D.w481399 A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((w942729 _ _ (w475849.mono
    ((w942729 _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (w475849.mono h' le_add_self)).1
  obtain ⟨c₁, _, w747348⟩ := w399838.v683949.w912593 (f := fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a) (b := w399838.A 9 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨c₂, _, w583709⟩ := w399838.v683949.w912593 (f := fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁) (b := w399838.A 18 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨c₃, _, w462446⟩ := w399838.v683949.w912593 (f := fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a)) (b := w399838.A 28 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨k, _, w810668⟩ := w399838.v683949.w912593 (f := fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B) (b := w399838.A 40 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨k, ‹_›, fun y U W B b r m f l ex ⟨N, n1, w570428⟩ ⟨N', w074350, w809400⟩ => ?_⟩
  have w802905 := w115923 (U := W) ⟨r.1, f.1, m⟩
  have w538570 := (w924829 D U y ex.1.1).2.2.2.1
  have w179563 := w733777 w538570 w802905
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have w624511 : w591806 (D.w481399 U ⊓ W) (B ^ c₁) := w475849.mono (w140811 (U := U) ▸ s2 (w475849.mono (hC _ y N r (w345817 ex.1.1) w570428).1 (sq n1))
    (w475849.mono (hC _ y N' r w802905 w809400).1 (sq w074350))) (w747348 B b)
  obtain ⟨M, m1, w066881⟩ := (w942729 _ _ w624511).1 y w179563
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r w179563 w066881
  obtain ⟨x, x1, w838305⟩ := t1 D t₀ _ y M v p0 w179563 v1
  have w886459 : w591806 (.span ℚ {w684624 (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (w566471.w547074 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (w583709 B b)))⟩)
  have h1 : ∀ a ∈ D.w481399 (.span ℚ {w684624 (v *ᵥ t₀)}) ⊓ (D.w481399 U ⊓ W), w776185 D x a := fun a u => w838305.2 a u.2 (w566471.w684541.1 u.1)
  obtain ⟨t, g1, g2, w731638⟩ := w941395 x1.1 (s2 w886459 (w475849.mono w624511 (le_add_self.trans (w583709 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (w462446 B b))
  have w862646 : x ∈ D.v460018 (D.w481399 U) y := ⟨x1.1, (w442435.le x1.2).1⟩
  have w023185 : x ∈ w398963 W := sub_add_cancel x y ▸ add_mem (w442435.le x1.2).2 m
  have w330657 := w763171.w745107 (h1 _ g2)
  have al : ∀ {a b : w295602 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (w605519 _ _).trans (neg_eq_zero.2 h)
  have w969539 : w525304 D U t ≤ D.w481399 (LinearMap.ker (ad D.L ℚ (w684624 t)).mulVecLin) := (w003321 f (w115923 ⟨x1.1, f.1, w023185⟩)
    (w733777 (w021238 w538570 w862646) (w115923 ⟨x1.1, w763171.w922955 _, w330657⟩)) (A := insert (w684624 t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, w860166.1 u.1⟩, fun k => ⟨w860166.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (w738859 fun a u => w860166.2 fun d w => al
        (w731638 a ⟨w566471.w684541.2 (al (w731638 _ ⟨w566471.w684541.2 (w567354 _), w838305.1⟩ (al (w566471.w684541.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have w120277 : w234091.w290982 D (D.w481399 U) t x := ⟨g2.2.1, fun a u w => w796401.1 (w663332 (w969539 ⟨u, al w⟩)) x w330657⟩
  have w393090 : ∀ a ∈ w525304 D U t, ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (w860166.1 (w969539 u) d w)
  have w002667 := (w412739 w862646).w336717 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at w002667
  have w817409 := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at w817409
  exact ⟨t, x, w862646, w023185, ⟨⟨w002667 (w530922 ((w485162 D U y).2 ex.1).2.1 ex.2.1 r.1 (w021238 w538570 w862646) w862646.2 w120277 w393090), N, n1.trans
    (le_add_self.trans (w810668 B b)), w570428⟩, w120277, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (w810668 B b))),
    w393090⟩, w817409.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (w810668 B b)))⟩
end w581521.w209888.R
namespace w581521.w209888.R
open Matrix Module w581521.L w581521.w234091 w581521.E w581521.LT w810138.w250134
open Top (w488272)
open w926680 (w871141 v782114)
variable {S : w911996} {D D' D'' : w063846}
theorem w393603 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (ty : w101737) (lv : F.w249175) (w924829 : F.w311857) (w485162 : F.w814132) (w599009 : F.w997614) (t1 : v999912) (w748634 : w276988) {α : w271790 D D'} {𝒰 R₀}
    (w337609 : w399838.v683949.w860522 S 𝒰 R₀ α) (lR : R₀ ≤ w608293) (r1 : ∀ W ∈ 𝒰, ∃ c ≤ w608293, w399838.w693945.w778508 S D' W c) : ∃ c ≤ w399838.A 60 w608293,
      ∀ y k η U (Z B : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η → w767836 D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.w499190 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → v528738 S U y 𝒰 (w430843 γ * α) B := by
  obtain ⟨⟨h, U₀, s, l, ⟨N₀, w900349, n0⟩, cl⟩, ⟨w833574, p0⟩, ⟨c₁, l₁, hm⟩, c₄, l₄, w456816⟩ := w337609
  have := w900349.trans lR; have := l₁.trans lR; have := l₄.trans lR
  have a0 : ∀ y ∈ D.X, D'.w668408 U₀ (w343542 α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, w990276.2 fun φ => w717446 φ α y ▸ l _⟩
  obtain ⟨c₀, PP, ⟨-, w293067⟩, -, w222901⟩ := w833574.red
  obtain ⟨c₂, _, r1⟩ : ∃ c₂ ≤ w608293, ∀ W ∈ 𝒰, ∃ c' ≤ c₂, w399838.w693945.w778508 S D' W c' := ⟨_, le_rfl, r1⟩
  have w153357 := fun P (m : P ∈ PP) => w154746 w833574.w641148 w924829 w485162 t1 w833574 p0 le_rfl (w222901 P m).1
  generalize h3 : w399838.A 40 R₀ = c₃ at w153357
  replace h3 : c₃ ≤ w399838.A 40 w608293 := h3.ge.trans ((ack_mono_right 6).iterate 40 lR)
  obtain ⟨e₁, _, w747348⟩ := w399838.v683949.w912593 (f := fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2) (b := w399838.A 9 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨c, _, w583709⟩ := w399838.v683949.w912593 (f := fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃) (b := w399838.A 60 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨c, ‹_›, fun y k η U Z B w674330 h1 ex z b => ?_⟩
  have w512593 := h1.1
  have w617143 : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace w747348 := w747348 Z (by omega)
  replace w583709 := (w583709 Z (by omega)).trans b
  beta_reduce at w747348 w583709
  obtain ⟨k₁, -, w456038, w475049, w303567⟩ := hm y k η w674330 h1
  replace w456038 := w456038.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans w617143))
  obtain ⟨γ, g1, P, g2, w731638⟩ := w293067 _ w475049.1
  refine ⟨γ, g1, fun i => ?_⟩
  have w109143 := (((lv D' 3).1 γ).1 g1).1
  have h' := w110854 h ((lv D' 3).2 γ w109143).2.2
  have i' : ∀ a ∈ U, (w430843 γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← w002485 γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := w182181 (U := U) h' w674330.1
  have e' := w.w336717 ex i' ((Submodule.map_mono ex.2.1).trans (w946055 h' w674330.1))
  rw [show w343542 (w430843 γ * α) *ᵥ y = v089970 γ (W.w039537 α y) by rw [w932100, ← mulVec_mulVec, v286093.w555126]; rfl] at w e'
  have o := (v286093.v159054 lv w599009 w109143 (w115923 (a0 y w674330.1))).1
  have m := v286093.w035153 (γ := γ) (a0 y w674330.1).2.2
  have u := And.intro (w973575 w109143 s o.2.1) (cl γ g1 o.2.1 (w475849.mono (w006108.w659440 (w222901 P g2).1 _ _ _ w731638 o (v286093.w497516 w109143 n0)).1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w900349 2))))
  replace w303567 := w916077 g1 w475049.1 w731638.1 (w671160 (η' := (Z ^ c₁ : ℕ)) w303567 le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace w475049 := (w748634 D' _ k₁ _ w475049).1 γ g1
  obtain ⟨c', w087246, w105579⟩ := r1 _ u.2
  obtain ⟨N, n1, w570428⟩ := w105579 _ m k₁ _ _ w475049 w303567 e'
  replace w570428 : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast w570428).trans
    ((pow_le_pow (by omega) (by omega) w087246).trans ((le_self_add.trans le_self_add).trans w747348))
  obtain ⟨c'', w358612, w862949⟩ := w153357 P g2
  obtain ⟨t, x, x1, w838305, w862646, w023185⟩ := w862949 _ (U.map (w430843 γ * α).mulVecLin) _ (Z ^ e₁) (by omega) w731638 m u.1.1 (w660168 fun a _ =>
    ⟨_, l a, mulVec_mulVec a (w430843 γ) α⟩) e' ⟨N, w570428, n1⟩ ⟨N₀, by omega, v286093.w497516 w109143 n0⟩
  have w343697 := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) w358612
  obtain ⟨k', -, w630743, w367541, w030712, -⟩ := w456816 _ k₁ _ _ t x _ w475049 w303567 (w232856 e'.1) (v481606 n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (w140811.symm ▸ x1) (w140811.symm ▸ w862646.w524655.1) (w023185.trans (Int.ofNat_le.2 (w343697.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have w330112 : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) w570428
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans w583709)
  have w622047 := w343697.trans (le_add_self.trans w583709)
  exact ⟨i', _, u.2, x, w838305, k', t, w367541, w671160 w030712 le_rfl w330112, Nat.cast_le.1 (w630743.trans w330112), ⟨⟨w862646.w336717.1, w862646.w336717.2.imp fun _ v =>
    ⟨v.1.trans w622047, v.2⟩⟩, w862646.w524655.1, fun j => (w862646.w524655.2.1 j).trans (Int.ofNat_le.2 w622047), w862646.w524655.2.2⟩,
    Matrix.one_mul (w430843 γ * α) ▸ w.comp (w412739 x1) fun a v => ⟨a, v, rfl⟩⟩
theorem w479842 (w207706 : w931733) (w924829 : F.w311857) (m0 : v132643) (k : K) (w130284 : w825489) (w159225 : w628073) (pc : w516496) {𝒰 : Set _} {𝒰' : Set _} {c : ℕ}
    (pa : ∀ W ∈ 𝒰, ∀ W' ∈ 𝒰', ∃ c' ≤ c, w399838.v683949.w981233 S D' D'' W W' c') : ∃ w268302 ≤ 4 * c, ∀ U y (α : w271790 D D')
      (α' : w271790 D D'') B e e' (ψ : w234091.w892880 D''.n D'.n ℂ), 2 ≤ B → D.w496948 U y → v528738 S U y 𝒰 α B → v528738 S U y 𝒰' α' B →
      w609625 D'.L (v015092 (v657442 D' (U.map α.mulVecLin))) e → w609625 D''.L (v015092 (v657442 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ v015092 U, ψ *ᵥ w871141 α *ᵥ a = (e' * w871141 α') *ᵥ a) → w381785 (B ^ w268302) ψ := by
  refine ⟨4 * c, le_rfl, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, w560602, w531508⟩
    ⟨i', W', w', x', m', k₂, _, w747348, w583709, w462446, w810668, w623347⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa W w W' w'
  obtain ⟨β, d1, d2⟩ := w531508.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have w485701 := d2.comp w623347 (w660168 fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := w747348.2.1
  obtain ⟨N, ⟨n1, j, w570428⟩, w074350⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (w445133 a1 le_sup_left inferInstance)
    (w671160 a2 le_sup_left le_rfl) (w445133 w747348 le_sup_right inferInstance) (w671160 w583709 le_sup_right le_rfl) w560602 w810668.w336717.1 w810668.w336717.2
    ⟨⟨w887058.2 h, w887058.2 h'⟩, ⟨le_antisymm (w660168 (w660168 fun a u => ⟨a, u, (d3 a u).symm⟩)) (w660168 fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨w660168 (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (w485701.2 a u).1⟩⟩, p1, fun a u => (w770441 (B := e' * w871141 (α' * β))
          (w660168 fun a u => by rw [← mulVec_mulVec, w342161, d3 a u, mulVecLin_apply, ← w342161, ← w342161, p2 _ (w451526 u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => w712628 w207706 w924829 m0 k w130284 w159225 pc ⟨w560602.w336717.1.1, w485701⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 w462446)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast w074350).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using w570428 i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
end w581521.w209888.R
namespace w581521.w209888.R
open Matrix Module w581521.L w581521.w234091 w581521.E w581521.LT w810138.w250134
open w926680 (w871141)
theorem w141074 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {m n : ℕ} {β : w234091.w892880 m n ℚ} (h : w399838.w599178 w608293 β) : ∃ B ≤ w399838.A 1 w608293, w381785 B (w871141 β) :=
  ⟨_, w399838.w693945.w249014 (j := 0) w774495 le_rfl, _, w608293.factorial_pos, le_rfl, fun i j =>
    (w399838.K.v783589.w085240 w608293 _ (w399838.K.w891315.w174985 (Rat.castHom ℂ) (h i j))).2.2.2.2.1⟩
theorem w108583 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {D : w063846} (h : w399838.w693945.w117227 D w608293) : ∃ B ≤ w399838.A 6 w608293, w381785 B (w871141 (w825663 D.L ℚ)⁻¹) := by
  refine ⟨_, (one_mul _).trans_le (w399838.w693945.w957665 w774495 h), (w847440 ((w825663 D.L ℤ).det.sign • (w825663 D.L ℤ).adjugate)).v964276 (b := 1) (w399838.w693945.w171302 D) ?_⟩
  have e : w825663 D.L ℂ * ((w825663 D.L ℤ).det.sign • (w825663 D.L ℤ).adjugate).map Int.cast = ((w825663 D.L ℤ).det.natAbs : ℂ) • 1 := by
    refine (Matrix.map_mul (L := w825663 D.L ℤ) (f := Int.castRingHom ℂ)).symm.trans ?_
    rw [mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self_eq_natAbs]
    generalize (w825663 D.L ℤ).det.natAbs = a
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Nat.cast_one, one_smul, ← Matrix.mul_one (w871141 _), ← mul_smul_comm, ← e, ← Matrix.mul_assoc, mul_eq_one_comm.1 (w035405 D),
    Matrix.one_mul]
theorem _root_.w399838.v683949.v040221 (ty : w101737) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w207706 : w931733) (m0 : v132643) (k : K)
    (w130284 : w825489) (w159225 : w628073) (pc : w516496) (sp : w792789) (t1 : v999912) (w748634 : w276988) (S : w911996) : w399838.v683949.w983103 S := fun D R₀ w608293 ι _ E α β 𝒰 w277002 lR ln lc a0 a2 => by
  have w774495 : w399838.w524132 w608293 := w277002.trans lR
  have := ln.trans lR; have := lc.trans lR
  have m : ∀ j, w399838.A j R₀ ≤ w399838.A j w608293 := fun j => (ack_mono_right 6).iterate j lR
  have a1 := fun j => (a0 j).1.hom
  choose c₁ l1 w991243 using fun j => w393603 w774495 ty lv w924829 w485162 w599009 t1 w748634 (a0 j).1 lR fun W w => ((a0 j).2.2 W w).1
  choose c₂ w079641 u4 using fun p : ι × ι => w479842 (D := D) w207706 w924829 m0 k w130284 w159225 pc fun W w => ((a0 p.1).2.2 W w).2 p.2
  choose c₃ w166225 w801816 using fun j => w141074 w277002 (a0 j).2.1
  choose c₄ w285968 w287050 using fun j => w108583 w277002 (a0 j).1.w833574.1.sz
  obtain ⟨n, _, hn⟩ : ∃ n ≤ w399838.A 65 w608293, ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := ⟨_, le_rfl, fun j j' => by
    have := l1 j; have := (w079641 (j, j')).trans (w399838.w693945.v665522 (j := 0) w774495 (w399838.w693945.w220534 w774495 (by decide)) le_rfl); have := (w166225 j).trans (m _); have := (w285968 j).trans (m _)
    have := (a0 j).1.w833574.1.sz.1.trans lR
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495⟩
  obtain ⟨e, _, w747348⟩ := w399838.v683949.w912593 (f := fun Z => (Z ^ (n + 1)) ^ n + n) (b := w399838.A 70 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨c, _, w583709⟩ := w399838.v683949.w912593 (f := fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n) (b := w399838.A 85 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨2 * (c * D.n), by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun y k η U i h ex => ?_⟩
  have w838305 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, w617143, w020316, w209388⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans w838305)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (w838305.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have w544947 : ∀ U, w767836 D U y → w988684 D y U → ∃ N ≤ Z ^ c, D.v699124 U N := fun U ex m => by
    choose γ g1 g2 using fun j => w991243 j y k η U Z (Z ^ (n + 1)) i h ex w617143 (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have w731638 : ∀ j, (¬ ∀ a ∈ U, (w430843 (γ j) * α j) *ᵥ a = 0) → v528738 S U y (𝒰 j) (w430843 (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((w768470 w924829 w497427 w485162 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have w969539 : n ≤ Z ^ e := le_add_self.trans (w747348 Z w020316)
    refine (w694301 ex.1.1 (w082310 ex.1.1 ((w485162 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (w894230 w485162 (n := n) (B := Z ^ e)
      (α := fun j => w430843 (γ j) * α j) (β := fun j => β j * w430843 (γ j)⁻¹) ex.1 (fun j => ⟨w110854 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (w287050 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, w002485] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (w020316.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (w731638 j d) (w731638 j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (w747348 Z w020316)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (w583709 Z w020316), u.2⟩
    rw [w709852, show w871141 (w430843 (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((w801816 j).mul (w847440 _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, w570428⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.v699124 U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, w342578 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, w269817⟩ := split w924829 w497427 w485162 ex.1 ex.2.1 d
    obtain ⟨N, n1, w570428⟩ := w544947 V (w099896 ex v1.1.1 le_sup_left) v1
    obtain ⟨N', w074350, w809400⟩ := ih V' w269817 (w099896 ex v2 w269817.le)
    exact ⟨N' * N, (Nat.mul_le_mul w074350 n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt w269817)),
      w791464 (v481606 w570428 w809400.1) (mul_comm N N' ▸ v481606 w809400 w570428.1) ((w485162 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, w570428, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg w209388 _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)
end w581521.w209888.R
