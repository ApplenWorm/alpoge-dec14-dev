import P.M99922
import P.M45664

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.R
open Matrix Module NumberField w581521.L w581521.w234091 w581521.E w810138.w250134
open w692049 (w793557 v080436 v155653)
open scoped IntermediateField
theorem _root_.w399838.v683949.v180813 (f1 : w230523.w459039) (lv : F.w249175) (w497427 : F.w973823) (w485162 : F.w814132) (c2 : F.w171972) (m0 : v132643) (w748634 : w276988) (t1 : w700457) (w753228 : w706953)
    (w317680 : w001289) (S : w911996) : w399838.v683949.w282952 S := by
  rintro D U₀ D' w804857 w608293 n w879939 w151872 w774495 w232229 iso ⟨c, _, core⟩ ⟨w593578, _, w620783⟩
  haveI : NumberField (⊥ : w870640) := ⟨⟩
  have : (NumberField.discr (⊥ : w870640)).natAbs ≤ w608293 := by
    rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ), discr_rat]; exact le_trans (by decide) w774495
  obtain ⟨c₁, _, w747348⟩ := w399838.v683949.w912593 (f := fun W => (3 * (W + (NumberField.discr (⊥ : w870640)).natAbs)) ^ w593578) (b := w399838.A 5 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨c₂, _, w583709⟩ := w399838.v683949.w912593 (f := fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ w593578) (b := w399838.A 20 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨c₃, _, w462446⟩ := w399838.v683949.w912593 (f := fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂) (b := w399838.A 30 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨c₄, _, w810668⟩ := w399838.v683949.w912593 (f := fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃) (b := w399838.A 40 w608293)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow) (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨2 * c₄, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun y hy y' hy' k η U U' t B β e e' ψ w674330 h1 w399631 h2 gp ex w807418 w731930 w265582 => ?_⟩
  specialize w620783 y hy y' hy' k η U U' t B β e e' ψ w674330 h1 w399631 h2 gp ex w807418 w731930 w265582
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have w838305 : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at w620783 ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at w620783 x0 w838305
  have w236842 : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ w593578 → a ≤ (3 * W') ^ w593578 := fun d r W W' a w247127 w187560 w850106 w392929 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at w187560 w850106 w392929 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) w593578).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : w508236 D.n} {σ u}, (∀ a ∈ V, w776185 D z a) → (S.C D).w180751 σ z z u → w570455 V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ w599269 ψ q N := fun W r w247127 w187560 w575353 w080042 => by
    obtain ⟨w850106, w392929, w705478, w231367⟩ := x0 W w247127
    obtain ⟨p, v, E₁, P, p1, p2, w042049⟩ := w620783 ⊥ r (by simp) w575353
    replace p2 := (w236842 _ r W _ (p + E₁) w247127 le_self_add le_add_self (w187560.trans le_self_add) (by exact_mod_cast p2)).trans (w747348 W w705478)
    obtain ⟨K, _, w456038, w475049⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.w336717.1, gp.w336717.2.imp fun _ u => ⟨u.1.trans w392929, u.2⟩⟩, gp.w524655.1,
      fun i => (gp.w524655.2.1 i).trans (Int.ofNat_le.2 w392929), gp.w524655.2.2⟩ ex (w807418.imp fun _ u => ⟨u.1.trans w392929, u.2⟩) w731930
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, w087246, w105579, w358612, -⟩ := w042049 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right w080042).symm⟩
    have w303567 := (w475049 p E₁ x 𝔱 δ v.hp.1 w087246 w105579 w358612).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', w182631, w682313, w734003⟩ := w620783 K (r * p) (w456038.trans n.le_succ) (Nat.mul_pos w575353 v.hp.1.pos)
    replace w682313 := (w236842 _ _ W _ (p' + E₂) w247127 le_add_self (w303567.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul w187560
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast w682313)).trans (w583709 W w705478)
    have w915672 := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 w182631).coprime_mul_right_right
    have ne : p ≠ p' := fun e => w182631 (e ▸ dvd_mul_left p r)
    have w110838 := isLeast_csInf (s := {N | w599269 ψ (p * p') N}) (w392876 w485162 gp.w336717.1.1 ex.1 w731930 _)
    generalize sInf {N | w599269 ψ (p * p') N} = N at w110838
    obtain ⟨M₀, m1, w066881, w894543, w258653⟩ := w150450 (w915672.coprime_dvd_right w080042) (N ^ c)
    obtain ⟨x, 𝔱, δ, w087246, w105579, w358612, -, w862949, -⟩ := w042049 M₀ ⟨m1, w066881, w894543.coprime_mul_right_right⟩
    obtain ⟨x', w123008, δ', -, w343697, w330112, w622047, -, w092675⟩ := w734003 M₀ ⟨m1, w066881, w894543.coprime_mul_left_right⟩
    replace w105579 := w105579.le (E' := E₁ + E₂) le_self_add
    replace w343697 := w343697.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, w915672, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans w682313))) (w462446 W w705478), w110838.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795⟩ := (w475049 p _ x 𝔱 δ v.hp.1 w087246 w105579
      (w358612.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' w123008 δ' N v'.hp.1 ne (w915672.coprime_dvd_right w080042) w343697
        (w330112.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) w622047 w110838
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have w223984 : ∀ a i, a ≤ Y ^ i → i ≤ 2 * w151872 + 4 → (a : ℝ) ≤ Y ^ (2 * w151872 + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x w141602 δ}, v261831 D y U t (E₁ + E₂) x w141602 δ → w141602 = 𝔱 ∨ w141602 = w123008 → ∃ k' : w870640, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (w151872 + 1) ∧ ∀ k'' : w870640, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * w151872 + 4) →
          w806778 S M 𝒢 k'' (Y ^ (2 * w151872 + 4)) x := fun T o => by
      obtain ⟨N', n1, w570428⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 w570428 T.tor.1.1 (T.v939934 w497427)
      have w560602 := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) w151872
      obtain ⟨k', w531508, w142267, a7⟩ := w646030 S f1 lv c2 m0 w748634 w317680 a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => w029795 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (w158629 T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (w158629 T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', w531508, w142267.trans (Nat.mul_le_mul_right Y (a2.trans w560602)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast w223984 _ _ w560602 (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp w105579 (.inl rfl)
    obtain ⟨k₂, _, a3, w560602⟩ := sp w343697 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 w748634 w317680 w399631
    obtain ⟨k₃, _, w531508, w142267⟩ := w646030 S f1 lv c2 m0 w748634 w317680 w674330 h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => w029795 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨w753228 D _ _ _ _ U (m g) gp.w336717.1.1, fx (fun a u => gp.w524655.1.2 a u.1 ((w605519 _ _).trans (neg_eq_zero.2 u.2))) (m g),
        w265582 _ _ _ (w183225.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := w223984 _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (w531508.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have w955566 := w223984 Y 1 (pow_one Y).ge (by omega)
    have w595379 := w258653 M w969539 g1.2.2.1.1 w731638
    obtain ⟨f1, f2, w207706, w816711, w337210, w182488, ι, Y', w544219, w075745, w769193⟩ := g1
    have := w232229 D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, w207706, w816711.trans w955566, w337210.trans w955566, w182488.trans w955566, ι, Y', w544219,
      w075745.trans w955566, w769193⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (w142267 _ _ inferInstance le_sup_right
        (w231367.trans (w223984 W 1 (by rw [pow_one]; omega) (by omega))) a7) (w560602 _ inferInstance (le_sup_right.trans le_sup_left) a7) ne w731638
      (by exact_mod_cast w223984 (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (w405602 w862949 le_self_add w595379)
      (w405602 w092675 le_add_self w595379) w002667 w817409
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) w393090.not_ge
  obtain ⟨W, w247127, w187560, w850106⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans w838305)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (w838305.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, w087246, w105579, w358612, j, w862949⟩ := pair W 3 w247127 w187560 three_pos dvd_rfl
  obtain ⟨q', N', w343697, w330112, w622047, j', w092675⟩ := pair (3 * W ^ c₃ + W) (3 * q) (w247127.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at w087246)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (w343697.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos w358612 w622047, 0, fun i l => ?_⟩, ?_⟩
  · convert ((w092675 i l).smul (a * N)).add ((w862949 i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg w850106 c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans w105579) (le_self_add.trans w330112)).trans (w810668 W (by omega))
end w581521.w209888.R
