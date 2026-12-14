import P.M85912
import P.M59278
import P.M55320

set_option autoImplicit false
noncomputable section
namespace w399838.w764516
open w581521 w693945 Matrix Metric w209888 w209888.w417231
local notation "w250094" => (Polynomial.X : Polynomial ℕ)

theorem w118840 {R a k c₁ c₂ : ℕ} (w774495 : w524132 R) (w924829 : F.w311857) {D : w063846} {C : D.v410370} (c : v783488.w122178 D) (st : w236842 (fun _ : True => w190154 c) k)
    (w144888 : w265926 (fun h : w220970 => w265778 (D := D) h) c₁ c₂) (_ : c₁ ≤ R) (_ : c₂ ≤ R) (pr : w587219 D R) (w855738 : w276988.w664600 a R C)
    (w246440 : w436018 ℂ a c.B) (w253539 : ‖D.y₀‖ ≤ a) : ∃ k₁ ≤ A 30 R, 1 ≤ k₁ ∧ w278384 C k k₁ R := by
  have : R ≤ R := le_rfl
  have w669257 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) w774495)
  obtain ⟨e, e1, he⟩ := w818637 (((w250094 * (R * (1 + R * (1 + w250094))) ^ R + 1 + 3) ^ c₁ + 2) ^ c₂ +
    (w250094 * (R * (1 + R * (1 + w250094))) ^ R + 1 + 3) ^ c₁ + (1 + R * (1 + w250094)) + R * (w250094 + R))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e + 1, w693945.ad w774495 (e1.trans (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495)) (w220534 w774495 (by decide)), e.succ_pos, fun y V B X w624511 o d w468464 w554734 dp => ?_⟩
  replace he := (he X w468464).trans (pow_le_pow_right₀ (by linarith) (e.le_add_right 1))
  generalize X ^ (e + 1) = Z at he ⊢
  obtain ⟨v, v2⟩ := ((w924829 D V y o).2.1 B).1 d
  obtain ⟨K, v1, s0⟩ : ∃ K : ℕ, (∀ i j, |(v i j : ℝ)| ≤ K) ∧ K ≤ X * (R * (1 + R * (1 + X))) ^ R + 1 :=
    ⟨_, fun i j => (pr V y B v o v2 i j).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (mul_nonneg B.cast_nonneg w276988.w338283.le)).le.trans (by
      unfold w276988.v132842; gcongr)⟩
  obtain ⟨n, t, t1, t2, w823203, w748634⟩ := w144888 V y K o (w100812 o d.1 (fun i j => by exact_mod_cast v1 i j) v2.2)
  generalize X * (R * (1 + R * (1 + X))) ^ R + 1 = P at s0 he
  have s1 : (((K + 3) ^ c₁ : ℕ) : ℝ) ≤ (P + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((P + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have w407511 : 0 ≤ R * (X + R) := mul_nonneg w669257.le (by linarith)
  have w215507 := norm_nonneg y
  have w550863 : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have w228407 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have w092168 := Real.add_one_le_exp Z
  refine ⟨Y, by linarith, st _ _ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) w823203 w748634 fun g w425014 hg => ?_⟩
  obtain ⟨i₀, I, -, -, w087246, w105579, w358612⟩ := w855738 c w246440 _ ⟨w964983.P.w350410, w253539⟩ g _ w425014 rfl
  have r : (Real.exp Z)⁻¹ ≤ (w276988.w644468 C (g *ᵥ D.y₀) / R) ^ R := by
    rw [hg, ← Real.exp_neg]
    refine (Real.exp_le_exp.2 (by linarith : -Z ≤ R * (-X - R))).trans ((Real.exp_nat_mul _ _).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _))
    rw [Real.exp_sub]
    exact div_le_div₀ ((Real.exp_pos _).le.trans dp) dp w669257 (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact ⟨i₀, I, w087246.mono (ball_subset_ball r), fun v m => (w105579 v (ball_subset_ball r m)).2, r.trans w358612⟩

theorem w826661 {D : w063846} {R : ℕ} (s : w224615 D R) : w693945.w117227 D R :=
  ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩

theorem w891463 (w109143 : w810138.F.w781405) (w924829 : F.w311857) (fr : v683949.w021657) (el : v683949.w220970) (ke : v683949.w220639) (pi : v683949.w102403) (w410163 : w161089)
    {F : ℕ → ℕ} {S : w911996} (g : w265480 F)
    (nm : w451509 F S) (cn : w276988.w731612 F) (ch : w276988.w832119 F) (w233073 : w276988.w226213 F) (p0 : w458504 F) (w222759 : w276988.w878357 F S) (w855738 : w276988.w633148 F S) :
    w458101 S (w733626 F) := fun D R b s l => by
  have w774495 := s.1
  have w807418 := s.2.1.1
  have s' := w276988.w099830 g s
  obtain ⟨c, w246440, -⟩ := (w276988.w139441.at ch g s 0 1).1
  obtain ⟨k, w456038, st⟩ := w603114 (s' 9).1 c (s' 9).2.1.1 ((v122270 c).trans (s' 9).2.1.1) (w232513 (s' 1) c w246440 (w276988.w283641 g R))
    (w276988.w139441.at cn g s 0 9).2 fun i j => (K.v783589.w085240 _ _ (w246440 (i, j, ()))).1.trans (by
      exact_mod_cast (w693945.ad (s' 1).1 (j := 0) le_rfl (w220534 (s' 1).1 (by decide))).trans (w276988.w283641 g R))
  obtain ⟨c₁, a1, h1⟩ := pi ke D _ (s' 2).1 (w826661 (s' 2)) (w276988.w139441.at p0 g s 0 2)
  obtain ⟨c₂, a2, h2⟩ := el D _ (s' 2).1 (w826661 (s' 2)) ((w410163 _ _ (s' 1).1 (le_trans (show _ ≤ A 9 R from by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply mu w774495 | apply w857491 w774495 | apply w249014 w774495) (g.le R))).imp
    fun _ h => ⟨h.1.trans (w276988.w283641 g R), h.2⟩)
  obtain ⟨k₁, w475049, w303567, nd⟩ := w118840 (s' 9).1 w924829 c st (w789843 h1 h2) (a1.trans (w276988.w283641 g R)) (a2.trans (w276988.w283641 g R))
    (w276988.w139441.at (w973157 g w233073) g s 0 9) (w276988.w139441.at w855738 g s 1 9) w246440 (w276988.w139441.at w233073 g s 0 1).2.1
  exact (w996177 (s' 13).1 w109143 (fun e => (fr e).2.1) (w456038.trans (w276988.w283641 g R)) (w475049.trans (w276988.w283641 g R)) w303567 (s' 13).2.1.1
    ((w857491 w774495 (w957665 w774495 (w826661 s)) (w220534 w774495 (by decide))).trans (w276988.w283641 g R (i := 0)))
    ((nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) w774495⟩).r.trans (J.w844177 g (a := 1) (by decide) R)) (w276988.w139441.at w222759 g s 0 9) nd).imp
      fun _ h => ⟨h.1.trans ((w276988.w283641 g R (k := 18)).trans (w276988.w298627 g l)), h.2⟩
end w399838.w764516
