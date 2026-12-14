import P.M34713
import P.M98760
import P.M80829
import P.M58825

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
attribute [local irreducible] w399838.A
theorem w821311 : w399838.H.w807701 := by
  intro w924829 w444202 cls s1 s2 S D ζ w608293 m₀ w684624 w133764 w277002 w942729
  have w774495 := w684624.w833574.w641148
  choose m c w693447 qc sp using fun t => (show w399838.w293061.w236753 t by cases t; exacts [s2, s1]) D _ ζ w684624.w882505 m₀ w608293 w684624.w684624 w277002 w133764
  choose e w745872 he using fun t => w399838.w693945.v687841 (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (w684624.up (w399838.w693945.v381367 le_rfl)) (w399838.w693945.v381367 w277002) (w693447 t) (qc t) (w399838.w693945.w702372 w942729))
  choose d w914363 hd using fun t => w299695.w086616.ex <| ((w299695.w086616.v011996.pow (c t)).add (w299695.w086616.const 1)).add
    ((w299695.w086616.v011996.pow (c t)).mul ((((w299695.w086616.v011996.pow (c t)).mul (w299695.w086616.v011996.pow (c t))).mul w299695.w086616.v011996).pow (e t)))
  replace w914363 : ∀ t, d t ≤ w399838.A 340 w608293 := fun t => by
    rw [w914363]
    have := qc t
    have := w745872 t
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := w914363 true
    have := w914363 false
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun w131407 s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((w924829 D U y (w581521.L.w115923 a1)).2.1 N).1 den
  have w966260 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have w702372 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have w512593 := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have w260135 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := v738330 (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (w839332 (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, w521768 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ v893965 (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ w839332 (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, w075445, n⟩ := w444202 k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, w075445, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr w260135 hk hq
    have hd := hd t P w260135
    have w413276 : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd w413276
    have w276576 := Nat.mul_le_mul w413276 w413276
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P w276576
    have w780697 : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos w413276 (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have w565278 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 w413276
    have w579066 : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := v426013.v812981 (W := w056596 (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, w747348, w583709, w462446, w810668, w623347⟩
        refine ((he t I x k' y' U N _ v r w w747348 (w623347 _ w780697).1 w583709 ⟨a1, a2⟩ pr (w260135.trans u1) (w462446.trans w780697)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (w623347 _ w780697).2).resolve_left fun h => w131407 (w259692 h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have w694113 : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith
end w581521.H.U
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
attribute [local irreducible] w399838.A
theorem w296938 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (S : w911996) (D : w063846) (sz : ∃ c ≤ w608293, w399838.H.w489943 S D c) (w570589 : ∃ c ≤ w608293, w399838.H.w962156 S D c) :
    ∃ c ≤ w399838.A 9 w608293, w399838.w587303 (S.C D) c := by
  obtain ⟨c, q, sz⟩ := sz
  obtain ⟨c', q', w570589⟩ := w570589
  refine ⟨(c + 2) * (c' + 3), by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun y k N hk hN => or_iff_not_imp_right.2 fun no => ?_⟩
  obtain ⟨k₀, g⟩ := w067910 hk
  haveI := hk.2.1
  haveI := g.1.2.1
  haveI : NumberField k₀ := {}
  have d0 : (Module.finrank ℚ k₀ : ℝ) ≤ Module.finrank ℚ k := Nat.cast_le.2 (IntermediateField.finrank_le_of_le_right (g.2 k hk))
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have l1 : 1 ≤ Real.log (3 * N) := by
    obtain ⟨_, -, -, n, -⟩ := hN
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have w247127 := le_mul_of_one_le_right (zero_le_one.trans d1) l1
  have w187560 := le_mul_of_one_le_left (zero_le_one.trans l1) d1
  rw [pow_mul] at no ⊢
  obtain ⟨a1, a2⟩ : Module.finrank ℚ k₀ + Real.log (3 * N) + 2 ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) ∧
      2 * ((Module.finrank ℚ k₀ : ℝ) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) := by
    have u := pow_le_pow_left₀ (by positivity) (add_le_add (d0.trans w247127) (le_refl 2)) c
    generalize Module.finrank ℚ k * Real.log (3 * N) = W at w247127 w187560 u ⊢
    have u1 : 1 ≤ (W + 2) ^ c := one_le_pow₀ (by linarith)
    have w780697 : 2 * W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    rw [pow_add]
    exact ⟨by nlinarith, by nlinarith⟩
  generalize (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) = A at no a1 a2 ⊢
  have A2 : 2 ≤ A := by linarith [(Module.finrank ℚ k₀).cast_nonneg (α := ℝ)]
  have A1 : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
  obtain ⟨η, h⟩ := w302272 g.1
  have st : ∀ n : ℕ, (S.C D).v489348 k₀ y (η * (1 / 2) ^ n + A * (A ^ c' + 1)) := fun n => by
    induction n with
    | zero => exact w622312 h le_rfl (by rw [pow_zero, mul_one]; exact le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      refine w622312 (sz y k₀ _ g.1 ((w570589 y k₀ N _ A g hN ih a1).resolve_right fun ⟨U, X, w747348, w583709, w462446, w810668, w623347⟩ =>
        no ⟨U, X, w747348, w583709, w462446, w810668, w623347.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩)) le_rfl ?_
      have := ih.1
      refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' two_pos).2 a2) (by positivity)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul η).eventually_lt_const
    (by rw [mul_zero]; exact one_pos)).exists
  refine w622312 (st n) (g.2 k hk) ?_
  have : 4 * A ≤ A ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 A2) (sq_nonneg (A + 1))]
  rw [pow_add]
  nlinarith
theorem w314846 {D : w063846} {C : D.v410370} {c c' : ℕ} (h : w399838.w587303 C c) (l : c ≤ c') : w399838.w587303 C c' := fun y k N a b => by
  have : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have e := pow_le_pow_right₀ (show 1 ≤ Module.finrank ℚ k * Real.log (3 * N) + 2 from
    one_le_two.trans (le_add_of_nonneg_left (by positivity))) l
  exact (h y k N a b).imp (w622312 · le_rfl e) fun ⟨U, X, p, q, r, s, t⟩ => ⟨U, X, p, q, r, s, t.trans e⟩
theorem w038255 : w399838.H.w365185 := fun S D _ w774495 sz w570589 => let ⟨_, q, h⟩ := w296938 w774495 S D sz w570589; w314846 h q
theorem w514559 : w399838.H.w196864 := fun w133764 w888608 w570589 ht S D R i => by
  have w774495 := i.w833574.w641148
  have u : R ≤ w399838.A 20 R := w399838.w693945.v381367 le_rfl
  obtain ⟨ζ, a, z, e, m, b, w942729⟩ := w888608 D _ R w774495 i.r i.cl i.w942729
  exact w314846 (ht S D (w399838.A 380 R) (w399838.w693945.w641148 w774495) (w399838.w693945.w702372 i.sz) (w399838.w693945.v687841 (w570589 S D ζ _ m ⟨i.w833574.up u, z, ⟨w399838.w693945.w641148 w774495, i.r.trans u, a, w399838.H.w769968 i.cl u⟩,
    w399838.w693945.w702372 i.w222759, w399838.w693945.w702372 i.w596958, e⟩ (w133764 S D) (b.trans u) (w399838.w693945.w702372 w942729)))) (w399838.w693945.w400815.le.trans (w399838.w693945.w743159 (by decide)))
end w581521.w399875.w497977
