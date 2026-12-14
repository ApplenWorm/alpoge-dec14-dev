import P.M89658
import P.M40766
import P.M88122
import P.M11882
import P.M10674

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560

namespace w653397
variable {A : v166225} {q : Nat.Primes}
theorem w996183 (midpoint : v646900) {c : ℝ} (w731930 : w261602 A c) {U T : A.M.F} {h : w354531} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.w152852 U) (w501155 : w904492.w327685 U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * w225675 U.w219048 ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.v345744 q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.v345744 q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.v132842 q).b T ((A.v132842 q).v885041 (μ • U)) - ε * B - 2 * θ * B * w225675 T.w219048 ≤
      (A.v132842 q).b T ((A.v132842 q).v885041 ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have w314287 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * w225675 U.w219048 := mul_nonneg μ.2 (w603083 _)
  have w858269 : 0 ≤ B := s0.trans hB
  have w043798 : ∀ y z : A.M.F, (A.v132842 q).v885041 (h • y) = h • (A.v132842 q).v885041 y ∧
      (A.v132842 q).b (h • z) (h • (A.v132842 q).v885041 y) = (A.v132842 q).b z ((A.v132842 q).v885041 y) := fun y z => A.w504797 q h y z _
  have norm : w225675 (h • U).w219048 = w225675 U.w219048 := by
    rw [← (A.v132842 q).w128974, ← (A.v132842 q).w128974, (w043798 U U).1, ← _root_.dist_smul h ((A.v132842 q).v885041 U),
      (A.w713460 q h v887503.o).2]
  have cross : ∀ w Θ : A.M.F, A.w152852 w → A.w152852 Θ → w904492.w327685 w R → w904492.w327685 Θ R → w225675 Θ.w219048 = w225675 U.w219048 →
      A.B.v345744 q ((N : ℝ≥0) • w) Θ ≤ η → A.B.w299765 q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (w731930.cross q w Θ R N μ f f' l l' w314287).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.v132842 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.v481252 h) w501155 (w352097.w028290 w501155 h) norm c₁)
    (cross (h • U) U (fin.v481252 h) fin (w352097.w028290 w501155 h) w501155 rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + w225675 (μ • U).w219048 * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), w560912.w500733, w889675]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.tow058570.w527087 h μ U).symm
  have w994276 := (abs_le.1 (((A.v132842 q).w453492 T (h • T)).2.2.2.2 ((A.v132842 q).v885041 (μ • h • U)) v887503.o
    ((A.v132842 q).w453492 _ T).2.1 (A.v132842 q).w464316)).1
  rw [(A.v132842 q).w206923, (A.v132842 q).w206923, (A.v132842 q).w128974, w560912.w500733, w889675, norm] at w994276
  have w118672 : (A.v132842 q).b (h • T) ((A.v132842 q).v885041 (μ • h • U)) = (A.v132842 q).b T ((A.v132842 q).v885041 (μ • U)) := by
    rw [swap, (w043798 (μ • U) T).1, (w043798 (μ • U) T).2]
  have prod := mul_le_mul ((w560912.w473092 (L := A.M.Sub Unit) A.v296260 T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) w858269
  have := mul_le_mul_of_nonneg_left err (w603083 T.w219048)
  rw [mul_smul, w658576 μ]
  linarith
end w653397

theorem w302977 : w613121 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, w073250⟩ := R.w427422
  have all := (gram K dep τ hN hS).all
  have w586492 : 0 ≤ w113447 K.S (v604374 K dep τ) 0 := Real.sqrt_nonneg _
  generalize w113447 K.S (v604374 K dep τ) 0 = g at w073250 all w586492
  have w828684 := hN.w955518
  have w146188 := hN.w885716
  have w197828 := hN.w317451 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.w848826
    rw [← hN.w085039]
    ring
  have w270717 : 100 * K.w485201 60 ≤ K.lam := (hN.w059576 (by norm_num)).trans_eq v479324.w306008.w962076
  have w579721 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left w146188.le (hN.v523752 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * w225675 (R.U l).w219048 ≤ m * (g / √2 ^ l + 2 * K.w485201 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (w073250 l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have w010263 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.w485201 29) ^ 2 := by
      rw [hB, hθ, v479324.w306008.w759747]
      field_simp
    have h₃ : 100 ≤ K.w485201 29 := le_trans (by linarith [hN.w829988 (i := 30) (by norm_num)])
      (hN.w059576 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.w224968 K.S.w890138.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.v132842 q).b T (R.v749107 q m) - l * (ε * B + 2 * θ * B * w225675 T.w219048) ≤
      (A.v132842 q).b T ((A.v132842 q).v885041 ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, v162585.v749107]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * w225675 (R.U l).w219048 ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self w586492 (root l).1]
      have step := w653397.w996183 midpoint K.S.w727006.twist (w073250 l lt.le).1.1 (w073250 l lt.le).1.2.1 w010263
        (hθ ▸ (div_le_one (hN.w654653 25)).2 (hN.v523752 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.v132842 q).w459121 T ((A.v132842 q).v885041 ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.v132842 q).w128974, w560912.w500733, w889675] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.w485201 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have w744651 := w603083 T.w219048
  have w271445 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have w858269 : 0 ≤ B := hB ▸ by positivity
  have tot : (A.v132842 q).b T (R.v749107 q m) ≤ m * ((K.lam + 2 * K.w485201 2) * w225675 T.w219048 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) w744651
    have h₂ := mul_le_mul_of_nonneg_right w271445 (show 0 ≤ ε * B + 2 * θ * B * w225675 T.w219048 by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * w225675 T.w219048) =
        m * (2 * K.w485201 2 * w225675 T.w219048 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, v479324.w306008.w759747]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have w222759 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.w846178.1]
  have w096418 := hN.w317451 2
  have fst : K.L * (K.lam + 2 * K.w485201 2) ≤ K.w485201 11 * K.J := by
    have h₁ : K.L * K.lam = K.w485201 13 * K.J := by rw [← v479324.w306008.w962076, v479324.w306008.w905924]
    have h₂ : K.L * K.w485201 2 = K.w485201 15 * K.J := v479324.w306008.w905924 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.w059576 (i := 11) (j := 13) (by norm_num)) hN.w705503.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.w059576 (i := 11) (j := 15) (by norm_num)) hN.w705503.le
    have h₅ := mul_pos (hN.w317451 11) hN.w705503
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.w485201 2) * w225675 T.w219048 + (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.w485201 2) * w225675 T.w219048 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right w222759 (by positivity)
    _ = K.L * (K.lam + 2 * K.w485201 2) * w225675 T.w219048 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.w085039]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst w744651) le_rfl

end w439130.w906888.w682013.v992012
