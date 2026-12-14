module
public import P.M91245

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w353565 v234420 v620471 w537993 w687751 w163605)
export _root_.w357961.w080701 (w861565 w194841 w580555 w028810)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (w637976 v929462 w485201 t w109547)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253
end w357961.w534253
open w357961.w534253
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w565168
open _root_.w357961 _root_.w357961.w080701
open w903466

theorem w433810 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : v489123 η ≤ η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) hd
  refine (Real.log_le_sub_one_of_pos hq).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

theorem w123383 :
    ∀ᶠ s : Sc in v620471, v489123 s.v066965 ≤ 1 / 100 ∧ (w999028 s.v066965 s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [w028810 100, w580555] with s ht hp
  have hu : s.t⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1 : s.v066965 ≤ 1 / 100 := by
    change s.t⁻¹ ^ 2 ≤ _; nlinarith [inv_nonneg.2 (by linarith : 0 ≤ s.t)]
  refine ⟨(w433810 (by change 0 ≤ s.t⁻¹ ^ 2; positivity) (by linarith)).trans h1, ?_⟩
  rw [w999028, Real.coe_toNNReal', v579514]
  exact max_le (by nlinarith [hp.1, hp.2.1]) (by linarith [hp.1, hp.2.1])

theorem w922450 {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (w513829 : 1 ≤ J) (p : w353565 C₀ J) :
    J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ w513829 (by omega)).trans p.2.1

open Classical in
theorem w446868 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => w748927 K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p)
    (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))) ?_
  intro i hi j hj (hq : ((i : ℕ) + 1) / p = ((j : ℕ) + 1) / p)
  have hm : ((i : ℕ) + 1) % p = ((j : ℕ) + 1) % p := (CharP.natCast_eq_natCast K p).1
    ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have e1 := Nat.div_add_mod ((i : ℕ) + 1) p
  have e2 := Nat.div_add_mod ((j : ℕ) + 1) p
  rw [hq, hm] at e1
  exact Fin.ext (by omega)

theorem w785398 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J,
    v234420 (w748927 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.w253057 C₀)) s.J⁻¹ := by
  filter_upwards [w163605 2] with s w513829 p c
  have : Fact (p.1 : ℕ).Prime := ⟨p.1.2⟩
  have hc := w446868 (AlgebraicClosure (ZMod (p.1 : ℕ))) (p.1 : ℕ) (s.w253057 C₀) c
  set N := s.w253057 C₀ + 1
  have hN : s.J ^ 2 ≤ (N : ℝ) := by
    simp only [N, Sc.w253057]; push_cast; linarith [Nat.lt_floor_add_one (s.J ^ (3 * C₀)),
      pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by omega : 2 ≤ 3 * C₀)]
  have hP : 2 * s.J ≤ ((p.1 : ℕ) : ℝ) := by nlinarith [w922450 h₀ (by linarith) p]
  have h1 : 1 ≤ (N : ℝ) / (2 * s.J) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (Nat.cast_le.2 hc).trans ?_
  calc ((N / (p.1 : ℕ) + 1 : ℕ) : ℝ) ≤ N / (2 * s.J) + N / (2 * s.J) := by
        push_cast; linarith [(Nat.cast_div_le : ((N / (p.1 : ℕ) : ℕ) : ℝ) ≤ _),
          div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ N) (by positivity) hP]
    _ = s.J⁻¹ * Fintype.card (Fin (s.w253057 C₀ + 1)) := by
        rw [Fintype.card_fin]; field_simp; ring

theorem w566135 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ) :
    ∀ᶠ s : Sc in v620471, ∀ k' ≤ k, 100 * Real.log (s.v115716 n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [w537993 n (by omega : 1 ≤ C₀), w163605 3, w580555,
    w028810 (100 * (k + 1) * ((n + 4) * C₀ + 21))] with s hD w513829 hp ht k' hk
  have hb : 3 ≤ s.v929462 n C₀ := by
    have := Nat.le_ceil (s.J ^ ((n + 4) * C₀ + 20))
    have := le_self_pow₀ (show 1 ≤ s.J by linarith) (show (n + 4) * C₀ + 20 ≠ 0 by omega)
    exact_mod_cast (show (3 : ℝ) ≤ s.v929462 n C₀ by rw [Sc.v929462]; linarith)
  have hle : s.v115716 n C₀ k' ≤ s.v929462 n C₀ ^ (k + 1) := by
    have := Nat.pow_le_pow_right (by omega : 0 < s.v929462 n C₀) hk
    have := Nat.one_le_pow k' _ (by omega : 0 < s.v929462 n C₀)
    rw [Sc.v115716, pow_succ]; nlinarith
  have w463900 : Real.log (s.v115716 n C₀ k') ≤ ((k + 1 : ℕ) : ℝ) * s.w637976 n C₀ := by
    rw [Sc.w637976, ← Real.log_pow]
    exact Real.log_le_log (by have := s.w361384 n C₀ k'; positivity) (by exact_mod_cast hle)
  push_cast at w463900
  have h1 := mul_le_mul_of_nonneg_left hD.2.1 (show (0 : ℝ) ≤ k + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ s.t by linarith [hp.1])
  nlinarith [hp.1]

theorem w336786 (n C₀ : ℕ) :
    ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [w861565 (n * (1 + C₀)) 1, w580555] with s hl hp p
  have w513829 : 0 < s.J := by linarith [hp.1, hp.2.1, hp.2.2]
  have w159769 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + C₀ * s.t := by
    refine (Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.t]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast; rw [Real.log_pow]
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n), (C₀.cast_nonneg : (0 : ℝ) ≤ C₀), hp.2.2]

theorem w457071 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ k,
    ((s.w253057 C₀ + 1 : ℕ) * (s.v115716 n C₀ k : ℝ)) / s.v115716 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [w163605 6] with s w513829 k
  have hY : s.J ^ (3 * C₀) * s.J ^ 4 * 6 ≤ (s.v929462 n C₀ : ℝ) := by
    rw [Sc.v929462, ← pow_add]
    nlinarith [Nat.le_ceil (s.J ^ ((n + 4) * C₀ + 20)), pow_succ s.J (3 * C₀ + 4),
      pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by nlinarith : 3 * C₀ + 4 + 1 ≤ (n + 4) * C₀ + 20),
      (by positivity : 0 ≤ s.J ^ (3 * C₀ + 4))]
  have w790653 : (s.w253057 C₀ : ℝ) + 1 ≤ 2 * s.J ^ (3 * C₀) := by
    rw [Sc.w253057]; linarith [Nat.floor_le (by positivity : 0 ≤ s.J ^ (3 * C₀)),
      (one_le_pow₀ (by linarith) : 1 ≤ s.J ^ (3 * C₀))]
  have hB1 : 1 ≤ (s.v929462 n C₀ : ℝ) ^ k :=
    one_le_pow₀ (by exact_mod_cast Nat.ceil_pos.2 (pow_pos (by linarith) _))
  rw [Sc.v115716, Sc.v115716, div_le_iff₀ (by positivity), inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  push_cast; rw [pow_succ (s.v929462 n C₀ : ℝ) k]
  nlinarith [mul_le_mul_of_nonneg_right w790653
      (by positivity : 0 ≤ ((s.v929462 n C₀ : ℝ) ^ k + 2) * s.J ^ 4),
    mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (s.v929462 n C₀ : ℝ) ^ k),
    (by positivity : 0 ≤ s.J ^ (3 * C₀) * s.J ^ 4)]

theorem w070020 : ∀ᶠ s : Sc in v620471, (s.w456816 16 : ℝ) = s.w109547 16 ∧ s.w109547 16 * s.lam ^ 4 ≤ 1 ∧
    s.w109547 16 ≤ 1 ∧ s.w109547 17 ≤ 1 / 2 ∧ ∀ r : ℕ, r * s.w109547 16 ≤ s.lam ^ 4 →
      80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.w109547 16 ≤ 1 / 2 := by
  filter_upwards [w194841 2, w687751 80 60] with s hl w513829
  have hu0 : 0 < s.lam⁻¹ := inv_pos.2 (by linarith)
  have hu2 : s.lam⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have w462571 : ∀ a b : ℕ, s.lam⁻¹ ^ (a + b) * s.lam ^ b = s.lam⁻¹ ^ a := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, mul_one]
  have h1 : ∀ a : ℕ, s.lam⁻¹ ^ a ≤ 1 := fun a => pow_le_one₀ hu0.le (by linarith)
  simp only [Sc.w109547, Sc.w456816]
  refine ⟨Real.coe_toNNReal _ (by positivity), (w462571 12 4).le.trans (h1 12), h1 16,
    (pow_le_of_le_one hu0.le (by linarith) (by norm_num)).trans hu2, fun r hr => ?_⟩
  have w748506 : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (show 0 ≤ s.lam ^ 16 by positivity)
    rwa [mul_assoc, (w462571 0 16 : s.lam⁻¹ ^ 16 * s.lam ^ 16 = _), pow_zero, mul_one,
      ← pow_add] at this
  constructor
  · rw [← div_eq_mul_inv, div_le_one
      ((mul_pos (by norm_num) (pow_pos (by linarith) 60)).trans_le w513829)]
    nlinarith [(by simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) w748506 3 :
      (r : ℝ) ^ 3 ≤ s.lam ^ 60)]
  · have hs : √(r : ℝ) ≤ s.lam ^ 10 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by linarith [show (s.lam ^ 10) ^ 2 = s.lam ^ 20 by ring]⟩
    calc 9 * √(r : ℝ) * s.lam⁻¹ ^ 16 ≤ 9 * s.lam ^ 10 * s.lam⁻¹ ^ 16 := by gcongr
      _ = 9 * s.lam⁻¹ ^ 6 := by rw [← w462571 6 10]; ring
      _ ≤ 1 / 2 := by linarith [pow_le_pow_left₀ hu0.le hu2 6]

theorem w726587 (a : ℕ) :
    ∀ᶠ s : Sc in v620471, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.w485201 a * s.lam := by
  filter_upwards [w861565 (43 ^ 2) (2 * a + 2), w580555] with s hl hp
  have hq := Real.sq_sqrt (show 0 ≤ s.lam by linarith)
  have w776949 : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le
    (by linarith [show (43 * s.t ^ (a + 1)) ^ 2 = 43 ^ 2 * s.t ^ (2 * a + 2) by ring])
  have hsq : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * s.t * √s.lam :=
    Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith [hp.1]) (Real.sqrt_nonneg _),
      by rw [mul_pow, hq]; nlinarith [hp.1, hp.2.1]⟩
  have h := mul_le_mul_of_nonneg_right w776949 (Real.sqrt_nonneg s.lam)
  have h1 : (1 : ℝ) ≤ s.t ^ (a + 1) := one_le_pow₀ (by linarith [hp.1])
  have w171806 : 0 ≤ (s.t - 2) * (√s.lam - 43) := mul_nonneg (by linarith [hp.1]) (by linarith)
  rw [pow_succ] at h
  rw [Sc.w485201, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (by linarith [hp.1]) a)]
  calc (3 + 20 * √(2 * s.t ^ 2 * s.lam + 1)) * s.t ^ a ≤ (43 * s.t * √s.lam) * s.t ^ a :=
        mul_le_mul_of_nonneg_right (by nlinarith [hp.1]) (pow_pos (by linarith [hp.1]) a).le
    _ ≤ s.lam := by nlinarith

end w357961.w534253.w357961.w080701.w565168
