import P.M38260
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w557516
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open w810138.w527224.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w665433 (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem w217594 (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) k

theorem w553625 (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ, ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have w547309 : 0 ≤ W := by positivity
  obtain ⟨c, hc⟩ := w021302 (W + 2 * M + 1) 1
  refine ⟨c, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have w512847 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ w512847 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ w512847 (Nat.succ_ne_zero _)
  have w911673 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (w911673.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]

theorem w187413 : w753555 := by
  intro w367541 w285968 w811016 w180622 ch w823203 prop w941228 w043647 w436702 g c₀
  obtain ⟨C, hC, hE⟩ := w180622 g
  obtain ⟨C₃, -, hT⟩ := w823203 g
  obtain ⟨cF, hF⟩ := w941228 g
  obtain ⟨c₁, h₁⟩ := w043647 g c₀
  obtain ⟨c₂, h₂⟩ := w436702 g
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := w553625 ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, ?_⟩
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨w079372, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, w573381, w264725⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb w079372
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, w020018, 𝔥, N, w707706, hpr, hN⟩ := w264725 t₁ ht₁
  have F := D.w002935
  obtain ⟨w112801, hc0, -, w242663, h0⟩ := D.base
  rw [← hc0] at h0
  have w209012 := F.mem τ₀ w242663 false
  have hS := F.mem τ hτ false
  have w831843 : ∀ (t : w300491 g) (𝔩 : Lie g), w261936 𝔩 t → w496948 𝔩 t := fun t 𝔩 h => ((w811016 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, w707706, ⟨hpr.1, fun X => ⟨v987712 v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have w917051 : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have w186242 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (w217594 k').trans (Real.exp_le_exp.2 w917051)
  have w510383 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have w019127 : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have w721042 : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have w347809 : 2 ≤ B := w721042.trans (w665433 U)
  have w679729 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have w747348 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact w665433 C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have w583709 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact w665433 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have w462446 : w488775 B v := w006661 w573381 (Real.exp_le_exp.2 (by nlinarith))
  have w513829 : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ w499241 g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → w488775 B (w040329 t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine w006661 ((((hE _ w209012).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ w583709)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 w186242 (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, w533180⟩ := hF (w678029 v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen w347809 (fun γ hγ => by
      have h := (((hE _ w209012).2.2.2 _ (F.mem _ (F.w006465 γ τ₀ w242663) false)).2 _ w679729 (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨w006661 h.1 w747348, w006661 h.2 w747348⟩) w462446 τ hτ
    (w513829 0 (Nat.zero_le _) _ hS (by
      rw [w020018]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ w112801 (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (w831843 _ _ w707706) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a w112801).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : v089970 (ρ false γ).1 (τ false) ∈ w499241 g := F.mem _ (F.w006465 γ τ hτ) false
      have hw : sym (w177209 (ρ false γ) (a.β t₁)) = v089970 (ρ false γ).1 (τ false) := by
        rw [w177209, ← w020018, (w367541 g).1 _ hS']
      have hw' : w177209 (ρ false γ) (a.β t₁) ∈ w624951 g := by
        change sym _ ∈ w499241 g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P w112801 (hΦ p q) hst
        (fun w hw he => ((w533180 w hw).2 B B w347809 (w513829 k' le_rfl _ hw he)).1 (w001993.2 w462446) p q)
        (fun z hz => by
          obtain ⟨w617143, t, ht, w020316, 𝔩, N', w209388, w574720, -⟩ := w264725 z hz
          have h1 := (hT 𝔩 _ N' v (w831843 _ _ w209388) w574720).1
          have h2 := F.mem t ht false
          rw [w020316] at h1 h2
          exact ⟨w617143, by rw [(w533180 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((w533180 _ hw').2 B _ w347809 (w513829 k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, w707706.1.2.1,
    ((w285968 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (w831843 _ _ w707706) hpr).2.2.2.1 _ (key τ' hτ'))⟩

end w810138.w527224.w557516
