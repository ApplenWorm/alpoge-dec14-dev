import P.M52969
import P.M89270
import P.M62553
import P.M19083
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)
open w810138.w250134
open w810138 (ex)
variable {D : w063846} {M k : ℕ} {f : w295602 D.n ℝ → ℂ} {x y : w295602 D.n ℝ}
theorem w570643 (w309379 : w399838.W.w006174.w132959) (cn : w731612) (tr : w975152) (w379032 : w584338) (nd : w278384) {D₀ : w063846} (s₀ : v699051 D₀) (n : ℕ) : w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 3) w399838.w930260.w943200 fun (c : ℕ) => ∀ (D : w063846) ι (X Z k : ℕ) f, v699051 D →
    D.n ≤ n → w748115 D₀ D ι X X → 0 < k → f ∈ D.w414667 → (∀ y ∈ D.X, w225675 D k f y ≤ 1) → ∀ x, w739545 D Z x →
      ∃ y, w739545 D ((X + 2) ^ c) y ∧ w225675 D k f x ≤ (X + Z + 2) ^ (c * k) * w225675 D k f y := .up (.w095575 (j := 892) (w139522 cn tr w379032 nd s₀ n) fun R _ s =>
  ⟨w399838.A 892 R, le_refl (w399838.A 892 R), w399838.W.w006174.w139522 w309379 (w399838.w930260.w428210.1 s.1) s.2 s₀⟩)
theorem w673951 (w142267 : w810138.w456837) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 3) w399838.w930260.w943200 fun (C : ℕ) => ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := ⟨((n + 9) * (n + 9)) ^ n, w399838.w930260.w844347.w746703 n⟩
theorem w663596 (w309379 : w399838.W.w006174.w132959) (ch : N.w722121) (lv : F.w249175) (w924829 : F.w311857) (cn : w731612) (w541791 : w383603) (w236842 : w671498) (co : v715206.w546966) (w142267 : w810138.w456837) : w119009 := by
  intro tr w193343 _ nu hl w379032 w456816 w685942 nd w794211 w130284 D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := w570643 w309379 cn tr w379032 nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := w456816 n
  obtain ⟨w319233, w914293⟩ := w685942 n
  obtain ⟨c₆, w143460⟩ := w794211 n
  obtain ⟨w114470, w715908⟩ := w130284 n
  obtain ⟨w509120, w474947⟩ := w673951 w142267 n
  obtain ⟨w268302, w519930⟩ : w399838.w930260.w497977 fun W => W + (W + 3) ^ w319233 := .v376620 <| show w497977 _ from by pb
  obtain ⟨e, he⟩ : w399838.w930260.w497977 fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ w114470 * w509120) ^ 2 * ((w268302 * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := .v376620 <| show w497977 _ from by pb
  refine ⟨e, fun D ι X k j f w233073 hn w910061 a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := w910061.2.2.2.2.1
  have w674330 : D.v463352 D 1 := (show w430843 (1 : w473129 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (v783488.w851393.w206181 (D.w499190 3).one_mem)
  have w807418 : ∀ B, 0 < B → w921278 B (1 : w427199 D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : w816164 D (D.w499190 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn w233073 dt 1 1 _ w674330 (w807418 1 one_pos) (w035235.ge w350410)
  beta_reduce
  obtain ⟨u₀, u1, w780697, w991243⟩ := w143460 D X hn w233073 dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have w456038 : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 w780697 w991243 w456038 ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := w991243 y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 w456038) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have w801816 := w236842 D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ v376252 D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (w780697 y m) 2⟩
  obtain ⟨s, s1, s2⟩ := w715908 D X hn w233073 dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, w151962 c₃ D 1 p (d := v426578 D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : v426578 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have w247127 := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have w187560 := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at w247127 w187560
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, w694113⟩ := w474947 _ en (((l + 1) * w268302 * c₁ + c₂ + 1) * (k + k₀))
  refine w615611 (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ w114470) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (w268302 * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.w387038 3 k fun x => ∑ i, u i * f i x := w484330.1 (w724403 (fun i => w430874 le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (w403806 w924829 _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, w207706⟩ := w218992 cn (w186267 g u1) (w541395 ch cn w541791 co (w186267 g u1) (v715206.w565299 w541791 three_pos g w801816)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 w207706 v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F w233073 hn w910061 K0 f1.1 f2 x (by_contra fun w408590 => (w207706.trans_le (w914293 D X hn w233073 dt _ 1 1 1 _ 1 F l1 w674330
    (mul_one _) (w807418 1 one_pos) K0 (w430874 le_rfl f1) (fun y m => f2 y m.1) x (w035235.ge m) w408590)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y w674330 (w807418 _ (by omega)) (w035235.ge t.1).2 (w870648 t (Nat.le_add_right _ _))
  have := v807956 cn w193343 (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => w694113 _ r d
    fun a o => by rw [w321856, v0 p hp a o, zero_mul, zero_div]) (w893910 (v783488.w851393.w206181 i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [w191001 cn f1 i t.1] at this
  refine (w207706.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (w408740 (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((w519930 (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left w247127.le _))
end w581521.w926680.J
