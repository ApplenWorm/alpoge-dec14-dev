import P.M83655
import P.M58209

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.w906888 w439130.v274497
open w439130.v274497.w434779 w735159
open w351061 (ht)
open Fintype (card)

namespace w595611
variable {F : Type} [Field F] [NumberField F]

theorem w552000 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w158926 : ht (0 : F) = 0 := by simp [ht]

theorem w658758 : ht (1 : F) = 0 := by simp [ht]

theorem w212495 (x : F) : ht x⁻¹ = ht x := by rw [ht, ht, Height.logHeight₁_inv]

theorem w120988 (x : F) : ht (-x) = ht x := by rw [ht, ht, Height.logHeight₁_neg]

theorem w773028 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem w879351 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← w212495 y]
  exact w748277 x y⁻¹

theorem w080101 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem w718574 {ι : Type} (t : Finset ι) (f : ι → F) :
    ht (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ht (f i) + t.card * Real.log 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w158926]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := w080101 (f a) (∑ i ∈ t, f i)
    push_cast
    linarith

theorem w139452 (x : F) (m : ℤ) : ht (x ^ m) ≤ m.natAbs * ht x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [w773028]
  · simp [w212495, w773028]

theorem w229109 (n : ℕ) : ht (n : F) ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  induction n with
  | zero => simp [w158926]
  | succ n ih =>
    push_cast
    have := w080101 (n : F) 1
    rw [w658758] at this
    linarith

theorem w385536 (n : ℤ) : ht (n : F) ≤ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using w229109 (F := F) m
  · simpa [w120988] using w229109 (F := F) m

theorem w365115 (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    simpa using w562421 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  have w573381 (v : InfinitePlace F) : v (n : F) = n := by simp
  simp only [hfin, finsum_zero, add_zero, w573381, Real.log_of_nat_eq_posLog]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ hd.ne']

theorem w231536 {a : ℝ} (ha : 0 ≤ a) : Real.posLog (max 1 a) = Real.posLog a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff, abs_of_nonneg ha]
    exact h
  · rw [max_eq_right h]

theorem w270134 {x u : F} {B : ℝ} (hu : u ≠ 0) (hB : 0 ≤ B)
    (hinf : ∀ w : InfinitePlace F, w x ≤ Real.exp B)
    (hfin : ∀ w : FinitePlace F, w x ≤ max 1 (w u⁻¹)) : ht x ≤ B + ht u := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) ≤ finrank ℚ F * B := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * B :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            ((Real.posLog_le_posLog (by linarith [apply_nonneg v x]) (hinf v)).trans
              (by rw [Real.posLog_eq_log
                    (by rw [abs_of_pos (Real.exp_pos B)]; exact Real.one_le_exp hB),
                Real.log_exp])) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hsum]
  have hle : ∀ w : FinitePlace F, Real.posLog (w x) ≤ Real.posLog (w u⁻¹) := fun w =>
    (Real.posLog_le_posLog (by linarith [apply_nonneg w x]) (hfin w)).trans
      (le_of_eq (w231536 (apply_nonneg w _)))
  have hg : (fun w : FinitePlace F => Real.posLog (w u⁻¹)).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hu)).subset fun w hw => ?_
    intro h1
    apply hw
    simp only [h1, Real.posLog_one]
  have hf : (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
    refine hg.subset fun w hw => ?_
    intro h0
    apply hw
    exact le_antisymm (h0 ▸ hle w) Real.posLog_nonneg
  have hF := finsum_le_finsum hf hg hle
  have hU : ∑ᶠ w : FinitePlace F, Real.posLog (w u⁻¹) ≤ Height.logHeight₁ u⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v u⁻¹) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    linarith
  rw [← w212495 u, ht, ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne',
    NumberField.logHeight₁_eq]
  linarith

theorem w508577 (hF : w575420) (g : ℕ) :
    1000 ≤ (w522146 0)^[10] g ∧ g ≤ (w522146 0)^[10] g ∧ v538031 0 1 ((g + 1) ^ 3) ≤ (w522146 0)^[10] g ∧
      ((w522146 0)^[10] g) ^ 16 ≤ v538031 0 2 g := by
  obtain ⟨w350180, -, w451795⟩ := hF 0
  obtain ⟨hmono, w462571, hmul, -⟩ := w451795 (w522146 0) w350180
  have hQ : ∀ i j, i ≤ j → (w522146 0)^[i] g ≤ (w522146 0)^[j] g := fun i j h =>
    hmono i j g g h le_rfl
  have hsq : ∀ i x, x ≤ (w522146 0)^[i] g → x ^ 2 ≤ (w522146 0)^[i + 1] g := fun i x hx => by
    have h := (hmul i g x x hx hx).1
    have : x ^ 2 ≤ 1000 * (x + x + x * x + 1) := by nlinarith
    exact this.trans h
  have w850987 : 1000 ≤ (w522146 0)^[1] g := by
    have h := (hmul 0 g 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
    have e : 1000 * (0 + 0 + 0 * 0 + 1) = 1000 := by norm_num
    rw [e] at h
    exact h
  have w570746 : (g + 1) ^ 3 ≤ (w522146 0)^[1] g := by
    refine w462571 0 g (g + 1) 3 ?_ (by norm_num)
    rw [Function.iterate_zero, id]
    omega
  have hH : v538031 0 1 ((g + 1) ^ 3) ≤ (w522146 0)^[10] g := by
    calc v538031 0 1 ((g + 1) ^ 3) = (w522146 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (w522146 0)^[9] ((w522146 0)^[1] g) := hmono _ _ _ _ le_rfl w570746
      _ = (w522146 0)^[9 + 1] g := (Function.iterate_add_apply _ 9 1 g).symm
  refine ⟨w850987.trans (hQ 1 10 (by norm_num)), hQ 0 10 (by norm_num), hH, ?_⟩
  have w306891 := hsq 13 _ (hsq 12 _ (hsq 11 _ (hsq 10 _ le_rfl)))
  have e : ((w522146 0)^[10] g) ^ 16 = (((((w522146 0)^[10] g) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  exact w306891.trans (hQ 14 81 (by norm_num))

omit [NumberField F] in
theorem w988162 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (⌈a / b⌉₊ : ℝ) * b ≤ a + b := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp [ha]
  · have := Nat.ceil_lt_add_one (div_nonneg ha hb)
    calc (⌈a / b⌉₊ : ℝ) * b ≤ (a / b + 1) * b := mul_le_mul_of_nonneg_right this.le hb
      _ = a + b := by field_simp

theorem w412796 (hQ : w332159 (v538031 0 1)) (w635243 : v628191) {n : ℕ} {ι : Type}
    [Fintype ι] (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ l k, ht (M l k) ≤ B) :
    (∀ l i, ht ((v259879 M τ).1 l i) ≤ v538031 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B) ∧
      ∀ i k, ht ((v259879 M τ).2 i k) ≤ v538031 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := by
  have hG : (0 : ℝ) ≤ v538031 0 1 ((n + 1) ^ 2) := Nat.cast_nonneg _
  have hsum : ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ card ι * n * B := by
    calc ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ ∑ _q : ι × Fin n, B :=
          Finset.sum_le_sum fun q _ => hM q.1 q.2
      _ = card ι * n * B := by simp [Fintype.card_prod]
  have hquot : ∀ x : F, w913216 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) x →
      ht x ≤ v538031 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := fun x hx =>
    ((hQ _ F (ι × Fin n) _ x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hG)).trans
      (le_add_of_nonneg_right hB)
  have w536415 : (0 : ℝ) ≤ 1 + card ι * n * B := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card ι)) (Nat.cast_nonneg n)) hB
    linarith
  have w800715 : ∀ x : F, ht x ≤ B → ht x ≤ v538031 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B :=
    fun x hx => hx.trans (le_add_of_nonneg_left (mul_nonneg hG w536415))
  unfold v259879
  split_ifs with h
  · obtain ⟨Y, B', w881476⟩ := w635243 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
      v409455 M τ p.1 p.2) ⟨(Y, B'), w881476⟩
    exact ⟨fun l i => hquot _ (hF.2.2.2.1 l i), fun i k => hquot _ (hF.2.2.2.2.1 i k)⟩
  · refine ⟨fun l i => w800715 _ (hM l i), fun i k => w800715 _ ?_⟩
    change ht ((1 : Matrix (Fin n) (Fin n) F) i k) ≤ B
    rw [Matrix.one_apply]
    split_ifs <;> simp [w658758, w158926, hB]

theorem w997240 {ι : Type} [Fintype ι] [DecidableEq ι] {κ : v088177 ι} {u : F} {W : ℕ}
    (hu : u ≠ 0) (w068746 : κ.w225876 W) (a b : ι) : ht (w633279 κ u a b) ≤ ht u + 2 * W := by
  have hu0 := w552000 u
  have he : ∀ l, ht (κ.e l : F) ≤ W := fun l =>
    (w385536 _).trans (by exact_mod_cast w068746.1 l)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have w313712 : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ ht u + 2 * W := by
    rintro x (rfl | rfl) <;> simp [w158926, w658758] <;> positivity
  by_cases hk : κ.kind = 1
  · have hM := w042962 (Int.cast_ne_zero.2 (w068746.2.2 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [w633279, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, w211331,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · linarith [w879351 u (κ.e κ.i₀ : F), he κ.i₀]
    · linarith [w879351 (-(κ.e a : F)) (κ.e κ.i₀ : F), w120988 (κ.e a : F), he a, he κ.i₀]
    · rw [Matrix.one_apply]
      exact w313712 _ (by split_ifs <;> simp)
  · simp only [w633279, hk, ↓reduceIte, Matrix.one_apply]
    exact w313712 _ (by split_ifs <;> simp)

variable {s r : ℕ} {φ : Type}

theorem w938747 (d : w329416 F s r) (w513829 : 0 ≤ d.J) (w040200 : 1 ≤ 10 * (d.K : ℝ) * d.T) :
    0 ≤ d.w220600 ∧ d.w220600 ≤ d.J + Real.log 2 := by
  have hy0 : 0 ≤ d.J / (10 * d.K * d.T) := div_nonneg w513829 (by linarith)
  have w100784 : d.J / (10 * d.K * d.T) ≤ d.J := div_le_self w513829 w040200
  have hpos : 0 < d.v563462 := Nat.ceil_pos.2 (Real.exp_pos _)
  have hle : (d.v563462 : ℝ) ≤ 2 * Real.exp (d.J / (10 * d.K * d.T)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (d.J / (10 * d.K * d.T))).le
    have h2 := Real.one_le_exp hy0
    unfold w329416.v563462
    linarith
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  unfold w329416.w220600
  calc Real.log d.v563462 ≤ Real.log (2 * Real.exp (d.J / (10 * d.K * d.T))) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = Real.log 2 + d.J / (10 * d.K * d.T) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ d.J + Real.log 2 := by linarith

theorem w345700 (d : w329416 F s r) (b : Bool) (j : ℕ) (k : Fin (s + r)) {Λ : ℝ}
    (hΛ : ∀ a, d.L a ≤ Λ) (w437587 : 0 ≤ Λ) (hS : 0 ≤ d.w220600) :
    ht (d.w885375 b ^ d.size j k) ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.w220600 := by
  have w667311 : 0 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  cases b
  · simp only [w329416.w885375, Bool.false_eq_true, ↓reduceIte, one_pow, w658758]
    linarith
  · simp only [w329416.w885375, ↓reduceIte]
    rw [w773028, w212495]
    have w890153 : ht (d.v563462 : F) ≤ d.w220600 := w365115 (F := F) d.v563462
    have w240261 : (d.size j k : ℝ) * d.w220600 ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.w220600 := by
      unfold w329416.size
      split_ifs with h
      · refine (w988162 (add_nonneg (le_max_right _ _) w667311) hS).trans ?_
        have := max_le (hΛ ⟨k, h.2⟩) w437587
        linarith
      · exact (w988162 w667311 hS).trans (by linarith)
    calc (d.size j k : ℝ) * ht (d.v563462 : F) ≤ d.size j k * d.w220600 :=
          mul_le_mul_of_nonneg_left w890153 (Nat.cast_nonneg _)
      _ ≤ _ := w240261

theorem w394122 (d : w329416 F s r) (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hν : ∀ l a, ht (d.ν l a) ≤ B) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.v761929 π j l k) ≤ B := by
  unfold w329416.v761929
  split_ifs
  · exact hν _ _
  · rwa [w658758]
  · rwa [w158926]

theorem w959977 (d : w329416 F s r) (ch : w486665 s r φ)
    (κ : v088177 (Fin s ⊕ Fin r)) (j : ℕ) {w053045 w830926 w144611 : ℝ} (w558741 : 0 ≤ w830926)
    (hs : ∀ a b, ht (w633279 κ (d.u κ.real) a b) ≤ w053045) (hν : ∀ l a, ht (d.ν l a) ≤ w830926)
    (w573381 : ∀ k, ht (d.w885375 κ.real ^ d.size j k) ≤ w144611) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.w326119 ch κ j l k) ≤ (s + r) * (w053045 + w830926 + Real.log 2) + w144611 := by
  unfold w329416.w326119
  rw [Matrix.mul_diagonal]
  refine (w748277 _ _).trans (add_le_add ?_ (w573381 k))
  rw [Matrix.mul_apply]
  refine (w718574 _ _).trans ?_
  have h : ∑ m, ht (w633279 κ (d.u κ.real) l m * d.v761929 (ch.π j) j m k) ≤
      ∑ _m : Fin s ⊕ Fin r, (w053045 + w830926) := Finset.sum_le_sum fun m _ =>
    (w748277 _ _).trans (add_le_add (hs l m) (w394122 d _ j w558741 hν m k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith

theorem w274518 {ι : Type} [Fintype ι] [DecidableEq ι] {m K D W : ℕ} {x : ι → F} {J : ℝ}
    {u : Bool → F} {w568087 : InfinitePlace F → v088177 ι} {κ₁ : FinitePlace F → v088177 ι}
    {S : Finset (FinitePlace F)} {V : Matrix (Fin m) ι F} {ν : Matrix ι (Fin m) F}
    {L : Fin m → ℝ} (hK : w620987 K D W x J u w568087 κ₁ S)
    (hMin : w846055 x V (fun w => w633279 (κ₁ w) (u false)) ν L) (hL : ∀ a, 0 ≤ L a)
    (l : ι) (a : Fin m) : ht (ν l a) ≤ L a + ht (u false) := by
  obtain ⟨hu, -, hfin, -⟩ := hK
  have hu0 := (hu false).1
  refine w270134 hu0 (hL a) (fun w => (hMin.2.2.1 l a).2 w) fun w => ?_
  obtain ⟨w068746, -, -, -, -, -⟩ := hfin w
  have hΦ : ∀ i, w ((w633279 (κ₁ w) (u false) * ν) i a) ≤ 1 := fun i => (hMin.2.2.1 i a).1 w
  by_cases hk : (κ₁ w).kind = 1
  · have hM := w042962
      (Int.cast_ne_zero.2 (w068746.2.2 hk) : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0) hu0
    have hs : w633279 (κ₁ w) (u false) = w211331 (κ₁ w).i₀ (κ₁ w).e (u false) := by
      simp only [w633279, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    rw [hs] at hΦ
    have hν : ν = Matrix.updateCol 1 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) *
        (w211331 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) := by
      rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
    have hl : ν l a = (if l = (κ₁ w).i₀ then 0 else
        (w211331 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) l a) +
        ((κ₁ w).e l : F) / u false * (w211331 (κ₁ w).i₀ (κ₁ w).e (u false) * ν)
            (κ₁ w).i₀ a := by
      conv_lhs => rw [hν]
      exact w765953 _ _ (fun i =>
          (w211331 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) i a) l
    rw [hl]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · split_ifs
      · simp
      · exact hΦ l
    · rw [map_mul, map_div₀, div_eq_mul_inv, ← map_inv₀]
      calc w ((κ₁ w).e l : F) * w (u false)⁻¹ *
            w ((w211331 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) (κ₁ w).i₀ a)
          ≤ 1 * w (u false)⁻¹ * 1 := by
            gcongr
            · exact w562421 w _
            · exact hΦ _
        _ = w (u false)⁻¹ := by ring
  · have hs : w633279 (κ₁ w) (u false) = 1 := by simp [w633279, hk]
    rw [hs] at hΦ
    simpa using (hΦ l).trans (le_max_left _ _)

omit [NumberField F] in
theorem w089017 {N J : ℝ} (hN : 1000 ≤ N) (w513829 : 0 ≤ J) (a : ℕ) :
    1000 * (N ^ a * J) ≤ N ^ (a + 1) * J := by
  have h0 : 0 ≤ N ^ a * J := mul_nonneg (pow_nonneg (by linarith) a) w513829
  rw [pow_succ, mul_comm (N ^ a) N, mul_assoc]
  exact mul_le_mul_of_nonneg_right hN h0

end w595611
open w595611

theorem w533987 : w595611 := by
  intro hF hQ w635243 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨hk, hs, -, hK, w432260, -, hKW, -, -, w948687, -, -, w513829, hsum, -, w070712, w058855, hMin, hL, -⟩ := hP
  obtain ⟨w850987, w469849, hHN, w729139⟩ := w508577 hF g
  generalize (w522146 0)^[10] g = w856897 at w850987 w469849 hHN w729139
  obtain ⟨N, w902749⟩ : ∃ N : ℝ, N = w856897 := ⟨_, rfl⟩
  have hN : (1000 : ℝ) ≤ N := by rw [w902749]; exact_mod_cast w850987
  have w595136 : (0 : ℝ) ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hG : N ^ 16 ≤ (v538031 0 2 g : ℝ) := by rw [w902749]; exact_mod_cast w729139
  have w287891 : d.K ≤ g := (Nat.lt_pow_self (by omega : 1 < d.K + 1)).le.trans (hKW.trans w948687)
  have hKN : (d.K : ℝ) ≤ N := by rw [w902749]; exact_mod_cast w287891.trans w469849
  have w556780 : (d.W : ℝ) ≤ N := by rw [w902749]; exact_mod_cast w948687.trans w469849
  have hnN : (s : ℝ) + r ≤ N := by rw [w902749]; exact_mod_cast (hK.trans w287891).trans w469849
  have w143865 : (0 : ℝ) ≤ s + r := add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg r)
  have hsN : (s : ℝ) ≤ N := by
    have : (s : ℝ) ≤ s + r := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have w082542 : (v538031 0 1 ((g + 1) ^ 3) : ℝ) ≤ N := by rw [w902749]; exact_mod_cast hHN
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfe : 0 ≤ w697787 F := by
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have h2 : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg hD') (Nat.cast_nonneg _)
    unfold w697787
    positivity
  have hc1 : 1 ≤ v319926 c := by
    have h : 0 ≤ ∑ i, ht (c i) := Finset.sum_nonneg fun i _ => w552000 (c i)
    unfold v319926
    linarith
  have w417284 : (1 : ℝ) ≤ v538031 0 2 g := le_trans (one_le_pow₀ hN1) hG
  have w277847 : v319926 c + w697787 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) w417284) w513829
  have hJ1 : 1 ≤ d.J := by linarith
  have w632629 : 0 ≤ d.J := by linarith
  have hst : ∀ a b : ℕ, a + 1 = b → 1000 * (N ^ a * d.J) ≤ N ^ b * d.J := fun a b h =>
    h ▸ w089017 hN w632629 a
  have hmo : ∀ {a b : ℕ}, a ≤ b → N ^ a * d.J ≤ N ^ b * d.J := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 h) w632629
  have hP0 : ∀ a : ℕ, 0 ≤ N ^ a * d.J := fun a => mul_nonneg (pow_nonneg w595136 a) w632629
  have w815212 : ∀ a : ℕ, d.J ≤ N ^ a * d.J := fun a => by simpa using hmo (Nat.zero_le a)
  have hxs : ∑ l, ht (d.x l) ≤ N ^ 1 * d.J :=
    hsum.trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKN w632629)
  have hx : ∀ l, ht (d.x l) ≤ N ^ 1 * d.J := fun l =>
    (Finset.single_le_sum (fun i _ => w552000 (d.x i)) (Finset.mem_univ l)).trans hxs
  have hu : ∀ a, ht (d.u a) ≤ N ^ 2 * d.J := by
    intro a
    have h := (w058855.1 a).2
    have w911673 := mul_le_mul_of_nonneg_right hKN w632629
    have e : (6 * (d.K : ℝ) + 1) * d.J = 6 * (d.K * d.J) + d.J := by ring
    linarith [hst 1 2 rfl, hP0 1, w815212 1]
  have w245832 : ∀ a l, ht (V a l) ≤ N ^ 3 * d.J := by
    intro a l
    have hq := hQ _ F _ _ _ (w070712 a l)
    rw [Fintype.sum_sum_type] at hq
    simp only [Sum.elim_inl, Sum.elim_inr] at hq
    have hc : 1 + ∑ i, ht (c i) ≤ d.J := by unfold v319926 at w277847; linarith
    have hB : 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) ≤ N ^ 1 * d.J + N ^ 1 * d.J := by
      linarith [w815212 1]
    have h0 : 0 ≤ 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => w552000 (c i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => w552000 (d.x i)]
    have h1 := mul_le_mul w082542 hB h0 w595136
    have h2 : N * (N ^ 1 * d.J + N ^ 1 * d.J) = 2 * (N ^ 2 * d.J) := by ring
    linarith [hst 2 3 rfl, hP0 2]
  have hlc : ∀ l b, ht (w587613 d.x V l b) ≤ N ^ 4 * d.J := fun l b => by
    have := w879351 (V b l) (d.x l)
    unfold w587613
    linarith [w245832 b l, hx l, hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hP0 3]
  have w262360 : ∀ a, 0 ≤ d.L a := fun a =>
    le_trans (div_nonneg w632629 (Nat.cast_nonneg k)) (hL a).le
  have w836084 : ∀ a, d.L a ≤ N ^ 7 * d.J := by
    intro a
    have h := hMin.2.2.2.1 a
    have hs1 : ∀ l, ∑ b, ht (w587613 d.x V l b) ≤ N * (N ^ 4 * d.J) := fun l =>
      (Finset.sum_le_sum fun b _ => hlc l b).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsN (hP0 4))
    have w344415 : ∑ l, ∑ b, ht (w587613 d.x V l b) ≤ N * (N * (N ^ 4 * d.J)) :=
      (Finset.sum_le_sum fun l _ => hs1 l).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right hnN (mul_nonneg w595136 (hP0 4)))
    have w727708 : N * (N * (N ^ 4 * d.J)) = N ^ 6 * d.J := by ring
    linarith [hst 6 7 rfl, w815212 6, hP0 6]
  have hν : ∀ l a, ht (d.ν l a) ≤ N ^ 8 * d.J := fun l a => by
    have := w274518 w058855 hMin w262360 l a
    linarith [w836084 a, hu false, hmo (show 2 ≤ 7 by norm_num), hst 7 8 rfl, hP0 7]
  have w040200 : 1 ≤ 10 * (d.K : ℝ) * d.T := by
    have h1 : (1 : ℝ) ≤ d.K := by exact_mod_cast (show 1 ≤ d.K by omega)
    have h2 : (1 : ℝ) ≤ d.T := by exact_mod_cast (show 1 ≤ d.T by omega)
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    linarith
  obtain ⟨hS0, hS1⟩ := w938747 d w632629 w040200
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have w573381 : ∀ b, ht (d.w885375 b) ≤ N ^ 1 * d.J := by
    intro b
    cases b
    · simp only [w329416.w885375, Bool.false_eq_true, ↓reduceIte, w658758]; exact hP0 1
    · simp only [w329416.w885375, ↓reduceIte, w212495]
      have := w365115 (F := F) d.v563462
      have : Real.log d.v563462 = d.w220600 := rfl
      linarith [w815212 0, hst 0 1 rfl, hP0 0]
  have hvp : ∀ b j w219224, ht (d.w885375 b ^ d.size j w219224) ≤ N ^ 8 * d.J := by
    intro b j w219224
    have h := w345700 d b j w219224 w836084 (hP0 7) hS0
    have hsq : (((s + r) ^ 2 : ℕ) : ℝ) ≤ N ^ 2 := by
      push_cast; exact pow_le_pow_left₀ w143865 hnN 2
    have h2 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ N ^ 2 * d.J :=
      mul_le_mul hsq (w667311.trans hJ1) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hmo (show 2 ≤ 7 by norm_num), w815212 7, hst 7 8 rfl, hP0 7]
  have hsF : ∀ f a b, ht (w633279 (ch.shape f) (d.u (ch.shape f).real) a b) ≤ N ^ 3 * d.J := by
    intro f a b
    have := w997240 (w058855.1 (ch.shape f).real).1 (hC.1 f) a b
    have w390048 : 2 * (d.W : ℝ) ≤ 2 * (N ^ 1 * d.J) := by
      have h := mul_le_mul_of_nonneg_right w556780 w632629
      have h' : (d.W : ℝ) ≤ d.W * d.J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
      linarith
    linarith [hu (ch.shape f).real, hmo (show 1 ≤ 2 by norm_num), hst 2 3 rfl, hP0 2]
  have hM : ∀ f j l w219224, ht (d.w326119 ch (ch.shape f) j l w219224) ≤ N ^ 10 * d.J := by
    intro f j l w219224
    have h := w959977 d ch (ch.shape f) j (hP0 8) (hsF f) hν (hvp _ j) l w219224
    have hB : N ^ 3 * d.J + N ^ 8 * d.J + Real.log 2 ≤ 3 * (N ^ 8 * d.J) := by
      linarith [hmo (show 3 ≤ 8 by norm_num), w815212 8]
    have h1 := mul_le_mul hnN hB (by linarith [hP0 3, hP0 8, w203211]) w595136
    have w089285 : N * (3 * (N ^ 8 * d.J)) = 3 * (N ^ 9 * d.J) := by ring
    linarith [hmo (show 8 ≤ 9 by norm_num), hst 9 10 rfl, hP0 9]
  have hfac : ∀ f (j : ℕ), (∀ l i, ht ((d.w748518 ch f j).1 l i) ≤ N ^ 14 * d.J) ∧
      ∀ i w219224, ht ((d.w748518 ch f j).2 i w219224) ≤ N ^ 14 * d.J := by
    intro f j
    have h := w412796 hQ w635243 (d.w326119 ch (ch.shape f) j)
      (ch.order f (Fin.ofNat _ j)) (hP0 10) (hM f j)
    have hlv : (v538031 0 1 ((s + r + 1) ^ 2) : ℝ) ≤ N := by
      refine le_trans ?_ w082542
      have : (s + r + 1) ^ 2 ≤ (g + 1) ^ 3 := by
        have h1 : s + r + 1 ≤ g + 1 := by omega
        calc (s + r + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast ((hF 0).2.2 (w522146 0) (hF 0).1).1 (9 ^ 1) (9 ^ 1) _ _ le_rfl this
    have hcard : (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
        N ^ 12 * d.J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      have := mul_le_mul (mul_le_mul hnN hnN w143865 w595136) (le_refl (N ^ 10 * d.J))
        (hP0 10) (mul_nonneg w595136 w595136)
      have e : N * N * (N ^ 10 * d.J) = N ^ 12 * d.J := by ring
      linarith
    have hB : (v538031 0 1 ((s + r + 1) ^ 2) : ℝ) *
        (1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J)) + N ^ 10 * d.J ≤
        N ^ 14 * d.J := by
      have h1 : 1 + (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
          2 * (N ^ 12 * d.J) := by linarith [w815212 12, hP0 12]
      have hc0 : (0 : ℝ) ≤ 1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card (Fin s ⊕ Fin r)))
          (Nat.cast_nonneg (s + r))) (hP0 10)
        linarith
      have h2 := mul_le_mul hlv h1 hc0 w595136
      have e : N * (2 * (N ^ 12 * d.J)) = 2 * (N ^ 13 * d.J) := by ring
      linarith [hmo (show 10 ≤ 13 by norm_num), hst 13 14 rfl, hP0 13]
    unfold w329416.w748518
    exact ⟨fun l i => (h.1 l i).trans hB, fun i w219224 => (h.2 i w219224).trans hB⟩
  have key : ∀ a : ℕ, a ≤ 14 → ∀ y : F, ht y ≤ N ^ a * d.J → ht y ≤ v538031 0 2 g * d.J :=
    fun a ha y hy => hy.trans ((hmo (ha.trans (by norm_num : 14 ≤ 16))).trans
      (mul_le_mul_of_nonneg_right hG w632629))
  refine ⟨fun l => ⟨key 1 (by norm_num) _ (hx l), fun w219224 => key 8 (by norm_num) _ (hν l w219224)⟩,
    fun a => ⟨key 2 (by norm_num) _ (hu a), key 1 (by norm_num) _ (w573381 a)⟩, fun j f i => ?_⟩
  have w068746 := hC.1 f
  have hu' : ∀ l, ht (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)) ≤ N ^ 4 * d.J := by
    intro l
    have h1 := w748277 (d.x l) (d.u (ch.shape f).real ^ (-(ch.shape f).e l))
    have h2 := w139452 (d.u (ch.shape f).real) (-(ch.shape f).e l)
    have h3 : ((-(ch.shape f).e l).natAbs : ℝ) ≤ N := by
      rw [Int.natAbs_neg]; exact le_trans (by exact_mod_cast w068746.1 l) w556780
    have h4 := mul_le_mul h3 (hu (ch.shape f).real) (w552000 _) w595136
    have w694113 : N * (N ^ 2 * d.J) = N ^ 3 * d.J := by ring
    linarith [hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hx l, hP0 3]
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · refine key 2 (by norm_num) _ ?_
    simpa [w308973.v493246, w329416.w758493, w329416.v157218] using hu (ch.shape f).real
  · refine key 4 (by norm_num) _ ?_
    simpa [w308973.v493246, w329416.w758493, w329416.v157218] using hu' l
  · refine key 5 (by norm_num) _ ?_
    simp only [w308973.v493246, w329416.w758493, w329416.v157218, Sum.elim_inl, Sum.elim_inr]
    refine (w879351 _ _).trans ?_
    have h1 : ht (d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0)) ≤
        N ^ 2 * d.J := by
      split_ifs
      · rw [pow_one]; exact hu _
      · rw [pow_zero, w658758]; exact hP0 2
    linarith [hu' l, hmo (show 2 ≤ 4 by norm_num), hst 4 5 rfl, hP0 4]
  · refine key 14 le_rfl _ ?_
    simp only [w308973.v493246, w329416.w758493, w329416.v157218, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact (hfac f _).1 _ _
    · rw [w158926]; exact hP0 14
  · refine key 14 le_rfl _ ?_
    simp only [w308973.v493246, w329416.w758493, w329416.v157218, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [w158926]; exact hP0 14
    · exact (hfac f _).1 _ _
  · refine key 1 (by norm_num) _ ?_
    simpa [w308973.v493246, w329416.w758493, w329416.v157218] using w573381 (ch.shape f).real
  · refine key 14 le_rfl _ ?_
    simpa [w308973.v493246, w329416.w758493, w329416.v157218] using (hfac f _).2 q.1 q.2

end w439130.w078010
