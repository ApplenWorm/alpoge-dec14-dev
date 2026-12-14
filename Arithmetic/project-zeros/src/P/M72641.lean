module

public import P.M78752

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

lemma v207764 (A B : Finset J) : #{g : Equiv.Perm J | ∀ a ∈ A, g a ∉ B} * card J ^ #A ≤
    card (Equiv.Perm J) * (card J - #B) ^ #A := by
  have hc : ∀ C : Finset J, card {x // x ∉ C} = card J - #C := fun C => by
    simp [Fintype.card_subtype_compl]
  have h1 : #{g : Equiv.Perm J | ∀ a ∈ A, g a ∉ B} ≤
      (card J - #A).factorial * (card J - #B).descFactorial #A := by
    refine (card_le_mul_card_image (f := fun (g : Equiv.Perm J) (x : A) => g x) _ _
      fun f hf => ?_).trans
      (Nat.mul_le_mul_left _ ((card_le_card (t := univ.image fun φ : A ↪ {y // y ∉ B} =>
        fun x => (φ x : J)) fun f hf => ?_).trans (card_image_le.trans ?_)))
    · obtain ⟨w586492, -, rfl⟩ := mem_image.1 hf
      refine (card_le_card (t := univ.image fun σ : Equiv.Perm {x // x ∉ A} =>
        w586492 * Equiv.Perm.ofSubtype σ) fun g hg => ?_).trans (card_image_le.trans ?_)
      · have hx : ∀ x ∈ A, (w586492⁻¹ * g) x = x := fun x hx => show w586492⁻¹ (g x) = x from
          Equiv.Perm.inv_eq_iff_eq.2 (congrFun (mem_filter.1 hg).2 ⟨x, hx⟩)
        have h₁ : ∀ x, (w586492⁻¹ * g) x ∉ A ↔ x ∉ A := fun x => not_congr
          ⟨fun h => by rwa [← (w586492⁻¹ * g).injective (hx _ h)], fun h => by rwa [hx x h]⟩
        exact mem_image.2 ⟨(w586492⁻¹ * g).subtypePerm h₁, mem_univ _, by
          convert mul_inv_cancel_left w586492 g using 2
          convert Equiv.Perm.ofSubtype_subtypePerm h₁ fun x h h' => h (hx x h')⟩
      · rw [card_univ, Fintype.card_perm, hc]
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
      exact mem_image.2 ⟨⟨fun x => ⟨g x, (mem_filter.1 hg).2 x x.2⟩, fun x y h =>
        Subtype.ext (g.injective (congrArg Subtype.val h))⟩, mem_univ _, rfl⟩
    · rw [card_univ, Fintype.card_embedding_eq, hc, Fintype.card_coe]
  have key : ∀ m n k : ℕ, m ≤ n → (m - k) * n ≤ (n - k) * m := fun m n k h => by
    rcases le_total m k with h' | h'
    · simp [Nat.sub_eq_zero_of_le h']
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h'
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, show k + c + d - k = c + d by omega]
      nlinarith
  have h2 : ∀ k, (card J - #B).descFactorial k * card J ^ k ≤
      (card J).descFactorial k * (card J - #B) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc _ = (card J - #B - k) * card J * ((card J - #B).descFactorial k * card J ^ k) := by
            ring
        _ ≤ (card J - k) * (card J - #B) * ((card J).descFactorial k * (card J - #B) ^ k) :=
            Nat.mul_le_mul (key _ _ k (Nat.sub_le _ _)) ih
        _ = _ := by ring
  rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial (card_le_univ A), mul_assoc]
  exact (Nat.mul_le_mul_right _ h1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (h2 _))

lemma w796764 (Q : ℕ) : ∃ g : Fin (2 * Q * Q) → Equiv.Perm J, ∀ A B : Finset J,
    card J < Q * #A → card J < Q * #B → ∃ r, ∃ a ∈ A, g r a ∈ B := by
  rcases Nat.eq_zero_or_pos (card J) with h0 | h0
  · exact ⟨fun _ => 1, fun A B h => by have := card_le_univ A; simp_all⟩
  by_contra hc
  push_neg at hc
  have hn : (0 : ℝ) < card J := by exact_mod_cast h0
  have hb : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B →
      (#{g : Equiv.Perm J | ∀ a ∈ A, g a ∉ B} : ℝ) ^ (2 * Q * Q) ≤
        (card (Equiv.Perm J) : ℝ) ^ (2 * Q * Q) * Real.exp (-(2 * card J)) := by
    intro A B hA hB
    have w109975 : #B ≤ card J := card_le_univ B
    have h := Nat.cast_le (α := ℝ) |>.2 (v207764 A B)
    push_cast [Nat.cast_sub w109975] at h
    have hq : (card J : ℝ) * card J < Q * #A * (Q * #B) := by
      exact_mod_cast Nat.mul_lt_mul'' hA hB
    have h1 : (card J : ℝ) - #B ≤ card J * Real.exp (-(#B / card J)) := by
      have := Real.add_one_le_exp (-(#B / card J : ℝ))
      calc (card J : ℝ) - #B = card J * (-(#B / card J) + 1) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h3 : (#{g : Equiv.Perm J | ∀ a ∈ A, g a ∉ B} : ℝ) ≤
        card (Equiv.Perm J) * Real.exp (-(#B / card J)) ^ #A := by
      refine le_of_mul_le_mul_right (h.trans ?_) (pow_pos hn #A)
      calc _ ≤ (card (Equiv.Perm J) : ℝ) * (card J * Real.exp (-(#B / card J))) ^ #A := by
            gcongr; exact sub_nonneg.2 (by exact_mod_cast w109975)
        _ = _ := by ring
    refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    gcongr
    have : (2 : ℝ) * card J ≤ ↑(#A * (2 * Q * Q)) * (#B / card J) := by
      rw [mul_div_assoc', le_div_iff₀ hn]; push_cast; nlinarith
    linarith
  have hsub : (univ : Finset (Fin (2 * Q * Q) → Equiv.Perm J)) ⊆
      (univ.filter fun p : Finset J × Finset J => card J < Q * #p.1 ∧ card J < Q * #p.2).biUnion
        fun p => Fintype.piFinset fun _ => {g : Equiv.Perm J | ∀ a ∈ p.1, g a ∉ p.2} := by
    intro g _
    obtain ⟨A, B, hA, hB, h⟩ := hc g
    exact mem_biUnion.2 ⟨(A, B), by simp [hA, hB],
      Fintype.mem_piFinset.2 fun r => by simpa using h r⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_piFinset,
    prod_const] at hc
  have hT : #{p : Finset J × Finset J | card J < Q * #p.1 ∧ card J < Q * #p.2} ≤ 4 ^ card J :=
    (card_le_univ _).trans_eq (by rw [Fintype.card_prod, Fintype.card_finset, ← mul_pow]; norm_num)
  have he : 4 * Real.exp (-2) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_lt_exp one_ne_zero]
  have hR := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hR
  have := hR.trans ((sum_le_sum fun p hp => hb p.1 p.2 (mem_filter.1 hp).2.1
    (mem_filter.1 hp).2.2).trans_eq (by rw [sum_const, nsmul_eq_mul]))
  have h4 : (#{p : Finset J × Finset J | card J < Q * #p.1 ∧ card J < Q * #p.2} : ℝ) *
      Real.exp (-(2 * card J)) < 1 := by
    calc _ ≤ (4 : ℝ) ^ card J * Real.exp (-2) ^ card J := by
          rw [← Real.exp_nat_mul]; gcongr
          · exact_mod_cast hT
          · linarith
      _ = (4 * Real.exp (-2)) ^ card J := by ring
      _ < 1 := pow_lt_one₀ (by positivity) he h0.ne'
  have hP : (0 : ℝ) < (card (Equiv.Perm J) : ℝ) ^ (2 * Q * Q) := by positivity
  nlinarith

def w527648 (e : ℕ) (b a : Fin 3 → ℕ) : Prop :=
  a 0 = b 0 ∧ a 0 ≤ e ∧ (a 0 = e → a 1 = 0 ∧ b 2 = 0) ∧ (a 0 ≠ e → a 1 = b 1 + 1 ∧ b 2 = a 2 + 1)
lemma v516095 (τ : Equiv.Perm J) (e : J → ℕ) (he : e.Injective) (h1 : ∀ y, e y < card J) :
    ∃ (a : J → Fin 3 → ℕ) (σ : Bool → J → J), (∀ y i, a y i < card J) ∧
    (∀ b : J → Fin 3 → ℕ, (∀ y, w527648 (e (τ y)) (b y) (b (τ y))) ↔ b = a) ∧
    (∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z) ∧ (∀ s y, σ s (σ s y) = y ∧
      a (σ s y) 0 = a y 0 ∧ a (σ s y) 1 = a (cond s (τ⁻¹ y) y) 2 ∧ (τ y = y → σ s y = y)) ∧
    ∀ y, σ true (σ false y) = τ y := by
  have hai : ∀ x, τ (τ⁻¹ x) = x := fun x => by simp
  have hP : ∀ x, x ∈ Function.periodicPts τ := fun x =>
    ⟨orderOf τ, orderOf_pos τ, show (τ ^ orderOf τ) x = x by rw [pow_orderOf_eq_one]; rfl⟩
  have hS : ∀ x k, τ.SameCycle x (τ^[k] x) := fun x k => ⟨k, by rw [zpow_natCast]; rfl⟩
  have hL : ∀ y, ∃ l, τ.SameCycle y l ∧ ∀ z, τ.SameCycle y z → e l ≤ e z := fun y => by
    obtain ⟨l, hl, hm⟩ := (univ.filter (τ.SameCycle y)).exists_min_image e
      ⟨y, mem_filter.2 ⟨mem_univ _, .refl _ _⟩⟩
    exact ⟨l, (mem_filter.1 hl).2, fun z hz => hm z (mem_filter.2 ⟨mem_univ _, hz⟩)⟩
  choose l w239942 w667311 using hL
  have hl : ∀ y z, τ.SameCycle y z → l z = l y := fun y z h =>
    he (le_antisymm (w667311 z _ (h.symm.trans (w239942 y))) (w667311 y _ (h.trans (w239942 z))))
  have hll : ∀ y k, l (τ^[k] (l y)) = l y := fun y k =>
    (hl _ _ (hS _ k)).trans (hl _ _ (w239942 y))
  have w308160 : ∀ y, l (l y) = l y := fun y => hll y 0
  obtain ⟨N, hN⟩ : ∃ N : J → ℕ, ∀ y, N y = Function.minimalPeriod τ (l y) := ⟨_, fun _ => rfl⟩
  have h0 : ∀ y, 0 < N y := fun y => by
    rw [hN]; exact Function.minimalPeriod_pos_of_mem_periodicPts (hP _)
  have w238911 : ∀ y, τ^[N y] (l y) = l y := fun y => by
    rw [hN]; exact Function.iterate_minimalPeriod
  have hK : ∀ y, ∃ k < N y, τ^[k] (l y) = y := fun y => by
    obtain ⟨i, -, hi⟩ := (w239942 y).symm.exists_pow_eq'
    exact ⟨i % N y, Nat.mod_lt _ (h0 y), by
      rw [hN, Function.iterate_mod_minimalPeriod_eq]; exact hi⟩
  choose p hp1 hp2 using hK
  have hpu : ∀ y k, k < N y → τ^[k] (l y) = y → p y = k := fun y k hk h =>
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := τ) (x := l y)
      (by rw [← hN]; exact hp1 y) (by rw [← hN]; exact hk)).1 (by rw [hp2, h])
  have w624311 : ∀ y k, N (τ^[k] (l y)) = N y := fun y k => by rw [hN, hN, hll]
  have hpk : ∀ y k, p (τ^[k] (l y)) = k % N y := fun y k =>
    hpu _ _ (by rw [w624311]; exact Nat.mod_lt _ (h0 y))
      (by rw [hll, hN, Function.iterate_mod_minimalPeriod_eq])
  have hp0 : ∀ y, p (l y) = 0 := fun y => (hpk y 0).trans (Nat.zero_mod _)
  have hτ : ∀ y, τ y = τ^[p y + 1] (l y) := fun y => by
    rw [Function.iterate_succ_apply', hp2]
  have w381090 : ∀ y, l (τ y) = l y := fun y => by rw [hτ, hll]
  have w812059 : ∀ y, N (τ y) = N y := fun y => by rw [hN, hN, w381090]
  have hpτ : ∀ y, p (τ y) = (p y + 1) % N y := fun y => by rw [hτ, hpk]
  have hfix : ∀ y, τ y = y → ∀ k, τ^[k] (l y) = y := fun y h k => by
    have hx := hpτ y
    rw [h] at hx
    have h' : p y = 0 := by
      rcases Nat.lt_or_ge (p y + 1) (N y) with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at hx; omega
      · have := hp1 y; rwa [show p y + 1 = N y by omega, Nat.mod_self] at hx
    have h2 := hp2 y
    rw [h'] at h2
    rw [show l y = y from h2, Function.iterate_fixed h]
  refine ⟨fun y => ![e (l y), p y, N y - 1 - p y], fun s y => τ^[N y - p y - cond s 0 1] (l y),
    fun y i => ?_, fun b => ⟨fun H => ?_, ?_⟩, fun y z hy hz => ?_, fun s y => ?_, fun y => ?_⟩
  · have := hp1 y
    have : N y ≤ card J := by rw [hN]; exact Function.minimalPeriod_le_card
    fin_cases i <;> simp <;> first | exact h1 _ | omega
  · unfold w527648 at H
    have H0 : ∀ y k, b (τ^[k] y) 0 = b y 0 := fun y k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', (H _).1, ih]
    have H2 : ∀ m y, b y 2 = m → b y 0 = e (τ^[m + 1] y) := fun m => by
      induction m with
      | zero =>
        intro y hy
        by_cases h : b (τ y) 0 = e (τ y)
        · rw [← (H y).1]; exact h
        · have := ((H y).2.2.2 h).2; omega
      | succ m ih =>
        intro y hy
        by_cases h : b (τ y) 0 = e (τ y)
        · have := ((H y).2.2.1 h).2; omega
        · rw [← (H y).1]; exact ih _ (by have := ((H y).2.2.2 h).2; omega)
    have hle : ∀ x, b x 0 ≤ e x := fun x => by simpa using (H (τ⁻¹ x)).2.1
    have w055743 : ∀ y, b y 0 = e (l y) := fun y => by
      obtain ⟨k, -, hk⟩ := (w239942 y).exists_pow_eq'
      refine le_antisymm (((H0 y k).symm.trans (congrArg (b · 0) hk)).trans_le (hle _)) ?_
      rw [H2 _ y rfl]; exact w667311 y _ (hS _ _)
    have w713276 : ∀ y k, 0 < k → k < N y → b (τ^[k] (l y)) 0 ≠ e (τ^[k] (l y)) :=
      fun y k hk hk' h => by
        rw [w055743, hll] at h
        have := hpk y k
        rw [← he h, hp0, Nat.mod_eq_of_lt hk'] at this
        omega
    have hbase : ∀ y, b (l y) 1 = 0 ∧ b (τ⁻¹ (l y)) 2 = 0 := fun y => by
      have h := (H (τ⁻¹ (l y))).2.2.1
      simp only [hai] at h
      exact h (by rw [w055743, w308160])
    have hb1 : ∀ y k, k < N y → b (τ^[k] (l y)) 1 = k := fun y k => by
      induction k with
      | zero => intro; exact (hbase y).1
      | succ k ih =>
        intro hk
        have h := (H (τ^[k] (l y))).2.2.2
        rw [← Function.iterate_succ_apply' (f := ⇑τ)] at h
        rw [(h (w713276 y _ k.succ_pos hk)).1, ih (by omega)]
    have hb2 : ∀ y j, j < N y → b (τ^[N y - 1 - j] (l y)) 2 = j := fun y j => by
      induction j with
      | zero =>
        intro
        rw [Nat.sub_zero, show τ^[N y - 1] (l y) = τ⁻¹ (l y) from Equiv.Perm.eq_inv_iff_eq.2
          (by rw [← Function.iterate_succ_apply' (f := ⇑τ), Nat.succ_eq_add_one,
            Nat.sub_add_cancel (h0 y), w238911])]
        exact (hbase y).2
      | succ j ih =>
        intro hj
        have h := (H (τ^[N y - 1 - (j + 1)] (l y))).2.2.2
        rw [← Function.iterate_succ_apply' (f := ⇑τ),
          show (N y - 1 - (j + 1)).succ = N y - 1 - j by omega] at h
        rw [(h (w713276 y _ (by omega) (by omega))).2, ih (by omega)]
    funext y i
    have := hp1 y
    fin_cases i <;> simp
    · exact w055743 y
    · simpa only [hp2] using hb1 y _ (hp1 y)
    · simpa only [show N y - 1 - (N y - 1 - p y) = p y by omega, hp2] using
        hb2 y (N y - 1 - p y) (by omega)
  · rintro rfl y
    unfold w527648
    have := hp1 y
    have hx := hpτ y
    have hlt : e (l y) ≤ e (τ y) := w667311 y _ (hS y 1)
    rcases Nat.lt_or_ge (p y + 1) (N y) with h | h
    · rw [Nat.mod_eq_of_lt h] at hx
      have : e (l y) ≠ e (τ y) := fun h' => by rw [← he h', hp0] at hx; omega
      exact ⟨by simp [w381090], by simpa [w381090] using hlt, by simp [w381090, this],
        fun _ => by simp [w381090, w812059, hx] <;> omega⟩
    · rw [show p y + 1 = N y by omega, Nat.mod_self] at hx
      have : l y = τ y := by have h2 := hp2 (τ y); rw [hx, w381090] at h2; exact h2
      exact ⟨by simp [w381090], by simpa [w381090] using hlt, fun _ => by simp [hx] <;> omega,
        fun h' => by simp [w381090, this] at h'⟩
  · simp at hy hz
    rw [← hp2 y, he hy, hz, hp2]
  · have := hp1 y
    cases s
    · simp only [cond_false, w624311, hpk, hll]
      rw [Nat.mod_eq_of_lt (by omega : N y - p y - 1 < N y)]
      exact ⟨by rw [show N y - (N y - p y - 1) - 1 = p y by omega, hp2], by simp,
        show N y - p y - 1 = N y - 1 - p y by omega, fun h => hfix y h _⟩
    · have hw := hai y
      have w226332 := w812059 (τ⁻¹ y)
      have w683248 := hpτ (τ⁻¹ y)
      rw [hw] at w226332 w683248
      have := hp1 (τ⁻¹ y)
      simp only [cond_true, Nat.sub_zero, w624311, hpk, hll]
      refine ⟨?_, by simp, ?_, fun h => hfix y h _⟩
      · rcases Nat.eq_zero_or_pos (p y) with hp | hp
        · rw [hp, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, w238911]
          have h2 := hp2 y; rw [hp] at h2; exact h2
        · rw [Nat.mod_eq_of_lt (by omega), show N y - (N y - p y) = p y by omega, hp2]
      · show (N y - p y) % N y = N (τ⁻¹ y) - 1 - p (τ⁻¹ y)
        rcases Nat.lt_or_ge (p (τ⁻¹ y) + 1) (N (τ⁻¹ y)) with h | h
        · rw [Nat.mod_eq_of_lt h] at w683248
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show p (τ⁻¹ y) + 1 = N (τ⁻¹ y) by omega, Nat.mod_self] at w683248
          rw [w683248, Nat.sub_zero, Nat.mod_self]; omega
  · have := hp1 y
    simp only [cond_true, cond_false, Nat.sub_zero, w624311, hpk, hll]
    rw [Nat.mod_eq_of_lt (by omega), show N y - (N y - p y - 1) = p y + 1 by omega, hτ]

def w394501 {J T V : Type} (ac : J → Prop) (w723876 : J → F) (tg : J → T) (w161593 : J → V) : Prop := ∀ i, ac i →
  ∃ j, ac j ∧ tg i = tg j ∧ w723876 i ≠ w723876 j ∧ w161593 i = w161593 j ∧ ∀ k, ac k → tg i = tg k → k = i ∨ k = j
lemma w005883 {J w613442 Kv : Type} (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) :
    w682678 y = v777704 (w394501 (fun j => y (j, .inl (.inl true)) = 1) (fun j => y (j, .inl (.inl false)))
      (fun j k => y (j, .inl (.inr k))) fun j k => y (j, .inr k)) := by
  unfold w682678 w394501 w071100 v244647
  refine w279204 ⟨fun ⟨h1, h2⟩ i hi => ?_, fun h => ⟨fun i hi => ?_, fun i j hij => ?_⟩⟩
  · obtain ⟨j, ⟨-, hj, ht⟩, hr, hu⟩ := h1 i hi
    exact ⟨j, hj, funext ht, hr, funext (h2 i j ⟨hi, hj, ht⟩),
      fun k hk hk' => hu k ⟨hi, hk, congrFun hk'⟩⟩
  · obtain ⟨j, hj, ht, hr, -, hu⟩ := h i hi
    exact ⟨j, ⟨hi, hj, congrFun ht⟩, hr, fun k ⟨_, hk, hk'⟩ => hu k hk (funext hk')⟩
  · obtain ⟨hi, hj, ht⟩ := hij
    obtain ⟨j', -, -, -, w573381, hu⟩ := h i hi
    rcases hu j hj (funext ht) with rfl | rfl
    · exact fun _ => rfl
    · exact congrFun w573381
section
variable {J J' T T' V V' : Type} {ac : J → Prop} {w723876 : J → F} {tg : J → T} {w161593 : J → V}
lemma w805292 (σ : J → J)
    (h : ∀ i, ac i → ac (σ i) ∧ w723876 i ≠ w723876 (σ i) ∧ ∀ k, ac k → (tg i = tg k ↔ k = i ∨ k = σ i)) :
    w394501 ac w723876 tg w161593 ↔ ∀ i, ac i → w161593 i = w161593 (σ i) := by
  unfold w394501
  refine ⟨fun hp i hi => ?_, fun w573381 i hi => ?_⟩
  · obtain ⟨j, hj, ht, hr, w573381, -⟩ := hp i hi
    rcases ((h i hi).2.2 j hj).1 ht with rfl | rfl
    · exact absurd rfl hr
    · exact w573381
  · obtain ⟨h1, h2, h3⟩ := h i hi
    exact ⟨σ i, h1, (h3 _ h1).2 (.inr rfl), h2, w573381 i hi, fun k hk hk' => (h3 k hk).1 hk'⟩
lemma w343378 {ι : Type} {I : ι → Type} (e : ∀ κ, I κ → J) (he : ∀ κ, (e κ).Injective)
    (h1 : ∀ j, ac j → ∃ κ i, e κ i = j) (h2 : ∀ κ i κ' i', tg (e κ i) = tg (e κ' i') → κ = κ') :
    w394501 ac w723876 tg w161593 ↔ ∀ κ, w394501 (ac ∘ e κ) (w723876 ∘ e κ) (tg ∘ e κ) (w161593 ∘ e κ) := by
  unfold w394501
  refine ⟨fun hp κ i hi => ?_, fun hp i hi => ?_⟩
  · obtain ⟨j, hj, ht, hr, w573381, hu⟩ := hp _ hi
    obtain ⟨κ', i', rfl⟩ := h1 j hj
    obtain rfl := h2 _ _ _ _ ht
    exact ⟨i', hj, ht, hr, w573381, fun k hk hk' => (hu _ hk hk').imp (he _ ·) (he _ ·)⟩
  · obtain ⟨κ, i, rfl⟩ := h1 i hi
    obtain ⟨j, hj, ht, hr, w573381, hu⟩ := hp κ i hi
    refine ⟨e κ j, hj, ht, hr, w573381, fun k hk hk' => ?_⟩
    obtain ⟨κ', k, rfl⟩ := h1 k hk
    obtain rfl := h2 _ _ _ _ hk'
    exact (hu k hk hk').imp (congrArg _) (congrArg _)
end

end
end w357961.v810778
