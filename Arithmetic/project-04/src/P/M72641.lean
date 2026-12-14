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
  have k : ∀ n b a : ℕ, (n - b).descFactorial a * n ^ a ≤ n.descFactorial a * (n - b) ^ a := fun n b a => by
    induction a with
    | zero => simp
    | succ a i =>
      have : (n - b - a) * n ≤ (n - a) * (n - b) := by
        rw [Nat.sub_mul, Nat.sub_mul n a, mul_comm n]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by omega)) _
      simp only [Nat.descFactorial_succ, pow_succ]; linarith [Nat.mul_le_mul this i]
  have := Fintype.card_le_of_injective (β := Σ e : A ↪ ↥Bᶜ, ↥Aᶜ ↪ ↥(univ.map (e.trans (.subtype _)))ᶜ)
    (fun g : {g : Equiv.Perm J // ∀ a ∈ A, g a ∉ B} => ⟨⟨fun a => ⟨g.1 a, mem_compl.2 (g.2 _ a.2)⟩, fun a b h =>
      Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩, ⟨fun a => ⟨g.1 a, mem_compl.2 fun h => by
      obtain ⟨b, -, h⟩ := mem_map.1 h
      exact mem_compl.1 a.2 (g.1.injective h ▸ b.2)⟩,
      fun a b h => Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩⟩) fun g g' h => Subtype.ext (Equiv.ext fun x => by
      by_cases q : x ∈ A
      exacts [congrArg (fun s => (s.1 ⟨x, q⟩).1) h, congrArg (fun s => (s.2 ⟨x, mem_compl.2 q⟩).1) h])
  simp only [Fintype.card_subtype, Fintype.card_sigma, Fintype.card_embedding_eq, filter_univ_mem, card_compl, card_map,
    card_univ, sum_const, smul_eq_mul, Nat.descFactorial_self] at this
  rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial (card_le_univ A)]
  linarith [Nat.mul_le_mul_right (card J ^ #A) this, Nat.mul_le_mul_left (card J - #A).factorial (k (card J) #B #A)]
lemma w796764 (Q : ℕ) : ∃ g : Fin (2 * Q * Q) → Equiv.Perm J, ∀ A B : Finset J, card J < Q * #A → card J < Q * #B →
    ∃ r, ∃ a ∈ A, g r a ∈ B := by
  by_contra h
  push Not at h
  obtain ⟨-, B, -, n0, -⟩ := h 1
  have n0 : 0 < card J := (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt n0)).trans_le (card_le_univ B)
  have n1 : (0:ℝ) < card J := by exact_mod_cast n0
  have p0 : (0:ℝ) < card (Equiv.Perm J) := by exact_mod_cast Fintype.card_pos
  have := (Nat.cast_le (α := ℝ)).2 ((card_le_card (s := univ) (t := ({p : Finset J × Finset J | card J < Q * #p.1 ∧
    card J < Q * #p.2} : Finset _).biUnion fun p => Fintype.piFinset fun _ => {g : Equiv.Perm J | ∀ a ∈ p.1, g a ∉ p.2})
    fun g _ => by obtain ⟨A, B, h⟩ := h g; exact mem_biUnion.2 ⟨(A, B), by simp [h], by simpa using h.2.2⟩).trans
    card_biUnion_le)
  rw [Nat.cast_sum] at this
  have := this.trans ((sum_le_card_nsmul _ _ (card (Equiv.Perm J) ^ (2 * Q * Q) * Real.exp (-1) ^ (2 * card J))
    fun p q => by
      obtain ⟨-, a, b⟩ := mem_filter.1 q
      have u := (Nat.cast_le (α := ℝ)).2 (v207764 p.1 p.2)
      push_cast [Nat.cast_sub (card_le_univ p.2)] at u
      rw [← le_div_iff₀ (by positivity), mul_div_assoc, ← div_pow, sub_div, div_self n1.ne'] at u
      rw [Fintype.card_piFinset_const, Nat.cast_pow]
      refine (pow_le_pow_left₀ (by positivity) (u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        rw [sub_nonneg, div_le_one n1]; exact_mod_cast card_le_univ _) (Real.one_sub_le_exp_neg _) _) p0.le)) _).trans ?_
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; gcongr _ * Real.exp ?_
      have : (card J * card J : ℝ) ≤ Q * #p.1 * (Q * #p.2) := by exact_mod_cast Nat.mul_le_mul a.le b.le
      push_cast; rw [← neg_div, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ n1]; linarith).trans (nsmul_le_nsmul_left (by positivity) (card_le_univ _)))
  simp only [card_univ, Fintype.card_prod, Fintype.card_finset, nsmul_eq_mul, ← pow_add, ← two_mul] at this
  rw [show card (Fin (2 * Q * Q) → Equiv.Perm J) = card (Equiv.Perm J) ^ (2 * Q * Q) by simp, mul_left_comm] at this
  push_cast at this
  rw [← mul_pow, le_mul_iff_one_le_right (by positivity)] at this
  refine this.not_gt (pow_lt_one₀ (by positivity) ?_ (by omega))
  rw [Real.exp_neg, mul_inv_lt_iff₀ (by positivity)]; linarith [Real.add_one_lt_exp one_ne_zero]

def w527648 (e : ℕ) (b a : Fin 3 → ℕ) : Prop :=
  a 0 = b 0 ∧ a 0 ≤ e ∧ (a 0 = e → a 1 = 0 ∧ b 2 = 0) ∧ (a 0 ≠ e → a 1 = b 1 + 1 ∧ b 2 = a 2 + 1)
lemma v516095 (τ : Equiv.Perm J) (e : J → ℕ) (he : e.Injective) (h1 : ∀ y, e y < card J) :
    ∃ (a : J → Fin 3 → ℕ) (σ : Bool → J → J), (∀ y i, a y i < card J) ∧
    (∀ b : J → Fin 3 → ℕ, (∀ y, w527648 (e (τ y)) (b y) (b (τ y))) ↔ b = a) ∧
    (∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z) ∧ (∀ s y, σ s (σ s y) = y ∧ a (σ s y) 0 = a y 0 ∧
      a (σ s y) 1 = a (cond s (τ⁻¹ y) y) 2 ∧ (τ y = y → σ s y = y)) ∧ ∀ y, σ true (σ false y) = τ y := by
  have w145165 : ∀ a b : J → Fin 3 → ℕ, (∀ y, w527648 (e (τ y)) (a y) (a (τ y))) → (∀ y, w527648 (e (τ y)) (b y) (b (τ y))) →
      a = b := fun a b ha hb => by
    have k : ∀ a b : J → Fin 3 → ℕ, (∀ y, w527648 (e (τ y)) (a y) (a (τ y))) → (∀ y, w527648 (e (τ y)) (b y) (b (τ y))) →
        ∀ n y, a y 2 = n → b y 0 ≤ a y 0 := fun a b ha hb n => by
      induction n with
      | zero => intro y q; have := ha y; have := hb y; unfold w527648 at *; omega
      | succ n i => intro y q; have := ha y; have := hb y; have := i (τ y); unfold w527648 at *; omega
    have w450000 : ∀ y, a y 0 = b y 0 := fun y => le_antisymm (k b a hb ha _ y rfl) (k a b ha hb _ y rfl)
    have w456038 : ∀ n y, a y 1 = n → b y 1 = n := fun n => by
      induction n with
      | zero => exact τ.surjective.forall.2 fun y q => by
                  have := ha y; have := hb y; have := w450000 y; unfold w527648 at *; omega
      | succ n i => exact τ.surjective.forall.2 fun y q => by
                      have := ha y; have := hb y; have := w450000 y; have := i y; unfold w527648 at *; omega
    have w475049 : ∀ n y, a y 2 = n → b y 2 = n := fun n => by
      induction n with
      | zero => intro y q; have := ha y; have := hb y; have := w450000 y; unfold w527648 at *; omega
      | succ n i => intro y q; have := ha y; have := hb y; have := w450000 y; have := i (τ y); unfold w527648 at *; omega
    ext y i; fin_cases i
    exacts [w450000 y, (w456038 _ y rfl).symm, (w475049 _ y rfl).symm]
  choose l l1 w079641 using fun y => exists_min_image {z | τ.SameCycle z y} e ⟨y, by simp; rfl⟩
  simp only [mem_filter, mem_univ, true_and] at l1 w079641
  have w166225 : ∀ y z, τ.SameCycle y z → l y = l z := fun y z h =>
    he (le_antisymm (w079641 _ _ ((l1 z).trans h.symm)) (w079641 _ _ ((l1 y).trans h)))
  let n := fun y => Function.minimalPeriod τ (l y)
  have n0 : ∀ y, 0 < n y := fun y => Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts _)
  choose p p1 p2 using fun y => show ∃ i < n y, τ^[i] (l y) = y from by
    obtain ⟨i, -, h⟩ := (l1 y).exists_pow_eq'
    exact ⟨_, Nat.mod_lt i (n0 y), Function.iterate_mod_minimalPeriod_eq.trans h⟩
  have w285968 : ∀ y i, l (τ^[i] (l y)) = l y := fun y i => w166225 _ _ (Equiv.Perm.sameCycle_pow_left.2 (l1 y))
  have w042049 : ∀ y i, i ≤ n y → p (τ^[i] (l y)) = if i = n y then 0 else i := fun y i h => by
    have a := p1 (τ^[i] (l y)); have b := p2 (τ^[i] (l y))
    simp only [n, w285968] at a b
    split_ifs with q
    · exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod a (n0 y)).1 (b.trans (q ▸ Function.iterate_minimalPeriod))
    · exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod a (h.lt_of_ne q)).1 b
  have inj : ∀ y z, l y = l z → p y = p z → y = z := fun y z a b => by rw [← p2 y, a, b, p2]
  have w924829 : ∀ y, l (τ y) = l y := fun y => w166225 _ _ (by simp; rfl)
  have w888237 : ∀ y, n (τ y) = n y := fun y => congrArg (Function.minimalPeriod τ) (w924829 y)
  have w809400 : ∀ y i, n (τ^[i] (l y)) = n y := fun y i => congrArg (Function.minimalPeriod τ) (w285968 y i)
  have w182631 : ∀ y, p (τ y) = if p y + 1 = n y then 0 else p y + 1 := fun y => by
    rw [← w042049 y _ (p1 y), Function.iterate_succ_apply', p2]
  have w682313 : ∀ y, l y = y ↔ p y = 0 := fun y => ⟨fun h => by simpa [h] using w042049 y 0 zero_le, fun h => by
    simpa [h] using p2 y⟩
  have ok : ∀ y, w527648 (e (τ y)) ![e (l y), p y, n y - 1 - p y] ![e (l (τ y)), p (τ y), n (τ y) - 1 - p (τ y)] := fun y => by
    have := p1 y; have := w182631 y
    simp only [w527648, Matrix.cons_val, Ne, he.eq_iff, w682313, w888237]
    exact ⟨w924829 y, w079641 _ _ (.refl ..), by split_ifs at this <;> omega⟩
  refine ⟨_, fun s y => τ^[n y - p y - cond s 0 1] (l y), fun y i => ?_, fun b => ⟨fun h => w145165 _ _ h ok, by
    rintro rfl; exact ok⟩, fun y z a b => inj y z (he a) b, fun s y => ?_, fun y => ?_⟩
  · have : n y ≤ card J := Function.minimalPeriod_le_card
    have := p1 y; fin_cases i <;> simp [h1] <;> omega
  · have a := p1 y
    have b := w042049 y (n y - p y - cond s 0 1) (by omega)
    have c := w182631 (τ⁻¹ y); have c' := w888237 (τ⁻¹ y); have := p1 (τ⁻¹ y)
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at c c' this ⊢
    refine ⟨inj _ _ (by simp only [w285968]) ?_, congrArg e (w285968 ..), ?_, fun q => ?_⟩
    · rw [w042049 _ _ (by omega), w809400, b]; cases s <;> simp only [cond] <;> split_ifs <;> omega
    · cases s <;> simp only [cond, Matrix.cons_val] at b ⊢ <;> rw [b] <;> split_ifs at c ⊢ <;> omega
    · rw [(l1 y).eq_of_right q]; exact Function.iterate_fixed q _
  · have a := p1 y
    refine inj _ _ (by simp only [w285968, w924829]) ?_
    rw [w042049 _ _ (by omega), w809400, w042049 _ _ (by omega), w182631]; simp only [cond]; split_ifs <;> omega

def w394501 {J T V : Type} (ac : J → Prop) (w723876 : J → F) (tg : J → T) (w161593 : J → V) : Prop := ∀ i, ac i →
  ∃ j, ac j ∧ tg i = tg j ∧ w723876 i ≠ w723876 j ∧ w161593 i = w161593 j ∧ ∀ k, ac k → tg i = tg k → k = i ∨ k = j
lemma w005883 {J w613442 Kv : Type} (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) : w682678 y = v777704 (w394501 (fun j => y (j, .inl (.inl true)) = 1)
    (fun j => y (j, .inl (.inl false))) (fun j k => y (j, .inl (.inr k))) fun j k => y (j, .inr k)) := by
  refine w279204 ⟨fun h i a => ?_, fun h => ⟨fun i a => ?_, fun i j m => ?_⟩⟩
  · obtain ⟨j, m, r, u⟩ := h.1 i a
    exact ⟨j, m.2.1, funext m.2.2, r, funext (h.2 i j m), fun k b e => u k ⟨a, b, congrFun e⟩⟩
  · obtain ⟨j, b, e, r, -, u⟩ := h i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
  · obtain ⟨k, -, -, -, v, u⟩ := h i m.1
    rcases u j m.2.1 (funext m.2.2) with rfl | rfl
    exacts [fun _ => rfl, congrFun v]
section
variable {J J' T T' V V' : Type} {ac : J → Prop} {w723876 : J → F} {tg : J → T} {w161593 : J → V}
lemma w805292 (σ : J → J) (h : ∀ i, ac i → ac (σ i) ∧ w723876 i ≠ w723876 (σ i) ∧ ∀ k, ac k → (tg i = tg k ↔ k = i ∨ k = σ i)) :
    w394501 ac w723876 tg w161593 ↔ ∀ i, ac i → w161593 i = w161593 (σ i) := by
  refine forall₂_congr fun i a => ⟨fun ⟨j, b, e, r, v, _⟩ => ?_, fun v => ⟨_, (h i a).1, ((h i a).2.2 _ (h i a).1).2
    (.inr rfl), (h i a).2.1, v, fun k b => ((h i a).2.2 k b).1⟩⟩
  rcases ((h i a).2.2 j b).1 e with rfl | rfl
  exacts [absurd rfl r, v]
lemma w343378 {ι : Type} {I : ι → Type} (e : ∀ κ, I κ → J) (he : ∀ κ, (e κ).Injective)
    (h1 : ∀ j, ac j → ∃ κ i, e κ i = j) (h2 : ∀ κ i κ' i', tg (e κ i) = tg (e κ' i') → κ = κ') :
    w394501 ac w723876 tg w161593 ↔ ∀ κ, w394501 (ac ∘ e κ) (w723876 ∘ e κ) (tg ∘ e κ) (w161593 ∘ e κ) := by
  refine ⟨fun h κ i a => ?_, fun h i a => ?_⟩
  · obtain ⟨j, b, t, r, v, u⟩ := h _ a
    obtain ⟨κ', j, rfl⟩ := h1 j b
    obtain rfl := h2 _ _ _ _ t
    exact ⟨j, b, t, r, v, fun k c t => (u _ c t).imp (he _ ·) (he _ ·)⟩
  · obtain ⟨κ, i, rfl⟩ := h1 i a
    obtain ⟨j, b, t, r, v, u⟩ := h κ i a
    refine ⟨_, b, t, r, v, fun k c t => ?_⟩
    obtain ⟨κ', k, rfl⟩ := h1 k c
    obtain rfl := h2 _ _ _ _ t
    exact (u k c t).imp (congrArg _) (congrArg _)
end

end
end w357961.v810778
