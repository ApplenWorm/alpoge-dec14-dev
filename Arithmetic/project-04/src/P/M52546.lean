module

public import P.M65961
public import P.M00506

@[expose] public section

open Finset

namespace w357961.w080086.w349568

theorem w698531 {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have w157548 : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [w157548, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : v412880 P) {g m h : ℕ} {κ : ℝ} (ι : w566519 m → P) (Φ : v297605 → P)

def w199237 : Prop :=
  ∀ a a' : v297605, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def w623087 (κ : ℝ) : Prop := ∀ a : v297605, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (w301100 p)| ≤ κ

noncomputable def w542240 (s : w379801 (2 * m * h)) (l : w651222) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (w917702 s)) (ι (target (v382616 s) l)) - F.d (Φ (w134817 (w544040 s l))) (ι (target (v382616 s) l)))

variable {F Φ}

theorem w199237.w957095 (hΦ : w199237 F Φ) (s : w379801 g) (l : w651222) :
    F.d (Φ (w917702 s)) (Φ (w134817 (w544040 s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (w285281 s) (w925720 _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [w770331 s i, w063126, w055912]
  cases b
  · simp only [Bool.false_eq_true, ite_false, w472177, abs_of_nonneg hg]
  · simp only [ite_true, w626097, abs_neg, abs_of_nonneg hg]

theorem w199237.w814699 (hΦ : w199237 F Φ) (s : w379801 (2 * m * h)) (i : Fin 2) (b : Bool) :
    w542240 F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (v749107 i (v516291 (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (v382616 s) (i, b))) -
        F.d (Φ (v749107 i (v516291 (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target (v382616 s) (i, b)))) := by
  have h₁ := F.w707229 (Φ (w134817 (w544040 s (i, !b)))) (Φ (w917702 s)) (ι (target (v382616 s) (i, b)))
  have h₂ := hΦ.w957095 s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.v866139] at h₂
  rw [w542240]
  rw [w063126] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem w199237.w010632 (hΦ : w199237 F Φ) (hι : w623087 F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, w542240 F ι Φ (v963957 i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (v749107 i (v516291 (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (v963957 i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := w666033 hm i b a r
    have h₁ := abs_le.1 (hι _ (w499562 i (w788705 (Nat.mul_le_mul_right h a.2.le)) (w113734 r))
      (target (v963957 i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (w499562 i (w788705 (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (w113734 r)) (target (v963957 i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, w542240 F ι Φ (v963957 i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [w528375, w233326, w478795] using hΦ.w814699 ι (v963957 i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, w698531, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem w199237.w177802 (hΦ : w199237 F Φ) (hι : w623087 F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : w379801 (2 * m * h), ∑ l, w542240 F ι Φ s l ≤ 4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [w132472 l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.w010632 hι hm l.1 l.2 r).trans_eq (by simp)

theorem w623087.w693445 (hι : w623087 F ι Φ κ) (s : w379801 (2 * m * h)) (l : w651222) :
    |F.d (Φ (w917702 s)) (ι (target (v382616 s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (w285281 s) _) (w390818 s l))

theorem w623087.w016146 (hι : w623087 F ι Φ κ) (e : v879065 (2 * m * h)) :
    F.d (Φ (w134817 (v614483 e))) (ι (w545243 (w387122 e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (w925720 (v614483 e)) (w545243 (w387122 e)))).2
  linarith [w642645 e]

end w357961.w080086.w349568
