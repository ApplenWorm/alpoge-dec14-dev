module

public import P.M65961
public import P.M00506

@[expose] public section

open Finset

namespace w357961.w080086.w349568

theorem w698531 {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  refine (Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)) h).trans ?_
  rw [sum_range_sub' (fun i => φ a (i + h * a)), show 0 + h * (a : ℕ) = a * h by ring,
    show h + h * (a : ℕ) = (a + 1) * h by ring]

variable {P : Type} (F : v412880 P) {g m h : ℕ} {κ : ℝ} (ι : w566519 m → P) (Φ : v297605 → P)

def w199237 : Prop :=
  ∀ a a' : v297605, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def w623087 (κ : ℝ) : Prop :=
  ∀ a : v297605, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (w301100 p)| ≤ κ

noncomputable def w542240 (s : w379801 (2 * m * h)) (l : w651222) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (w917702 s)) (ι (target (v382616 s) l)) -
      F.d (Φ (w134817 (w544040 s l))) (ι (target (v382616 s) l)))

variable {F Φ}

theorem w199237.w957095 (hΦ : w199237 F Φ) (s : w379801 g) (l : w651222) :
    F.d (Φ (w917702 s)) (Φ (w134817 (w544040 s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (w285281 s) (w925720 _)).trans_eq ?_
  rw [w770331 s i, w063126, w055912]
  cases b <;> simp [w472177, w626097]

theorem w199237.w814699 (hΦ : w199237 F Φ) (s : w379801 (2 * m * h)) (i : Fin 2) (b : Bool) :
    w542240 F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (v749107 i (v516291 (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev))))
          (ι (target (v382616 s) (i, b))) -
        F.d (Φ (v749107 i (v516291 (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev))))
          (ι (target (v382616 s) (i, b)))) := by
  have k (b' : Bool) := (F.w707229 _ (Φ (w917702 s)) (ι (target (v382616 s) (i, b)))).trans
    (add_le_add ((F.v866139 _ _).trans_le (hΦ.w957095 s (i, b'))) le_rfl)
  have w450000 := k false
  have w456038 := k true
  unfold w542240
  cases b <;> simp only [w063126, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_one_div (2 : ℝ)] at w450000 w456038 ⊢ <;>
    linarith

variable {ι}

theorem w199237.w010632 (hΦ : w199237 F Φ) (hι : w623087 F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2)
    (b : Bool) (r : Fin (2 * m * h)) :
    ∑ x, w542240 F ι Φ (v963957 i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hh : h ≠ 0 := by rintro rfl; exact r.elim0
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (v749107 i (v516291 (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (v963957 i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : w542240 F ι Φ (v963957 i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    simpa only [w528375, w233326, w478795] using hΦ.w814699 ι (v963957 i x r) i b
  have w376156 (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := w666033 hm i b a r
    have w962180 {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (w499562 i (w788705 hn) (w113734 r)) (target (v963957 i a r.divNat) (i, b))
    have n0 := w962180 (Nat.mul_le_mul_right h a.isLt.le)
    have n1 := w962180 (Nat.mul_le_mul_right h a.isLt)
    simp only [σ, φ] at hd ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;>
      linarith [n0.1, n0.2, n1.1, n1.2]
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, w698531, mul_sum]
  have low := sum_le_sum fun a (_ : a ∈ univ) => w376156 a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  have e2 : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  have w694113 : ((2 * m : ℕ) : ℝ) * (1 / m - 1 / m ^ 2 - 2 * κ) = 2 - 2 * m * (1 / m ^ 2 + 2 * κ) := by
    push_cast; field_simp; ring
  linarith

theorem w199237.w177802 (hΦ : w199237 F Φ) (hι : w623087 F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : w379801 (2 * m * h), ∑ l, w542240 F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [w132472 i]
  exact (sum_le_card_nsmul univ _ _ fun r _ => hΦ.w010632 hι hm i b r).trans_eq (by simp)

theorem w623087.w693445 (hι : w623087 F ι Φ κ) (s : w379801 (2 * m * h)) (l : w651222) :
    |F.d (Φ (w917702 s)) (ι (target (v382616 s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (w285281 s) _) (w390818 s l))

theorem w623087.w016146 (hι : w623087 F ι Φ κ) (e : v879065 (2 * m * h)) :
    F.d (Φ (w134817 (v614483 e))) (ι (w545243 (w387122 e))) ≤ κ + 1 / m := by
  have := (abs_sub_le_iff.mp (hι _ (w925720 (v614483 e)) (w545243 (w387122 e)))).1
  linarith [w642645 e]

end w357961.w080086.w349568
