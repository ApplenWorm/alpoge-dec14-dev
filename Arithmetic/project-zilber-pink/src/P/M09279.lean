module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
variable {V : Type} {w914793 Wo w147319 w167489 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (w147319 v)] [∀ v, Fintype (w167489 v)]

def w417749 (T : (∀ v, w914793 v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, w914793 v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : w914793 v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def w545288 (S : (∀ v, w914793 v × Wo v) → ℚ) (T : (∀ v, w147319 v × w167489 v) → ℚ)
    (x : ∀ v, (w914793 v × w147319 v) × (Wo v × w167489 v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def w593968 (n : ℕ) (T : (∀ v, w914793 v × Wo v) → ℚ) (x : ∀ v, (Fin n → w914793 v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace w495053
set_option linter.unusedSectionVars false

private theorem w783702 {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) := by
  exact funext fun w => Function.apply_update g x v a w

theorem w885657 {S : (∀ v, w914793 v × Wo v) → ℚ} {T : (∀ v, w147319 v × w167489 v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : w417749 S ord h) (hT : w417749 T ord h') : w417749 (w545288 S T) ord (h + h') := by
  obtain ⟨p, hp0, hpd, hps, hpT⟩ := hS
  obtain ⟨q, w190203, w146431, hqs, w679150⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (hp0 _ _) (w190203 _ _), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ (· * ·) (hpd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl)
      (w146431 v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl)
  · refine le_of_eq_of_le ?_ (mul_le_one₀ (hps v fun w => ((x w).1.1, (x w).2.1))
      (sum_nonneg fun _ _ => w190203 _ _) (hqs v fun w => ((x w).1.2, (x w).2.2)))
    rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg₂ (· * ·)
      (congrArg (p v) (w783702 (fun _ y => (y.1.1, y.2.1)) x v _))
      (congrArg (q v) (w783702 (fun _ y => (y.1.2, y.2.2)) x v _))
  · simp only [w545288, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hpT _) (w679150 _) (abs_nonneg _) ((abs_nonneg _).trans (hpT _))

theorem w433074 {T : (∀ v, w914793 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : w417749 T ord h)
    (n : ℕ) :
    w417749 (w593968 n T) ord (n * h) := by
  obtain ⟨p, hp0, hpd, hps, hpT⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i),
    fun v x => prod_nonneg fun i _ => hp0 _ _, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => hpd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl
  · refine le_of_eq_of_le ?_ (prod_le_one₀ (s := univ) (fun i _ => sum_nonneg fun _ _ => hp0 _ _)
      fun i _ => hps v fun w => ((x w).1 i, (x w).2 i))
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun a _ => prod_congr rfl fun i _ => congrArg (p v)
      (w783702 (fun _ y => (y.1 i, y.2 i)) x v _)
  · simp only [w593968, Rat.cast_prod, abs_prod, Real.exp_nat_mul]
    rw [prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hpT _

section w581994
variable (T : (∀ v, w914793 v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def v296260 (k : ℕ) (x : ∀ v, w914793 v × Wo v) : ℝ :=
  ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem w009076 (k : ℕ) (x : ∀ v, w914793 v × Wo v) : 0 ≤ v296260 T ord k x := by
  exact sum_nonneg fun _ _ => abs_nonneg _

private theorem w922756 {k k' : ℕ} {x y : ∀ v, w914793 v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : v296260 T ord k x = v296260 T ord k' y := by
  unfold v296260; congr 1; ext x'
  simp only [mem_filter, mem_univ, true_and, ← hk]
  exact forall_congr' fun u => imp_congr_right fun hu => by rw [h u hu]

private theorem w672844 (k : ℕ) (x : ∀ v, w914793 v × Wo v) :
    v296260 T ord (k + 1) x ≤ v296260 T ord k x := by
  unfold v296260
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (by omega)

private theorem w575579 (v : V) (x : ∀ v, w914793 v × Wo v) :
    ∑ a : w914793 v, v296260 T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤
      v296260 T ord (ord v) x := by
  classical
  unfold v296260
  conv_rhs => rw [← sum_fiberwise _ fun x' : ∀ v, w914793 v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_)
    fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (by omega)]⟩
  rw [hx' u (by omega), Function.update_of_ne (by rintro rfl; omega)]

private theorem w191355 (k : ℕ) (x : ∀ v, w914793 v × Wo v) : |(T x : ℝ)| ≤ v296260 T ord k x := by
  exact single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem w191995 (w472461 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (w914793 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : w417749 T ord h := by
  have w632369 : ∀ u, ord u < ord t + 1 → u = t := fun u hu => by
    by_contra w713276; have := ht u w713276; omega
  refine ⟨fun v x => if v = t then 1 else v296260 T ord (ord v + 1) x / v296260 T ord (ord v) x,
    fun v x => ?_, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    exacts [zero_le_one, div_nonneg (w009076 T ord _ x) (w009076 T ord _ x)]
  · dsimp only
    split_ifs with w573381
    · rfl
    rw [w922756 T ord (fun _ => Iff.rfl) fun u hu => ?_, w922756 T ord (fun _ => Iff.rfl) h2]
    rcases eq_or_ne u v with rfl | huv
    exacts [Prod.ext h1 (@Subsingleton.elim _ (hW u w573381) _ _),
      h2 u (by have := w472461.ne huv; omega)]
  · by_cases w573381 : v = t
    · subst w573381
      simpa using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have hd (a : w914793 v) : v296260 T ord (ord v) (Function.update x v (a, (x v).2)) =
        v296260 T ord (ord v) x := w922756 T ord (fun _ => Iff.rfl) fun u hu =>
      Function.update_of_ne (by rintro rfl; omega) _ _
    simp only [if_neg w573381, hd, ← sum_div]
    exact div_le_one_of_le₀ (w575579 T ord v x) (w009076 T ord _ x)
  · have key : ∀ k, ord t + 1 ≤ k → v296260 T ord k x ≤ Real.exp h *
        ∏ v with ord v < k,
          if v = t then 1 else v296260 T ord (ord v + 1) x / v296260 T ord (ord v) x := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [eq_singleton_iff_unique_mem.2 ⟨by simp, fun u hu => w632369 u (mem_filter.1 hu).2⟩,
          prod_singleton, if_pos rfl, mul_one]
        refine le_trans (le_of_eq ?_) (hh (x t))
        unfold v296260; congr 1; ext x'
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun g => g t (by omega), fun g u hu => by obtain rfl := w632369 u hu; exact g⟩
      | succ k hk ih =>
        by_cases w573381 : ∃ v, ord v = k
        · obtain ⟨v, rfl⟩ := w573381
          have hvt : v ≠ t := by rintro rfl; omega
          have hf : univ.filter (ord · < ord v + 1) = insert v (univ.filter (ord · < ord v)) := by
            ext u
            simp only [mem_filter, mem_univ, true_and, mem_insert, Nat.lt_succ_iff_lt_or_eq,
              w472461.eq_iff]
            exact or_comm
          rw [hf, prod_insert (by simp), if_neg hvt, mul_left_comm]
          exact le_of_eq_of_le (div_mul_cancel_of_imp fun h0 => le_antisymm
            (h0 ▸ w672844 T ord _ x) (w009076 T ord _ x)).symm
            (mul_le_mul_of_nonneg_left ih
              (div_nonneg (w009076 T ord _ x) (w009076 T ord _ x)))
        · push_neg at w573381
          have hk' : ∀ u, ord u < k + 1 ↔ ord u < k :=
            fun u => by have := w573381 u; omega
          rw [w922756 T ord hk' fun _ _ => rfl, filter_congr fun u _ => hk' u]
          exact ih
    have hK := key (univ.sup ord + 1) (by have := le_sup (f := ord) (mem_univ t); omega)
    rw [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (le_sup (mem_univ v))] at hK
    exact (w191355 T ord _ x).trans hK

end w581994
end w495053
end w357961.v174784
