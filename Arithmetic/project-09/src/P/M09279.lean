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
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w

theorem w885657 {S : (∀ v, w914793 v × Wo v) → ℚ} {T : (∀ v, w147319 v × w167489 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : w417749 S ord h) (hT : w417749 T ord h') : w417749 (w545288 S T) ord (h + h') := by
  obtain ⟨p, p0, w154837, psum, pS⟩ := hS
  obtain ⟨q, q0, w679195, w408437, w147868⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (w154837 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (w679195 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [w783702 (X := fun w => (w914793 w × w147319 w) × (Wo w × w167489 w)) fun w a => (a.1.1, a.2.1),
      w783702 (X := fun w => (w914793 w × w147319 w) × (Wo w × w167489 w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (w408437 v _)
  · rw [w545288, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (w147868 _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))

theorem w433074 {T : (∀ v, w914793 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : w417749 T ord h) (n : ℕ) :
    w417749 (w593968 n T) ord (n * h) := by
  obtain ⟨p, p0, w154837, psum, w485854⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => w154837 v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i : Fin n) := w783702 (X := fun w => (Fin n → w914793 w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [w593968, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => w485854 _

section w581994
variable (T : (∀ v, w914793 v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def v296260 (k : ℕ) (x : ∀ v, w914793 v × Wo v) : ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem w009076 (k : ℕ) (x : ∀ v, w914793 v × Wo v) : 0 ≤ v296260 T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem w922756 {k k' : ℕ} {x y : ∀ v, w914793 v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : v296260 T ord k x = v296260 T ord k' y := by
  classical
  unfold v296260
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]

private theorem w672844 (k : ℕ) (x : ∀ v, w914793 v × Wo v) : v296260 T ord (k + 1) x ≤ v296260 T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)

private theorem w575579 (v : V) (x : ∀ v, w914793 v × Wo v) :
    ∑ a : w914793 v, v296260 T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤ v296260 T ord (ord v) x := by
  classical
  rw [v296260, ← sum_fiberwise _ fun x' : ∀ v, w914793 v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]

private theorem w191355 (k : ℕ) (x : ∀ v, w914793 v × Wo v) : |(T x : ℝ)| ≤ v296260 T ord k x :=
  single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem w191995 (w472461 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (w914793 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : w417749 T ord h := by
  let p : V → (∀ v, w914793 v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else v296260 T ord (ord v + 1) x / v296260 T ord (ord v) x
  have p0 (v x) : 0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (w009076 ..) (w009076 ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases w573381 : v = t
    · simp only [p, w573381, ite_true]
    have := hW v w573381
    have h3 : ∀ u, ord u < ord v + 1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := w472461 e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, w922756 T ord (fun _ => Iff.rfl) h2, w922756 T ord (fun _ => Iff.rfl) h3]
  · by_cases w573381 : v = t
    · subst w573381
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a : w914793 v) : v296260 T ord (ord v) (Function.update x v (a, (x v).2)) = v296260 T ord (ord v) x :=
      w922756 T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, w573381, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (w575579 T ord v x) (w009076 ..)
  have w033192 : ∀ k, ord t + 1 ≤ k → v296260 T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v : V) : ord v < ord t + 1 ↔ v = t :=
        ⟨fun w573381 => by_contra fun w713276 => (ht v w713276).not_ge (Nat.le_of_lt_succ w573381), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v w573381 => ite_eq_left ((only v).1 (mem_filter.1 w573381).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases w573381 : ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := w573381
        have hvt : v ≠ t := fun e => by simp [e] at hk
        have hs : (univ.filter fun u => ord u < ord v + 1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, w472461.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (w009076 T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ w672844 T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have w118672 (u : V) : ord u < k + 1 ↔ ord u < k := by
          have := not_exists.1 w573381 u
          omega
        simp only [w118672]
        exact (w672844 T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (w191355 T ord _ x).trans (w033192 (k + 1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this

end w581994
end w495053
end w357961.v174784
