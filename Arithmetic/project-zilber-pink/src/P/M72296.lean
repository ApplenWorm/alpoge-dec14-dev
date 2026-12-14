module

public import P.M36592

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w550942
open w080701 Finset

variable {n : ℕ}

theorem w246466 (a b : Fin n → ℝ≥0) (m : ℕ) : w499190 (fun j => a j + b j) m = w499190 a m + w499190 b m := by
  unfold w499190; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem w745800 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : w499190 (fun j => t * a j) m = t * w499190 a m := by
  unfold w499190; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem w603284 {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    w499190 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, w499190 (a i) m := by
  unfold w499190; rw [sum_comm (s := S)]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem w865163 (a : Fin n → ℝ≥0) (j : Fin n) : w499190 a j = a j + w499190 a (j + 1) := by
  have split : ∀ i : Fin n, (if (j : ℕ) ≤ i then a i else 0) =
      (if i = j then a i else 0) + if (j : ℕ) + 1 ≤ i then a i else 0 := by
    intro i; by_cases hij : i = j
    · subst hij; simp
    · have w573381 : (j : ℕ) + 1 ≤ i ↔ (j : ℕ) ≤ i := by have := Fin.val_ne_of_ne hij; omega
      simp [hij, w573381]
  unfold w499190; rw [sum_congr rfl fun i _ => split i, sum_add_distrib]; simp

theorem w683471 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : w499190 a m = 0 := by
  unfold w499190; exact sum_eq_zero fun j _ => by have := j.2; simp only [ite_eq_right_iff]; intro; omega

def w117678 (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem w958342 {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (w117678 n m j : ℝ) * f (j + 1) = f m := by
  cases m with
  | zero => simp [w117678, h0]
  | succ k =>
    rw [sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [w117678]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [w117678, this]

theorem w640469 {m : ℕ} (hm : m ≤ n) (i : ℕ) : w499190 (w117678 n m) i = if i < m then 1 else 0 := by
  cases m with
  | zero => simp [w499190, w117678]
  | succ k =>
    rw [w499190, sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [w117678]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [w117678, this]

theorem w970788 {a a' : Fin n → ℝ≥0} (h : w004246 a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * w117678 n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * w117678 n j i := by
  have hi : ∀ i : Fin n, ∑ j : Fin n, (w499190 a j - w499190 a' j) * w117678 n (j + 1) i = w499190 a i - w499190 a' i := by
    intro i; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [w117678]
    · intro j _ hj; have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm); simp [w117678, this]
  have hi' : ∀ i : Fin n, ∑ j : Fin n, (w499190 a j - w499190 a' j) * w117678 n j i = w499190 a (i + 1) - w499190 a' (i + 1) := by
    intro i; by_cases hn : (i : ℕ) + 1 < n
    · rw [sum_eq_single_of_mem (⟨i + 1, hn⟩ : Fin n) (mem_univ _)]
      · simp [w117678]
      · intro j _ hj; have : (i : ℕ) + 1 ≠ j := fun e => hj (Fin.ext e.symm); simp [w117678, this]
    · rw [w683471 a (by omega), w683471 a' (by omega), tsub_self]
      exact sum_eq_zero fun j _ => by have := j.2; simp [w117678, show (i : ℕ) + 1 ≠ j by omega]
  refine ⟨fun j => w499190 a' j - w499190 a (j + 1), fun j => w499190 a j - w499190 a' j,
    fun j => tsub_le_iff_left.2 (h j).2.1, fun i => ?_, fun i => ?_⟩
  · rw [hi, add_comm (w499190 a' (i : ℕ) - w499190 a ((i : ℕ) + 1)), tsub_add_tsub_cancel (h i).1 (h i).2.2, w865163 a i, add_tsub_cancel_right]
  · rw [hi', tsub_add_tsub_cancel (h i).2.2 (h (i + 1)).1, w865163 a' i, add_tsub_cancel_right]

theorem w349043 {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * w117678 n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * w117678 n j i) (κ : ℝ) : v296260 n κ a - v296260 n κ a' = (∑ j, c j : ℝ) * κ := by
  have row : ∀ j : Fin n, ∑ i : Fin n, ((w117678 n (j + 1) i : ℝ) - w117678 n j i) * ((i : ℕ) + 1) = 1 := fun j => by
    have up := w958342 (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
    have down := w958342 (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
    push_cast at up down; simp only [sub_mul, sum_sub_distrib, up, down]; ring
  have diff : ∀ i, (a i : ℝ) - a' i = ∑ j, (c j : ℝ) * ((w117678 n (j + 1) i : ℝ) - w117678 n j i) := fun i => by
    rw [h i, h' i]; push_cast; simp only [mul_sub, sum_sub_distrib]; ring
  calc v296260 n κ a - v296260 n κ a' = ∑ i : Fin n, ((a i : ℝ) - a' i) * ((i : ℕ) + 1) * κ := by
        rw [v296260, v296260, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ j, (c j : ℝ) * (∑ i : Fin n, ((w117678 n (j + 1) i : ℝ) - w117678 n j i) * ((i : ℕ) + 1)) * κ := by
        simp only [diff, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = (∑ j, c j : ℝ) * κ := by simp only [row, mul_one, ← sum_mul]

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then w117678 n m q.2.2 else 0
def v054334 (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem w630301 (l : Λ) (j : Fin n) : (fun q => v054334 α γ l j (Equiv.swap α γ q.1, q.2)) = v054334 γ α l j := by
  funext ⟨δ, q⟩
  simp only [v054334, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem w983811 (w713276 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    v054334 α γ l j (α, l', i) = if l' = l then w117678 n (j + 1) i else 0 := by
  simp [v054334, gen, w713276]

theorem w452358 (w713276 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    v054334 α γ l j (γ, l', i) = if l' = l then w117678 n j i else 0 := by
  simp [v054334, gen, w713276.symm]

theorem w867163 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : v054334 α γ l j (δ, l', i) = 0 := by
  simp [v054334, gen, h, h']

def w938749 (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (w499190 (fun j => w (α, l, j)) m : ℝ) - w499190 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem w567787 (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    w938749 α γ (w + w') l m = w938749 α γ w l m + w938749 α γ w' l m := by
  unfold w938749; simp only [Pi.add_apply, w246466, NNReal.coe_add]; ring

omit [DecidableEq σ] in
theorem w792361 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    w938749 α γ (t • w) l m = t * w938749 α γ w l m := by
  unfold w938749; simp only [Pi.smul_apply, smul_eq_mul, w745800, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem w114414 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    w938749 α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, w938749 α γ (w i) l m := by
  unfold w938749; simp only [Finset.sum_apply, w603284, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem w044556 {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ w938749 α γ w l m ↔ w499190 (fun j => w (γ, l, j)) m ≤ w499190 (fun j => w (α, l, j)) m := by
  rw [w938749, sub_nonneg, NNReal.coe_le_coe]

theorem w088354 (w713276 : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    w938749 α γ (v054334 α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  by_cases hl : l' = l
  · subst hl; simp only [w938749, w983811 w713276, w452358 w713276, ite_true, true_and]
    rw [w640469 (m := j + 1) j.2, w640469 j.2.le]; rcases lt_trichotomy m j with h | h | h
    · simp [h, show m < (j : ℕ) + 1 by omega, show m ≠ (j : ℕ) by omega]
    · simp [h]
    · simp [show ¬ m < (j : ℕ) + 1 by omega, show ¬ m < (j : ℕ) by omega, show m ≠ (j : ℕ) by omega]
  · simp [w938749, w983811 w713276, w452358 w713276, hl, w499190]

variable [Fintype σ] {η : ℝ}

def v489398 (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η

omit [DecidableEq σ] in
theorem w436946 (w w' u : σ × Λ × Fin n → ℝ≥0) : v489398 η (w + w') u = v489398 η w u + v489398 η w' u := by
  unfold v489398; simp only [Pi.add_apply, NNReal.coe_add, add_mul, sum_add_distrib]

omit [DecidableEq σ] in
theorem w802858 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : v489398 η (t • w) u = t * v489398 η w u := by
  unfold v489398; simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem w499464 (w u : σ × Λ × Fin n → ℝ≥0) : v489398 η w u = v489398 η u w := by
  unfold v489398; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_; rw [min_comm]; ring

omit [DecidableEq σ] in
theorem w912108 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    v489398 η (∑ i ∈ S, w i) u = ∑ i ∈ S, v489398 η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [v489398]
  | cons i S hi ih => rw [sum_cons, sum_cons, w436946, ih]

theorem w351673 (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    v489398 η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * v489123 η := by
  unfold v489398; rw [Fintype.sum_eq_single δ fun β hβ => by simp [gen, hβ],
    Fintype.sum_eq_single l fun l' hl => by simp [gen, hl], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← w958342 hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * v489123 η) (by simp)]
  refine sum_congr rfl fun i _ => ?_; simp only [gen, and_self, ite_true, Nat.succ_min_succ]; push_cast; ring

theorem w064809 (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    v489398 η (v054334 γ α l j) u = v489398 η (v054334 α γ l j) u - w938749 α γ u l j * v489123 η := by
  have step : ∀ δ, v489398 η (gen δ l (j + 1)) u = v489398 η (gen δ l j) u + w499190 (fun i => u (δ, l, i)) j * v489123 η := by
    intro δ; rw [w351673 δ l (m := j + 1) j.2, w351673 δ l j.2.le, w499190, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; by_cases h : (j : ℕ) ≤ i
    · simp only [h, ↓reduceIte]; rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast; ring
    · simp only [h, ↓reduceIte]; rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [v054334, v054334, w436946, w436946, step, step, w938749]; ring

theorem w092861 (w713276 : α ≠ γ) (l : Λ) (j : Fin n) :
    v489398 η (v054334 α γ l j) (v054334 α γ l j) = (2 * j + 1) * v489123 η := by
  have up := w958342 (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * v489123 η) (by simp)
  have down := w958342 (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * v489123 η) (by simp)
  nth_rw 1 [v054334]; rw [w436946, w351673 α l (m := j + 1) j.2, w351673 γ l j.2.le]
  simp only [w983811 w713276, w452358 w713276, ite_true, mul_assoc, up, down, min_self]; push_cast; ring

omit [DecidableEq σ] in
theorem w000174 (h0 : 0 ≤ v489123 η) (h1 : v489123 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    v489398 η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have w012600 : ∑ q, (w q : ℝ) = ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) := by simp only [Fintype.sum_prod_type]
  have part : ∀ α (l : Λ), ∑ j : Fin n, (w (α, l, j) : ℝ) ≤ ∑ q, (w q : ℝ) := fun α l => by
    rw [w012600]; refine le_trans ?_ (single_le_sum (f := fun β => ∑ l' : Λ, ∑ j : Fin n, (w (β, l', j) : ℝ))
      (fun _ _ => by positivity) (mem_univ α))
    exact single_le_sum (f := fun l' : Λ => ∑ j : Fin n, (w (α, l', j) : ℝ)) (fun _ _ => by positivity) (mem_univ l)
  have term : ∀ α l (j j' : Fin n), (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η ≤
      w (α, l, j) * (n * w (α, l, j')) := fun α l j j' => by
    have w159613 : ((min (j : ℕ) j' : ℕ) : ℝ) + 1 ≤ n := by
      have : min (j : ℕ) j' + 1 ≤ n := by have := j.2; omega
      exact_mod_cast this
    calc (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η ≤ (w (α, l, j) * w (α, l, j') : ℝ) * n * 1 := by
          gcongr
      _ = _ := by ring
  calc v489398 η w w ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * ∑ j' : Fin n, (w (α, l, j') : ℝ)) := by
        unfold v489398; refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        rw [mul_sum, mul_sum]; exact sum_le_sum fun j' _ => term α l j j'
    _ ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * (n * ∑ q, (w q : ℝ))) := by
        refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt j.2
        have hS : (0 : ℝ) ≤ ∑ q, (w q : ℝ) := by positivity
        gcongr; exact (part α l).trans (le_mul_of_one_le_left hS hn)
    _ = (n * ∑ q, (w q : ℝ)) ^ 2 := by
        simp only [← sum_mul, ← w012600]; ring

theorem w248746 (l : Λ) (j : Fin n) : ∑ q, (v054334 α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) (m : ℕ), m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm; have key := w958342 hm (fun k => if k = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, ite_false, mul_one] at key
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun β h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun l' h => by simp [gen, h]]
    simp only [gen, and_self, ite_true]; rw [key]; split_ifs <;> norm_num
  simp only [v054334, Pi.add_apply, NNReal.coe_add, sum_add_distrib]; linarith [one α (j + 1) j.2, one γ j j.2.le]

omit [Fintype σ] in
theorem w607179 (w713276 : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : w004246 (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, v296260 n κ (fun j => a (α, j)) - v296260 n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), w946033 η Λ a =
      w946033 η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • v054334 α γ x.1 x.2 := by
  obtain ⟨b, c, hc, hb, hb'⟩ := w970788 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, fun j => by simp, w349043 hb hb',
    fun η Λ => ?_⟩
  have w599225 : ∀ (l : Λ) (d : Fin n → ℝ≥0), ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun l d => by
    rw [Fintype.sum_eq_single l fun l' h => by simp [Ne.symm h], sum_mul]
    exact sum_congr rfl fun j _ => by simp only [ite_true]; ring
  funext ⟨δ, l, i⟩
  simp only [w946033, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hα : δ = α
  · subst hα
    simp only [w983811 w713276, w599225, true_or, ite_true, hb, add_mul]
  by_cases hγ : δ = γ
  · subst hγ
    simp only [w452358 w713276, w599225, or_true, ite_true, hb', add_mul]
  simp [w867163 hα hγ, hα, hγ]

end w357961.w075803.w550942
