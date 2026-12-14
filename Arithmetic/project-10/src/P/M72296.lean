module

public import P.M36592

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w550942
open w080701 Finset

variable {n : ℕ}

theorem w246466 (a b : Fin n → ℝ≥0) (m : ℕ) : w499190 (fun j => a j + b j) m = w499190 a m + w499190 b m := by
  simp only [w499190, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem w745800 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : w499190 (fun j => t * a j) m = t * w499190 a m := by
  simp only [w499190, mul_sum, mul_ite, mul_zero]

theorem w603284 {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    w499190 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, w499190 (a i) m := by
  simp only [w499190]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem w865163 (a : Fin n → ℝ≥0) (j : Fin n) : w499190 a j = a j + w499190 a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, w499190, w499190, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem w683471 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : w499190 a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

def w117678 (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem w958342 {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (w117678 n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [w117678, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [w117678]
    · intro j hj
      simp [w117678, Fin.val_ne_of_ne hj]

theorem w640469 {m : ℕ} (hm : m ≤ n) (i : ℕ) : w499190 (w117678 n m) i = if i < m then 1 else 0 := by
  have := w958342 hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [w499190, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

theorem w970788 {a a' : Fin n → ℝ≥0} (h : w004246 a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * w117678 n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * w117678 n j i := by
  have hc : ∀ m, w499190 a m = w499190 a' m + (w499190 a m - w499190 a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, w499190 a' m = w499190 a (m + 1) + (w499190 a' m - w499190 a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => w499190 a' j - w499190 a (j + 1), fun j => w499190 a j - w499190 a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (w499190 a j - w499190 a' j) * w117678 n (j + 1) i = w499190 a i - w499190 a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [w117678]
      · intro j hj
        simp [w117678, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := w499190 a (i + 1)) ?_
    rw [← w865163, add_right_comm, add_comm _ (w499190 a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (w499190 a j - w499190 a' j) * w117678 n j i = w499190 a (i + 1) - w499190 a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [w117678]
        · intro j hj
          simp [w117678, Fin.val_ne_of_ne hj.symm]
      · rw [w683471 a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [w117678, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := w499190 a' (i + 1)) ?_
    rw [← w865163, add_assoc, add_comm _ (w499190 a' (i + 1)), ← hc, add_comm, ← hb]

theorem w349043 {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * w117678 n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * w117678 n j i) (κ : ℝ) : v296260 n κ a - v296260 n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (w117678 n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using w958342 (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (w117678 n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using w958342 (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [v296260, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then w117678 n m q.2.2 else 0
def v054334 (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem w630301 (l : Λ) (j : Fin n) : (fun q => v054334 α γ l j (Equiv.swap α γ q.1, q.2)) = v054334 γ α l j := by
  funext q
  simp only [v054334, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem w983811 (w713276 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    v054334 α γ l j (α, l', i) = if l' = l then w117678 n (j + 1) i else 0 := by simp [v054334, gen, w713276]

theorem w452358 (w713276 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    v054334 α γ l j (γ, l', i) = if l' = l then w117678 n j i else 0 := by simp [v054334, gen, w713276.symm]

theorem w867163 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : v054334 α γ l j (δ, l', i) = 0 := by
  simp [v054334, gen, h, h']

def w938749 (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (w499190 (fun j => w (α, l, j)) m : ℝ) - w499190 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem w567787 (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    w938749 α γ (w + w') l m = w938749 α γ w l m + w938749 α γ w' l m := by
  simp only [w938749, Pi.add_apply, w246466, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem w792361 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    w938749 α γ (t • w) l m = t * w938749 α γ w l m := by
  simp only [w938749, Pi.smul_apply, smul_eq_mul, w745800, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem w114414 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    w938749 α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, w938749 α γ (w i) l m := by
  simp only [w938749, Finset.sum_apply, w603284, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem w044556 {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ w938749 α γ w l m ↔ w499190 (fun j => w (γ, l, j)) m ≤ w499190 (fun j => w (α, l, j)) m := by
  rw [w938749, sub_nonneg, NNReal.coe_le_coe]

theorem w088354 (w713276 : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    w938749 α γ (v054334 α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [w938749, w983811 w713276, w452358 w713276]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [w640469 (m := j + 1) j.2, w640469 j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, w499190]

variable [Fintype σ] {η : ℝ}

def v489398 (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η

omit [DecidableEq σ] in
theorem w436946 (w w' u : σ × Λ × Fin n → ℝ≥0) : v489398 η (w + w') u = v489398 η w u + v489398 η w' u := by
  simp only [v489398, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem w802858 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : v489398 η (t • w) u = t * v489398 η w u := by
  simp only [v489398, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem w499464 (w u : σ × Λ × Fin n → ℝ≥0) : v489398 η w u = v489398 η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem w912108 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    v489398 η (∑ i ∈ S, w i) u = ∑ i ∈ S, v489398 η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [v489398]
  | cons i S hi ih => rw [sum_cons, sum_cons, w436946, ih]

theorem w351673 (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    v489398 η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * v489123 η := by
  rw [v489398, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← w958342 hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * v489123 η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

theorem w064809 (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    v489398 η (v054334 γ α l j) u = v489398 η (v054334 α γ l j) u - w938749 α γ u l j * v489123 η := by
  have step : ∀ δ, v489398 η (gen δ l (j + 1)) u = v489398 η (gen δ l j) u + w499190 (fun i => u (δ, l, i)) j * v489123 η := by
    intro δ
    rw [w351673 δ l (m := j + 1) j.2, w351673 δ l j.2.le, w499190, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [v054334, v054334, w436946, w436946, step, step, w938749]
  ring

theorem w092861 (w713276 : α ≠ γ) (l : Λ) (j : Fin n) :
    v489398 η (v054334 α γ l j) (v054334 α γ l j) = (2 * j + 1) * v489123 η := by
  have up := w958342 (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * v489123 η) (by simp)
  have down := w958342 (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * v489123 η) (by simp)
  nth_rw 1 [v054334]
  rw [w436946, w351673 α l (m := j + 1) j.2, w351673 γ l j.2.le]
  simp only [w983811 w713276, w452358 w713276, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

omit [DecidableEq σ] in
theorem w000174 (h0 : 0 ≤ v489123 η) (h1 : v489123 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    v489398 η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η ≤
      w (α, l, j) * (n ^ 2 * ∑ q, (w q : ℝ)) := by
    intro α l j
    have part : ∑ j', (w (α, l, j') : ℝ) ≤ ∑ q, (w q : ℝ) :=
      (sum_map univ ⟨fun j' => (α, l, j'), fun _ _ h => by simpa using h⟩ fun q => (w q : ℝ)).ge.trans
        (sum_le_univ_sum_of_nonneg fun q => (w q).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part (sq_nonneg (n : ℝ))) (w _).2)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have hm : ((min (j : ℕ) j' + 1 : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) :=
      Nat.cast_le.2 ((Nat.succ_le_of_lt ((min_le_left _ _).trans_lt j.2)).trans (Nat.le_self_pow two_ne_zero n))
    push_cast at hm ⊢
    have hw : (0 : ℝ) ≤ w (α, l, j) * w (α, l, j') := by positivity
    have := mul_le_mul hm h1 h0 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  refine (sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => row α l j).trans_eq ?_
  simp only [← sum_mul, ← Fintype.sum_prod_type' (fun l j => (w (_, l, j) : ℝ)),
    ← Fintype.sum_prod_type' (fun α q => (w (α, q) : ℝ))]
  ring

theorem w248746 (l : Λ) (j : Fin n) : ∑ q, (v054334 α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := w958342 hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [v054334, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

omit [Fintype σ] in
theorem w607179 (w713276 : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : w004246 (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, v296260 n κ (fun j => a (α, j)) - v296260 n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), w946033 η Λ a =
      w946033 η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • v054334 α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := w970788 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, w349043 h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have w599225 : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [w946033, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [w983811 w713276, w599225, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [w452358 w713276, w599225, or_true, ite_true, h', add_mul]
  · simp [w867163 hα hγ, hα, hγ]

end w357961.w075803.w550942
