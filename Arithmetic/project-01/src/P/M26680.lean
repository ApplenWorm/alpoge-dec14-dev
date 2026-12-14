import P.M90651

namespace w823596.X

open Polynomial

structure w560912 {R : Type} [CommRing R] (P : ℕ → Set R) (F : ℕ → ℕ) : Prop where
  mono : ∀ {a b}, a ≤ b → P a ⊆ P b
  le : ∀ n, n < F n
  int : ∀ {n} (a : ℤ), 1 ≤ n → a.natAbs ≤ n → (a : R) ∈ P n
  sum : ∀ {n} {κ : Type} (s : Finset κ) {f : κ → R}, s.card ≤ n + 2 → (∀ i ∈ s, f i ∈ P n) →
    ∑ i ∈ s, f i ∈ P (F n)
  prod : ∀ {n} {κ : Type} (s : Finset κ) {f : κ → R}, s.card ≤ n + 2 → (∀ i ∈ s, f i ∈ P n) →
    ∏ i ∈ s, f i ∈ P (F n)

def w704041 {R : Type} [CommRing R] (P : ℕ → Set R) (n : ℕ) : Set R[X] :=
  {g | g.natDegree ≤ n ∧ ∀ i, g.coeff i ∈ P n}

noncomputable def v132842 {R : Type} [CommRing R] (l : List R) : R[X] :=
  l.foldr (fun a p => C a + X * p) 0

variable {R : Type} [CommRing R] {P : ℕ → Set R} {F : ℕ → ℕ}

theorem w656912 {S : ℕ → ℕ} (hS : Computable S) :
    ∃ F, Computable F ∧ Monotone F ∧ ∀ n, n < F n ∧ S n ≤ F n := by
  refine ⟨fun n => ((List.range (n + 1)).map S).sum + (n + 1), by fun_prop,
    monotone_nat_of_le_succ fun n => ?_, fun n => ⟨by simp only; omega, ?_⟩⟩
  · rw [List.range_succ (n := n + 1), List.map_append, List.sum_append]
    omega
  · simp only
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem w560912.v558824 (h : w560912 P F) {G : ℕ → ℕ} (k : ∀ n, F n ≤ G n) : w560912 P G :=
  ⟨h.mono, fun n => (h.le n).trans_le (k n), h.int, fun s _ a b => h.mono (k _) (h.sum s a b),
    fun s _ a b => h.mono (k _) (h.prod s a b)⟩

theorem w501296 {S : ℕ → ℕ} (hS : Computable S) : ∃ F, Computable F ∧ Monotone F ∧
    ∀ (R : Type) [CommRing R] (P : ℕ → Set R), (∀ {a b}, a ≤ b → P a ⊆ P b) →
      (∀ {n} (a : ℤ), 1 ≤ n → a.natAbs ≤ n → (a : R) ∈ P n) →
      (∀ n a b, a ∈ P n → b ∈ P n → a + b ∈ P (S n) ∧ a * b ∈ P (S n)) → w560912 P F := by
  classical
  let G : ℕ → ℕ := fun m => S m + m
  have g1 : ∀ k m, m ≤ G^[k] m := fun k m => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (Nat.le_add_left _ _)
  have g2 : ∀ {k l} m, k ≤ l → G^[k] m ≤ G^[l] m := fun {k l} m e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' e
    rw [Function.iterate_add_apply]
    exact g1 _ _
  have c : Computable fun n => G^[n + 2] (n + 1) :=
    w686899.iterate (h := fun _ m => G m) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨F, f1, f2, w207706⟩ := w656912 c
  refine ⟨F, f1, f2, fun R _ P mono int h => ?_⟩
  have key : ∀ {n} {κ : Type} (s : Finset κ) {f : κ → R}, (∀ i ∈ s, f i ∈ P n) →
      ∑ i ∈ s, f i ∈ P (G^[s.card] (n + 1)) ∧ ∏ i ∈ s, f i ∈ P (G^[s.card] (n + 1)) := by
    intro n κ s f
    induction s using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨by simpa using int (n := n + 1) 0 (by omega) (by simp),
        by simpa using int (n := n + 1) 1 (by omega) (by simp)⟩
    | insert a s ha ih =>
      intro hf
      have fa := mono (n.le_succ.trans (g1 s.card _)) (hf a (Finset.mem_insert_self _ _))
      have ih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
        Function.iterate_succ_apply']
      exact ⟨mono (Nat.le_add_right _ _) (h _ _ _ fa ih.1).1,
        mono (Nat.le_add_right _ _) (h _ _ _ fa ih.2).2⟩
  refine w560912.v558824 (F := fun n => G^[n + 2] (n + 1)) ?_ fun n => (w207706 n).2
  exact ⟨mono, fun n => g1 _ _, int, fun s _ a b => mono (g2 _ a) (key s b).1,
    fun s _ a b => mono (g2 _ a) (key s b).2⟩

theorem w560912.up (h : w560912 P F) {n : ℕ} {a : R} (k : a ∈ P n) : a ∈ P (F n) := h.mono (h.le n).le k

theorem w560912.add (h : w560912 P F) {n : ℕ} {a b : R} (k : a ∈ P n) (l : b ∈ P n) : a + b ∈ P (F n) := by
  simpa using h.sum (Finset.univ : Finset Bool) (f := fun i => cond i a b) (by simp)
    fun i _ => by cases i <;> assumption

theorem w560912.mul (h : w560912 P F) {n : ℕ} {a b : R} (k : a ∈ P n) (l : b ∈ P n) : a * b ∈ P (F n) := by
  simpa using h.prod (Finset.univ : Finset Bool) (f := fun i => cond i a b) (by simp)
    fun i _ => by cases i <;> assumption

theorem w560912.pow (h : w560912 P F) {n m : ℕ} {a : R} (k : a ∈ P n) (l : m ≤ n) : a ^ m ∈ P (F n) := by
  simpa using h.prod (Finset.range m) (f := fun _ => a) (by simp; omega) fun _ _ => k

theorem w560912.v121055 (h : w560912 P F) {n : ℕ} {a b : R} (k : a ∈ P n) (l : b ∈ P n) :
    a - b ∈ P (F (F (F n))) := by
  have e : 1 ≤ F n := Nat.succ_le_of_lt (Nat.zero_le n |>.trans_lt (h.le n))
  have := h.add (h.up (h.up k)) (h.mul (h.int (-1) e (by simpa using e)) (h.up l))
  simpa [sub_eq_add_neg] using this

theorem w240879 (h : w560912 P F) {n : ℕ} (k : 1 ≤ n) {a : R} (l : a ∈ P n) : C a ∈ w704041 P n := by
  refine ⟨by simp, fun i => ?_⟩
  rw [coeff_C]
  split_ifs
  exacts [l, by simpa using h.int 0 k (by simp)]

theorem w484700 (c : Computable F) : ∃ G, Computable G ∧ Monotone G ∧
    ∀ (R : Type) [CommRing R] (P : ℕ → Set R), w560912 P F → w560912 (w704041 P) G := by
  obtain ⟨G, g1, g2, w731638⟩ := w501296 (S := fun n => F (F n + (2 * n + 1))) (by fun_prop)
  refine ⟨G, g1, g2, fun R _ P h => w731638 _ _ (fun k g hg => ⟨hg.1.trans k, fun i => h.mono k (hg.2 i)⟩)
    (fun a k l => by simpa using w240879 h k (h.int a k l)) fun n f g hf hg => ?_⟩
  have l : 2 * n + 1 ≤ F (F n + (2 * n + 1)) := (Nat.le_add_left _ _).trans (h.le _).le
  have d : (f * g).natDegree ≤ 2 * n := natDegree_mul_le.trans (by have := hf.1; have := hg.1; omega)
  refine ⟨⟨(natDegree_add_le_of_degree_le hf.1 hg.1).trans (by omega), fun i => ?_⟩,
    by omega, fun i => ?_⟩
  · rw [coeff_add]
    exact h.up (h.mono (Nat.le_add_right _ _) (h.add (hf.2 i) (hg.2 i)))
  · rcases le_or_gt i (2 * n) with c | c
    · rw [coeff_mul]
      exact h.sum _ (by simp; omega) fun x _ =>
        h.mono (Nat.le_add_right _ _) (h.mul (hf.2 _) (hg.2 _))
    · rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt c)]
      simpa using h.int (n := F (F n + (2 * n + 1))) 0 (by omega) (by simp)

theorem w560912.C (h : w560912 P F) {n : ℕ} (k : 1 ≤ n) {a : R} (l : a ∈ P n) :
    C a ∈ w704041 P n ∧ X ∈ w704041 P n := by
  refine ⟨w240879 h k l, natDegree_X_le.trans k, fun i => ?_⟩
  rw [coeff_X]
  split_ifs
  exacts [by simpa using h.int 1 k (by simpa using k), by simpa using h.int 0 k (by simp)]

theorem w560912.det (h : w560912 P F) (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ R)
    (hc : Fintype.card κ ≤ n) (hM : ∀ i j, M i j ∈ P n) : M.det ∈ P (F (F (F n) + n.factorial)) := by
  have e : 1 ≤ F n := Nat.succ_le_of_lt (Nat.zero_le n |>.trans_lt (h.le n))
  rw [Matrix.det_apply']
  refine h.sum _ (by
    rw [Finset.card_univ, Fintype.card_perm]
    have := Nat.factorial_le hc
    omega) fun σ _ => h.mono (Nat.le_add_right _ _) (h.mul (h.int _ e ?_)
      (h.prod _ (by rw [Finset.card_univ]; omega) fun i _ => hM _ _))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with c | c <;> rw [c] <;> simpa using e

theorem w560912.eval (h : w560912 P F) {n : ℕ} {g : R[X]} (k : g ∈ w704041 P n) {a : R} (l : a ∈ P n) :
    g.eval a ∈ P (F (F (F n))) := by
  rw [eval_eq_sum_range]
  have e := k.1
  refine h.sum _ ?_ fun i hi => h.mul (h.up (k.2 i)) (h.pow l ?_)
  · have := h.le n
    have := h.le (F n)
    rw [Finset.card_range]
    omega
  · have := Finset.mem_range.1 hi
    omega

theorem w898892 {n N : ℕ} (f : (P n).Finite) (k : (P n).ncard ≤ N) :
    (w704041 P n).Finite ∧ (w704041 P n).ncard ≤ N ^ (n + 1) := by
  have := f.to_subtype
  let φ : w704041 P n → Fin (n + 1) → P n := fun g i => ⟨g.1.coeff i, g.2.2 i⟩
  have i : Function.Injective φ := fun g g' e => Subtype.ext <| Polynomial.ext fun i => by
    rcases le_or_gt i n with c | c
    · exact congrArg Subtype.val (congrFun e ⟨i, Nat.lt_succ_of_le c⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (g.2.1.trans_lt c),
        coeff_eq_zero_of_natDegree_lt (g'.2.1.trans_lt c)]
  refine ⟨?_, ?_⟩
  · exact Set.finite_coe_iff.1 (Finite.of_injective φ i)
  · have := Nat.card_le_card_of_injective φ i
    rw [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_fin] at this
    exact this.trans (Nat.pow_le_pow_left k _)

theorem w944567 (l : List R) (i : ℕ) : (v132842 l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [v132842]
  | cons a l ih =>
    have e : v132842 (a :: l) = C a + X * v132842 l := rfl
    rw [e]
    cases i with
    | zero => simp
    | succ i => simp [coeff_X_mul, ih]

theorem w336342 {n : ℕ} {g : R[X]} (k : g.natDegree ≤ n) :
    ∃ l : List R, l.length = n + 1 ∧ v132842 l = g ∧ ∀ a ∈ l, ∃ i, a = g.coeff i := by
  refine ⟨(List.range (n + 1)).map g.coeff, by simp, Polynomial.ext fun i => ?_, fun a ha => ?_⟩
  · rw [w944567]
    rcases le_or_gt i n with c | c
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    · rw [List.getD_eq_default _ _ (by simp; omega), coeff_eq_zero_of_natDegree_lt (k.trans_lt c)]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨i, rfl⟩

end w823596.X
