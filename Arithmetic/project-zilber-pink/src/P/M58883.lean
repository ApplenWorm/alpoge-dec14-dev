import Mathlib
set_option autoImplicit false

noncomputable section
namespace w399838.v999912.w333915
open Polynomial Finset
variable {A B ι κ : Type} [CommRing A] [CommRing B] {U U' : Set A} {n m : ℕ} {a b c : A}

inductive w675108 (U : Set A) : ℕ → A → Prop
  | gen {n : ℕ} {a : A} : a ∈ U → w675108 U n a
  | one {n : ℕ} : w675108 U n 1
  | zero {n : ℕ} : w675108 U n 0
  | neg {n : ℕ} {a : A} : w675108 U n a → w675108 U n (-a)
  | add {n : ℕ} {a b : A} : w675108 U n a → w675108 U n b → w675108 U (n + 1) (a + b)
  | mul {n : ℕ} {a b : A} : w675108 U n a → w675108 U n b → w675108 U (n + 1) (a * b)

namespace w675108
theorem mono (h : w675108 U n a) (l : n ≤ m := by omega) : w675108 U m a := by
  induction h generalizing m with
  | gen h => exact gen h
  | one => exact one
  | zero => exact zero
  | neg _ h => exact neg (h l)
  | add _ _ h k => obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩; exact add (h (by omega)) (k (by omega))
  | mul _ _ h k => obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩; exact mul (h (by omega)) (k (by omega))
theorem map (φ : A →+* B) {W : Set B} (hφ : ∀ u ∈ U, w675108 W m (φ u)) (h : w675108 U n a) : w675108 W (m + n) (φ a) := by
  induction h with
  | gen h => exact (hφ _ h).mono
  | one => rw [map_one]; exact one
  | zero => rw [map_zero]; exact zero
  | neg _ h => rw [map_neg]; exact neg h
  | add _ _ h k => rw [map_add]; exact add h k
  | mul _ _ h k => rw [map_mul]; exact mul h k
theorem w460173 (φ : A →+* B) {W : Set B} (hφ : ∀ u ∈ U, φ u ∈ W) (h : w675108 U n a) : w675108 W n (φ a) :=
  (h.map φ (m := 0) fun u hu => gen (hφ u hu)).mono
theorem lift (φ : A →+* B) {W : Set B} (hφ : W ⊆ φ '' U) {b : B} (h : w675108 W n b) : ∃ a, w675108 U n a ∧ φ a = b := by
  induction h with
  | gen h => obtain ⟨a, k, e⟩ := hφ h; exact ⟨a, gen k, e⟩
  | one => exact ⟨1, one, map_one φ⟩
  | zero => exact ⟨0, zero, map_zero φ⟩
  | neg _ h => obtain ⟨a, h, rfl⟩ := h; exact ⟨-a, neg h, map_neg φ a⟩
  | add _ _ h k => obtain ⟨a, h, rfl⟩ := h; obtain ⟨b, k, rfl⟩ := k; exact ⟨a + b, add h k, map_add φ a b⟩
  | mul _ _ h k => obtain ⟨a, h, rfl⟩ := h; obtain ⟨b, k, rfl⟩ := k; exact ⟨a * b, mul h k, map_mul φ a b⟩
theorem v121055 (h : w675108 U n a) (k : w675108 U n b) : w675108 U (n + 1) (a - b) := sub_eq_add_neg a b ▸ h.add k.neg
theorem v078602 (s : Finset ι) {f : ι → A} (h : ∀ i ∈ s, w675108 U n (f i)) : w675108 U (n + s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s hi ih =>
    rw [sum_cons, card_cons]
    exact add ((h i (mem_cons_self ..)).mono (Nat.le_add_right _ _)) (ih fun j hj => h j (mem_cons_of_mem hj))
theorem v227210 (s : Finset ι) {f : ι → A} (h : ∀ i ∈ s, w675108 U n (f i)) : w675108 U (n + s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons i s hi ih =>
    rw [prod_cons, card_cons]
    exact mul ((h i (mem_cons_self ..)).mono (Nat.le_add_right _ _)) (ih fun j hj => h j (mem_cons_of_mem hj))
theorem pow (h : w675108 U n a) (k : ℕ) : w675108 U (n + k) (a ^ k) := by simpa using v227210 (range k) fun _ _ => h
theorem v284890 (k : ℕ) : w675108 U k (k : A) := by simpa using v078602 (U := U) (n := 0) (range k) fun _ _ => one
theorem int {z : ℤ} (h : |z| ≤ n) : w675108 U n (z : A) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [Int.cast_natCast]; exact (v284890 k).mono (by simpa using h)
  · rw [Int.cast_neg, Int.cast_natCast]; exact (v284890 k).neg.mono (by simpa using h)
end w675108

def w523471 (U : Set A) : Set A[X] := insert X (C '' U)
theorem w675108.v325187 {p : A[X]} (h : w675108 (w523471 U) n p) : p.natDegree ≤ 2 ^ n ∧ ∀ k, w675108 U (8 * 2 ^ n) (p.coeff k) := by
  induction h with
  | gen h =>
    obtain rfl | ⟨u, h, rfl⟩ := h
    · refine ⟨natDegree_X_le.trans Nat.one_le_two_pow, fun k => ?_⟩
      rw [coeff_X]; split_ifs; exacts [.one, .zero]
    · refine ⟨by simp, fun k => ?_⟩
      rw [coeff_C]; split_ifs; exacts [.gen h, .zero]
  | one => exact ⟨by simp, fun k => by rw [coeff_one]; split_ifs; exacts [.one, .zero]⟩
  | zero => exact ⟨by simp, fun k => .zero⟩
  | neg _ h => exact ⟨by simpa using h.1, fun k => by rw [coeff_neg]; exact (h.2 k).neg⟩
  | @add n _ _ _ _ h h' =>
    have := Nat.one_le_two_pow (n := n)
    exact ⟨(natDegree_add_le _ _).trans (max_le (by omega) (by omega)), fun k => by
      rw [coeff_add]; exact ((h.2 k).add (h'.2 k)).mono⟩
  | @mul n p q _ _ h h' =>
    have := Nat.one_le_two_pow (n := n)
    have d : (p * q).natDegree ≤ 2 ^ (n + 1) := natDegree_mul_le.trans (by omega)
    refine ⟨d, fun k => ?_⟩
    rcases lt_or_ge (2 ^ (n + 1)) k with l | l
    · rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt l)]; exact .zero
    · rw [coeff_mul]
      exact (w675108.v078602 _ fun x _ => (h.2 _).mul (h'.2 _)).mono (by rw [Nat.card_antidiagonal]; omega)
theorem w675108.w249014 {p : A[X]} (d : p.natDegree ≤ n) (h : ∀ k, w675108 U n (p.coeff k)) : w675108 (w523471 U) (2 * n + 2) p := by
  rw [p.as_sum_range_C_mul_X_pow]
  refine (w675108.v078602 (n := n + 1) _ fun k hk => .mul ((h k).w460173 C fun u hu => .inr ⟨u, hu, rfl⟩) ?_).mono (by rw [card_range]; omega)
  exact ((w675108.gen (n := 0) (.inl rfl)).pow k).mono (by have := mem_range.1 hk; omega)

theorem v040221 {p : A[X]} (hp : ∀ k, w675108 U n (p.coeff k)) (hb : p.eval b = 0) (L : ℕ) : ∀ m (q : A[X]), n ≤ m →
    (∀ k, p.natDegree + L ≤ k → q.coeff k = 0) → (∀ k, w675108 U m (q.coeff k)) → ∃ r : A[X], (∀ k, p.natDegree ≤ k → r.coeff k = 0) ∧
      (∀ k, w675108 U (m + 2 * L) (r.coeff k)) ∧ p.leadingCoeff ^ L * q.eval b = r.eval b := by
  induction L with
  | zero => exact fun m q _ h1 h2 => ⟨q, h1, h2, by simp⟩
  | succ L ih =>
    intro m q l h1 h2
    obtain ⟨r, a1, a2, a3⟩ := ih (m + 2) (C p.leadingCoeff * q - C (q.coeff (p.natDegree + L)) * (p * X ^ L)) (by omega)
      (fun k hk => by
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega)]
        rcases hk.eq_or_lt with rfl | hk
        · rw [Nat.add_sub_cancel, leadingCoeff, mul_comm, sub_self]
        · rw [h1 k (by omega), coeff_eq_zero_of_natDegree_lt (p := p) (by omega)]; simp)
      fun k => by
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
        refine (w675108.mul (hp _).mono (h2 k)).v121055 ((h2 _).mul ?_)
        split_ifs; exacts [(hp _).mono, .zero]
    exact ⟨r, a1, fun k => (a2 k).mono, by rw [← a3]; simp [hb]; ring⟩

def w851393 (U : Set A) (n : ℕ) (b : A) : Prop := ∃ p : A[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ k, w675108 U n (p.coeff k)) ∧ p.eval b = 0
theorem w851393.mono (h : w851393 U n b) (s : U ⊆ U') (l : n ≤ m) : w851393 U' m b :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun k => ((h.2.2.1 k).w460173 (RingHom.id A) s).mono, h.2.2.2⟩

theorem v847862 (n : ℕ) : 2 ^ 2 ^ (n + 4) ≤ ack 5 n + 3 := by
  have h1 : ack 3 (ack 3 (n + 1)) ≤ ack 5 n :=
    ((ack_mono_right 3 (ack_succ_right_le_ack_succ_left 3 n)).trans_eq (ack_succ_succ 3 n).symm).trans
      (ack_succ_right_le_ack_succ_left 4 n)
  have : 2 ^ (n + 1 + 3) - 3 + 3 = 2 ^ (n + 4) := Nat.sub_add_cancel (le_trans (by omega) Nat.lt_two_pow_self.le)
  rw [ack_three, ack_three, this] at h1
  omega
theorem w997937 (n : ℕ) : 8 * 2 ^ (n + 2 * (n * n + 1)) + 2 * (2 ^ (n + 2 * (n * n + 1)) + 1) + n * n * (n * n + 1 + 4) ≤
    (ack 5)^[2] n := by
  have h1 : 2 * n ≤ ack 5 n := le_trans (le_self_add.trans (ack_two n).ge) (ack_mono_left n (show 2 ≤ 5 by omega))
  have h2 := v847862 (2 * n)
  have h3 := ack_mono_right 5 h1
  have h4 : n < 2 ^ n := n.lt_two_pow_self
  have h5 : n + 2 * (n * n + 1) + 5 ≤ 2 ^ (2 * n + 4) := by rw [pow_add, mul_comm 2 n, pow_mul]; nlinarith
  have w911673 := Nat.pow_le_pow_right two_pos h5
  have h7 : n * n * (n * n + 1 + 4) ≤ 2 ^ (2 * (n * n + 1) + 1) := by
    generalize n * n = N
    have : N < 2 ^ N := N.lt_two_pow_self
    rw [show 2 * (N + 1) + 1 = N + N + 3 by ring, pow_add, pow_add]; nlinarith
  have w376869 := Nat.pow_le_pow_right two_pos (show 2 * (n * n + 1) + 1 ≤ n + 2 * (n * n + 1) + 1 by omega)
  have w004267 := Nat.one_le_two_pow (n := n + 2 * (n * n + 1))
  show _ ≤ ack 5 (ack 5 n)
  generalize n + 2 * (n * n + 1) = M at *
  rw [pow_add] at w911673
  omega
theorem w844177 (m n : ℕ) : (ack 5)^[m] n ≤ ack 6 (n + m) := by
  induction m with
  | zero => exact (lt_ack_right 6 n).le
  | succ m ih => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 5 ih

variable [IsDomain A]
theorem elim (S : ℕ) (t : Finset ι) : ∀ (s : Finset κ) (M : κ → ι → A) n, t.card < s.card → s.card ≤ S → (∀ k j, w675108 U n (M k j)) →
    ∃ c : κ → A, (∃ k ∈ s, c k ≠ 0) ∧ (∀ k, w675108 U (n + t.card * (S + 4)) (c k)) ∧ ∀ j ∈ t, ∑ k ∈ s, c k * M k j = 0 := by
  classical
  induction t using Finset.cons_induction with
  | empty => exact fun s M n h _ _ => ⟨1, (card_pos.1 h).imp fun k h => ⟨h, one_ne_zero⟩, fun _ => .one, by simp⟩
  | cons j t hj ih =>
    intro s M n h1 h2 h3
    rw [card_cons] at h1 ⊢
    rw [add_mul]
    by_cases h : ∀ k ∈ s, M k j = 0
    · obtain ⟨c, a1, a2, a3⟩ := ih s M n (by omega) h2 h3
      exact ⟨c, a1, fun k => (a2 k).mono, (forall_mem_cons _ _).2 ⟨sum_eq_zero fun k hk => by rw [h k hk, mul_zero], a3⟩⟩
    push Not at h
    obtain ⟨l, hl, h⟩ := h
    have e := card_erase_of_mem hl
    obtain ⟨c, ⟨k, a0, a1⟩, a2, a3⟩ := ih (s.erase l) (fun k i => M l j * M k i - M k j * M l i) (n + 2) (by omega) (by omega)
      fun k i => ((h3 _ _).mul (h3 _ _)).v121055 ((h3 _ _).mul (h3 _ _))
    refine ⟨fun k => if k = l then -∑ k ∈ s.erase l, c k * M k j else M l j * c k,
      ⟨k, mem_of_mem_erase a0, by beta_reduce; rw [if_neg (ne_of_mem_erase a0)]; exact mul_ne_zero h a1⟩, fun k => ?_, fun i hi => ?_⟩ <;> beta_reduce
    · split_ifs
      · exact (w675108.v078602 _ fun k _ => (a2 k).mul (h3 _ _).mono).neg.mono
      · exact (w675108.mul (h3 _ _).mono (a2 k)).mono
    · rw [← add_sum_erase _ _ hl, if_pos rfl, neg_mul, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
      refine (sum_congr rfl fun k hk => ?_).trans (?_ : ∑ k ∈ s.erase l, c k * (M l j * M k i - M k j * M l i) = 0)
      · rw [if_neg (ne_of_mem_erase hk)]; ring
      · obtain rfl | hi := mem_cons.1 hi
        exacts [sum_eq_zero fun k _ => by ring, a3 i hi]

omit [IsDomain A] in
theorem w692620 {r : A[X]} (h : ∀ k, n ≤ k → r.coeff k = 0) (b : A) : r.eval b = ∑ k ∈ range n, r.coeff k * b ^ k := by
  rw [eval_eq_sum, sum_def]
  exact sum_subset (fun k hk => mem_range.2 (not_le.1 fun l => mem_support_iff.1 hk (h k l))) fun k _ hk => by
    rw [notMem_support_iff.1 hk, zero_mul]

theorem w851393.v791119 (hb : w851393 U n b) (hc : w851393 (insert b U) n c) : w851393 U ((ack 5)^[2] n) c := by
  obtain ⟨p, p0, p1, p2, w042049⟩ := hb
  obtain ⟨q, q0, w087246, w105579, w358612⟩ := hc
  choose r r1 r2 w080042 using fun k => v040221 w105579 w358612 (n * n + 1) n (X ^ min k (n * n)) le_rfl
    (fun j hj => by rw [coeff_X_pow, if_neg (by omega)]) fun j => by rw [coeff_X_pow]; split_ifs; exacts [.one, .zero]
  choose s s1 s2 using fun k j => (r2 k j).lift (U := w523471 U) (evalRingHom b) (by
    rintro u (rfl | hu)
    exacts [⟨X, .inl rfl, eval_X⟩, ⟨C u, .inr ⟨u, hu, rfl⟩, eval_C⟩])
  choose t t1 t2 w823203 using fun k j => v040221 p2 w042049 (2 ^ (n + 2 * (n * n + 1)) + 1) _ (s k j)
    (by have := Nat.lt_two_pow_self (n := n + 2 * (n * n + 1)); omega)
    (fun i hi => coeff_eq_zero_of_natDegree_lt (by have := (s1 k j).v325187.1; omega)) (s1 k j).v325187.2
  obtain ⟨γ, ⟨k, a0, a1⟩, a2, a3⟩ := elim (n * n + 1) (range n ×ˢ range n) (range (n * n + 1)) (fun k x => (t k x.1).coeff x.2) _
    (by simp) (by simp) fun k x => t2 k x.1 x.2
  have cf : ∀ j, (∑ k ∈ range (n * n + 1), monomial k (γ k)).coeff j = if j ∈ range (n * n + 1) then γ j else 0 := fun j => by
    simp only [finset_sum_coeff, coeff_monomial, sum_ite_eq']
  have st := w997937 n
  refine ⟨∑ k ∈ range (n * n + 1), monomial k (γ k), fun e => a1 (by have := cf k; rwa [e, if_pos a0, coeff_zero, eq_comm] at this),
    natDegree_le_iff_coeff_eq_zero.2 fun j hj => by rw [cf, if_neg fun h => by have := mem_range.1 h; nlinarith [Nat.zero_le (n * n * (n * n)), Nat.zero_le (2 ^ (n + 2 * (n * n + 1)))]],
    fun j => ?_, ?_⟩
  · rw [cf]; split_ifs
    exacts [(a2 j).mono (by rwa [card_product, card_range]), .zero]
  · refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (pow_ne_zero (2 ^ (n + 2 * (n * n + 1)) + 1) (leadingCoeff_ne_zero.2 p0))
      (pow_ne_zero (n * n + 1) (leadingCoeff_ne_zero.2 q0)))
    rw [eval_finset_sum, mul_sum]
    refine (sum_congr rfl fun k hk => ?_).trans ((sum_comm (t := range n ×ˢ range n) (f := fun k x =>
      γ k * (t k x.1).coeff x.2 * (b ^ x.2 * c ^ x.1))).trans (sum_eq_zero fun x hx => by rw [← sum_mul, a3 x hx, zero_mul]))
    have e := w080042 k
    rw [min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hk)), eval_pow, eval_X, w692620 fun j hj => r1 k j (w087246.trans hj)] at e
    rw [eval_monomial, mul_left_comm, mul_assoc, e, mul_sum, mul_sum, sum_product]
    refine sum_congr rfl fun j _ => ?_
    rw [← s2, coe_evalRingHom, ← mul_assoc _ _ (c ^ j), w823203, w692620 fun i hi => t1 k j i (p1.trans hi), sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem w851393.w719260 (G : Finset A) : ∀ n, (∀ g ∈ G, w851393 U n g) → w851393 (U ∪ G) n c → w851393 U ((ack 5)^[2 * G.card] n) c := by
  induction G using Finset.cons_induction with
  | empty => exact fun n _ h => by simpa using h
  | cons g G hg ih =>
    intro n h1 h2
    rw [card_cons, mul_add, Function.iterate_add_apply]
    exact ih _ (fun g hg => (h1 g (mem_cons_of_mem hg)).mono subset_rfl ((lt_ack_right 5 n).trans (lt_ack_right 5 _)).le)
      (((h1 g (mem_cons_self ..)).mono Set.subset_union_left le_rfl).v791119 (by rwa [coe_cons, Set.union_insert] at h2))

section
open MvPolynomial
variable {σ : Type} {P : MvPolynomial σ ℤ}
theorem w675108.v115716 (h : w675108 (Set.range MvPolynomial.X) n P) : P.totalDegree ≤ 2 ^ n ∧ ∀ m, |P.coeff m| ≤ (2 ^ 2 ^ n : ℕ) := by
  classical
  suffices P.totalDegree ≤ 2 ^ n ∧ ∃ P' : MvPolynomial σ ℕ, MvPolynomial.eval 1 P' ≤ 2 ^ 2 ^ n ∧ ∀ m, |P.coeff m| ≤ P'.coeff m by
    obtain ⟨a, P', b, c⟩ := this
    refine ⟨a, fun m => (c m).trans (Nat.cast_le.2 (le_trans ?_ b))⟩
    by_cases hm : m ∈ P'.support
    · rw [MvPolynomial.eval_eq]
      simpa using single_le_sum (f := fun m => P'.coeff m) (fun _ _ => Nat.zero_le _) hm
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact Nat.zero_le _
  induction h with
  | gen h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨(totalDegree_X i).le.trans Nat.one_le_two_pow, .X i, by simpa using Nat.one_le_two_pow, fun m => by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]; split_ifs <;> simp⟩
  | one => exact ⟨by simp, 1, by simpa using Nat.one_le_two_pow, fun m => by
      rw [MvPolynomial.coeff_one, MvPolynomial.coeff_one]; split_ifs <;> simp⟩
  | zero => exact ⟨by simp, 0, by simp, by simp⟩
  | neg _ h => simpa using h
  | @add n _ _ _ _ h k =>
    obtain ⟨a, P, b, c⟩ := h
    obtain ⟨a', P', b', c'⟩ := k
    have := Nat.pow_le_pow_right two_pos (show 2 ^ n + 1 ≤ 2 ^ (n + 1) by have := Nat.one_le_two_pow (n := n); omega)
    refine ⟨(totalDegree_add _ _).trans (max_le (by omega) (by omega)), P + P', by rw [map_add]; omega, fun m => ?_⟩
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (c m) (c' m))
  | mul _ _ h k =>
    obtain ⟨a, P, b, c⟩ := h
    obtain ⟨a', P', b', c'⟩ := k
    refine ⟨(totalDegree_mul _ _).trans (by omega), P * P', by rw [map_mul, pow_succ, pow_mul, sq]; exact Nat.mul_le_mul b b',
      fun m => ?_⟩
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Nat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
      rw [abs_mul, Nat.cast_mul]; exact mul_le_mul (c _) (c' _) (abs_nonneg _) (Nat.cast_nonneg _))
theorem w675108.w846178 [Fintype σ] (d : P.totalDegree ≤ n) (h : ∀ m, |P.coeff m| ≤ n) (l : Fintype.card σ ≤ m) :
    w675108 (Set.range MvPolynomial.X) (n + m + 1 + (n + 1) ^ m) P := by
  classical
  have e : ∀ α ∈ P.support, ∀ i, α i ≤ n := fun α hα i => (monomial_le_degreeOf i hα).trans ((degreeOf_le_totalDegree P i).trans d)
  have c : P.support.card ≤ (n + 1) ^ m := by
    refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : σ => range (n + 1)) (fun α : σ →₀ ℕ => (α : σ → ℕ))
      (fun α hα => Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le (e α hα i))) DFunLike.coe_injective.injOn).trans ?_
    simpa using Nat.pow_le_pow_right n.succ_pos l
  rw [P.as_sum]
  refine (w675108.v078602 (n := n + m + 1) _ fun α hα => ?_).mono
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, eq_intCast]
  exact .mul (w675108.int (h α)).mono ((w675108.v227210 (n := n) _ fun i _ => ((w675108.gen (n := 0) (Set.mem_range_self i)).pow _).mono
    (by have := e α hα i; omega)).mono (by rw [card_univ]; omega))
end

end w399838.v999912.w333915
