import P.M72197

open w439130.w705092.Order

namespace w439130.w705092.v256363

private theorem w048324 {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) (h : v ∉ e) :
    v388146 e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [v388146, Sym2.lift_mk]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private theorem v828228 {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) : v388146 e (v388146 e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [v388146, Sym2.lift_mk]

private theorem w724431 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (v : V) (i : Fin d)
    (l : List (Fin d)) : (w649264 ε v (i :: l)).2.length =
      (if v ∈ ε i then 1 else 0) + (w649264 ε (v388146 (ε i) v) l).2.length := by
  by_cases h : v ∈ ε i
  · simp [w649264, h, Nat.add_comm]
  · simp [w649264, h, w048324 _ _ h]

private theorem w100288 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) :
    ∀ (l : List (Fin d)) (v : V), (w649264 ε v l).2.Sublist l
  | [], v => by simp [w649264]
  | i :: l, v => by
    by_cases h : v ∈ ε i
    · simp only [w649264, h, ite_true]
      exact (w100288 ε l _).cons_cons i
    · simp only [w649264, h, ite_false]
      exact (w100288 ε l v).cons i

private theorem w303970 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (A : Finset V) :
    ∀ l : List (Fin d), (∀ i ∈ l, ∀ v ∈ A, v388146 (ε i) v ∈ A) →
      ∑ v ∈ A, (w649264 ε v l).2.length = (l.map fun i => Finset.card {v ∈ A | v ∈ ε i}).sum
  | [], _ => by simp [w649264]
  | i :: l, hA => by
    have hl : ∀ j ∈ l, ∀ v ∈ A, v388146 (ε j) v ∈ A := fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hi : ∀ v ∈ A, v388146 (ε i) v ∈ A := hA i List.mem_cons_self
    have hsum : ∑ v ∈ A, (w649264 ε (v388146 (ε i) v) l).2.length = ∑ v ∈ A, (w649264 ε v l).2.length :=
      Finset.sum_nbij' (fun v => v388146 (ε i) v) (fun v => v388146 (ε i) v) hi hi
        (fun v _ => v828228 _ v) (fun v _ => v828228 _ v) (fun _ _ => rfl)
    simp only [w724431, Finset.sum_add_distrib, hsum, w303970 ε A l hl, List.map_cons,
      List.sum_cons, Finset.sum_boole, Nat.cast_id]

private theorem w044554 {V : Type} [DecidableEq V] (e : Sym2 V) (he : ¬e.IsDiag) (A : Finset V)
    (hA : ∀ v ∈ A, v388146 e v ∈ A) :
    Finset.card {v ∈ A | v ∈ e} = if ∃ v ∈ A, v ∈ e then 2 else 0 := by
  induction e using Sym2.ind with
  | h p q =>
    rw [Sym2.mk_isDiag_iff] at he
    have hp : p ∈ A → q ∈ A := fun h => by simpa [v388146, Sym2.lift_mk] using hA p h
    have hq : q ∈ A → p ∈ A := fun h => by simpa [v388146, Sym2.lift_mk] using hA q h
    split_ifs with h
    · obtain ⟨v, w573381, w806057⟩ := h
      have w840784 : p ∈ A := by
        rcases Sym2.mem_iff.1 w806057 with rfl | rfl
        · exact w573381
        · exact hq w573381
      have : ({v ∈ A | v ∈ s(p, q)} : Finset V) = {p, q} := by
        ext w
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨w840784, Or.inl rfl⟩
          · exact ⟨hp w840784, Or.inr rfl⟩
      rw [this, Finset.card_pair he]
    · simp only [not_exists, not_and] at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v w573381 => h v w573381

private theorem w864287 {d : ℕ} (normalForm : v092584) (l : List (Fin d)) (hl : v035323 l) : w086941 (v333374 l) = l := by
  have hex : ∃ l', v035323 l' ∧ v333374 l' = v333374 l := ⟨l, hl, rfl⟩
  have hspec := Classical.epsilon_spec hex
  exact (normalForm d (v333374 l)).unique hspec ⟨hl, rfl⟩

private theorem w276730 {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (((List.finRange n).filter (· ∈ S)).map f).sum = ∑ i ∈ S, f i := by
  have key : ∀ l : List (Fin n),
      ((l.filter (· ∈ S)).map f).sum = (l.map fun i => if i ∈ S then f i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : a ∈ S <;> simp [h, ih]
  rw [key, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]


private theorem w359639 (normalForm : v092584) {d : ℕ} (S : Finset (Fin d)) :
    w086941 (v394181 S) = (List.finRange d).filter (· ∈ S) :=
  w864287 normalForm _ ((((List.pairwise_lt_finRange _).filter _).imp ne_of_lt).isChain)

private theorem w915792 {d : ℕ} :
    ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → w694462 l = l.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [w694462]
  | a :: b :: l, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl List.mem_cons_self
    have w424931 : v791119 (some a) (some b) = 1 :=
      Int.sign_eq_one_of_pos (by have : (a : ℕ) < b := hab; omega)
    rw [w694462, w424931, w915792 (b :: l) hl.of_cons (List.cons_ne_nil _ _)]
    simp only [List.length_cons]
    push_cast
    ring

private theorem w798628 (normalForm : v092584) (branch : v782116) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (h : v809484 ε v (v394181 S) ≠ 1) :
    w077945 (v809484 ε v (v394181 S)) = ((w086941 (v809484 ε v (v394181 S))).length : ℤ) - 1 := by
  have w059894 : ((w649264 ε v ((List.finRange d).filter (· ∈ S))).2).Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange _).filter _).sublist (w100288 ε _ v)
  have w450383 : v809484 ε v (v394181 S) = v333374 (w649264 ε v ((List.finRange d).filter (· ∈ S))).2 := by
    rw [v809484, w359639 normalForm]
  have w713276 : (w649264 ε v ((List.finRange d).filter (· ∈ S))).2 ≠ [] := by
    intro h0
    exact h (by rw [w450383, h0]; rfl)
  rw [w450383, w864287 normalForm _ (w059894.imp ne_of_lt).isChain, (branch d).1 _ (w059894.imp ne_of_lt).isChain]
  exact w915792 _ w059894 w713276

private theorem w481939 {d : ℕ} (S : Finset (Fin d)) : v394181 S ∈ v121055 S := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem w328312 (w631696 : w014962) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (g : Order.v895175 (d + 2)) (v : V) (j : ℕ)
    (h : v809484 ε (v380217 ε v g) (g ^ j) = 1) : v809484 ε v (g ^ j) = 1 := by
  have hW := w631696 d V ε
  have hmul : ∀ u a b, v380217 ε u (a * b) = v380217 ε (v380217 ε u a) b ∧
      v809484 ε u (a * b) = v809484 ε u a * v809484 ε (v380217 ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  have w266882 : ∀ u, v380217 ε (v380217 ε u g) g⁻¹ = u := fun u => by
    rw [← (hmul u g g⁻¹).1, mul_inv_cancel, (hW u).2.1]
  have hfix : v380217 ε (v380217 ε v g) (g ^ j) = v380217 ε v g := by
    rw [← ((hW _).2.2.2.2 (g ^ j)).2.1, h, (hW _).2.1]
  have w890221 : v380217 ε (v380217 ε v (g ^ j)) g = v380217 ε v g := by
    rw [← (hmul v (g ^ j) g).1, ← pow_succ, pow_succ', (hmul v g (g ^ j)).1, hfix]
  have w573381 : v380217 ε v (g ^ j) = v := by
    rw [← w266882 (v380217 ε v (g ^ j)), w890221, w266882]
  have h1 : v809484 ε v (g ^ (j + 1)) = v809484 ε v g := by
    rw [pow_succ', (hmul v g (g ^ j)).2, h, mul_one]
  have h2 : v809484 ε v (g ^ (j + 1)) = v809484 ε v (g ^ j) * v809484 ε v g := by
    rw [pow_succ, (hmul v (g ^ j) g).2, w573381]
  exact mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)

private theorem w528224 (normalForm : v092584) (branch : v782116) (w631696 : w014962) (least : w533583)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (n : ℕ) : ∀ v : V, (∀ j ∈ Set.Icc 1 (n + 1), v809484 ε v (v394181 S ^ j) ≠ 1) →
      w077945 (v809484 ε v (v394181 S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
        ((w086941 (v809484 ε (v380217 ε v (v394181 S ^ j)) (v394181 S))).length : ℤ) - 2 * n - 1 := by
  have hW := w631696 d V ε
  have hmul : ∀ u a b, v380217 ε u (a * b) = v380217 ε (v380217 ε u a) b ∧
      v809484 ε u (a * b) = v809484 ε u a * v809484 ε (v380217 ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  induction n with
  | zero =>
    intro v w713276
    have h1 := w713276 1 ⟨le_rfl, le_rfl⟩
    rw [pow_one] at h1
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, (hW v).2.1, CharP.cast_eq_zero,
      mul_zero, sub_zero]
    exact w798628 normalForm branch ε S v h1
  | succ n ih =>
    intro v w713276
    set c := v394181 S with hc
    set w := v380217 ε v c with hw
    have hne' : ∀ j ∈ Set.Icc 1 (n + 1), v809484 ε w (c ^ j) ≠ 1 := fun j hj h0 =>
      w713276 j ⟨hj.1, by have := hj.2; omega⟩ (w328312 w631696 ε c v j h0)
    have hP : v809484 ε v (c ^ (n + 1 + 1)) = v809484 ε v c * v809484 ε w (c ^ (n + 1)) := by
      rw [pow_succ' c (n + 1), (hmul v c _).2]
    have hneq : v809484 ε v (c ^ (n + 1 + 1)) ≠ v809484 ε v c := by
      intro h
      rw [hP] at h
      exact w713276 (n + 1) ⟨by omega, by omega⟩
        (w328312 w631696 ε c v (n + 1) (mul_left_cancel (h.trans (mul_one _).symm)))
    have hl := least d V ε S v (c ^ (n + 1 + 1)) (Subgroup.pow_mem _ (w481939 S) _)
      (w713276 (n + 1 + 1) ⟨by omega, le_rfl⟩) hneq
    rw [w939607, hP, inv_mul_cancel_left] at hl
    have h1 := w713276 1 ⟨le_rfl, by omega⟩
    rw [pow_one] at h1
    have hbase := w798628 normalForm branch ε S v h1
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), ((w086941 (v809484 ε (v380217 ε v (c ^ j)) c)).length : ℤ) =
        ∑ j ∈ Finset.range (n + 1), ((w086941 (v809484 ε (v380217 ε w (c ^ j)) c)).length : ℤ) +
          ((w086941 (v809484 ε v c)).length : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero, (hW v).2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', (hmul v c _).1]
    rw [hP, hsum]
    have := ih w hne'
    push_cast
    linarith

private theorem w441599 (normalForm : v092584) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (hε : ∀ i, ¬(ε i).IsDiag) (A : Finset V)
    (hA : ∀ i ∈ S, ∀ v ∈ A, v388146 (ε i) v ∈ A) :
    ∑ v ∈ A, (w086941 (v809484 ε v (v394181 S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i} := by
  set L := (List.finRange (d + 2)).filter (· ∈ S) with hL
  have w410784 : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have w303290 : w086941 (v394181 S) = L := w864287 normalForm L (w410784.imp ne_of_lt).isChain
  have w581550 : ∀ v, w086941 (v809484 ε v (v394181 S)) = (w649264 ε v L).2 := fun v => by
    rw [v809484, w303290]
    exact w864287 normalForm _ (((w410784.sublist (w100288 ε L v)).imp ne_of_lt).isChain)
  have w748681 : ∀ i ∈ L, ∀ v ∈ A, v388146 (ε i) v ∈ A := fun i hi => hA i (by simpa [hL] using hi)
  simp only [w581550]
  rw [w303970 ε A L w748681, hL, w276730,
    Finset.sum_congr rfl fun i _ => w044554 (ε i) (hε i) A (hA i ‹_›)]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem w724337 : w361265 := by
  intro normalForm branch w631696 least d V _ _ ε S
  exact ⟨fun v n w713276 => w528224 normalForm branch w631696 least ε S n v w713276,
    fun hε A hA => w441599 normalForm ε S hε A hA⟩

end w439130.w705092.v256363
