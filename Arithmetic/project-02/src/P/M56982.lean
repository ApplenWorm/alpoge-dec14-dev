import P.M72197

namespace w439130.w705092.v256363.w438592.w031371.w978593
open w439130.w705092.Order w439130.w705092.v256363

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma w100288 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (w649264 ε v l).2.Sublist l
  | _, [] => by simp [w649264]
  | v, i :: l => by
    unfold w649264
    split_ifs
    · exact (w100288 ε _ l).cons_cons i
    · exact (w100288 ε v l).cons i

private lemma w753337 (hN : v092584) (g : Order.v895175 d) : v035323 (w086941 g) ∧ v333374 (w086941 g) = g :=
  Classical.epsilon_spec (p := fun l => v035323 l ∧ v333374 l = g) (hN d g).exists

private lemma w190042 (hN : v092584) {g : Order.v895175 d} {l : List (Fin d)} (hl : v035323 l) (hw : v333374 l = g) :
    w086941 g = l :=
  (hN d g).unique (w753337 hN g) ⟨hl, hw⟩

private lemma w087489 {a b : Fin d} (h : a < b) : v791119 (some a) (some b) = 1 := by
  simp only [v791119]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma w494320 : ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → w694462 l + 1 = l.length
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [w694462]
  | a :: b :: t, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl (by simp)
    have ih := w494320 (b :: t) (List.Pairwise.of_cons hl) (by simp)
    simp only [w694462, List.length_cons] at ih ⊢
    rw [w087489 hab]
    push_cast at ih ⊢
    omega

private lemma w734858 (hN : v092584) (hW : w014962) {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V) :
    (w086941 (v809484 ε w (v394181 S))).Pairwise (· < ·) := by
  have hL : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hK := hL.sublist (w100288 ε w ((List.finRange (d + 2)).filter (· ∈ S)))
  have w450383 : v809484 ε w (v394181 S) = v333374 (w649264 ε w ((List.finRange (d + 2)).filter (· ∈ S))).2 :=
    ((hW d V ε w).1 _).2
  rw [w450383, w190042 hN (hK.imp fun h => ne_of_lt h).isChain rfl]
  exact hK

theorem w831293 (hN : v092584) (hB : v782116) (hW : w014962) (hBC : w808590)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (v : V) (N : ℕ) (w595136 : 0 < N) (h1 : v809484 ε v (v394181 S ^ N) = 1)
    (w159613 : ∀ j, 0 < j → j < N → v809484 ε v (v394181 S ^ j) ≠ 1) :
    ∑ j ∈ Finset.range N, ((w086941 (v809484 ε (v380217 ε v (v394181 S ^ j)) (v394181 S))).length : ℤ) = 2 * N - 2 := by
  have hmul : ∀ w g h, v809484 ε w (g * h) = v809484 ε w g * v809484 ε (v380217 ε w g) h :=
    fun w g h => (((hW d V ε w).2.2.2.2 g).1 h).2
  have w748523 : w086941 (1 : Order.v895175 (d + 2)) = [] := w190042 hN (by simp [v035323]) (by simp [v333374])
  have hlen : ∀ w, v809484 ε w (v394181 S) ≠ 1 →
      w077945 (v809484 ε w (v394181 S)) = ((w086941 (v809484 ε w (v394181 S))).length : ℤ) - 1 := by
    intro w hw
    have w713276 : w086941 (v809484 ε w (v394181 S)) ≠ [] := by
      intro h
      apply hw
      rw [← (w753337 hN (v809484 ε w (v394181 S))).2, h]
      simp [v333374]
    have := w494320 _ (w734858 hN hW ε S w) w713276
    show w694462 (w086941 _) = _
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · rw [zero_add, pow_one] at h1
    simp [(hW d V ε v).2.1, h1, w748523]
  · have hbc := (hBC d V ε S).1 v n (by
      intro j hj
      simp only [Set.mem_Icc] at hj
      exact w159613 j (by omega) (by omega))
    have hsplit : v809484 ε v (v394181 S ^ (n + 1 + 1)) =
        v809484 ε v (v394181 S ^ (n + 1)) * v809484 ε (v380217 ε v (v394181 S ^ (n + 1))) (v394181 S) := by
      rw [pow_succ]; exact hmul v _ _
    rw [hsplit] at h1
    have hinv := eq_inv_of_mul_eq_one_left h1
    have w713276 : v809484 ε (v380217 ε v (v394181 S ^ (n + 1))) (v394181 S) ≠ 1 := by
      intro h
      exact w159613 (n + 1) (by omega) (by omega) (by rw [hinv, h, inv_one])
    rw [hinv, (hB (d + 2)).2.2.1, hlen _ w713276] at hbc
    rw [Finset.sum_range_succ]
    push_cast
    linarith

end w439130.w705092.v256363.w438592.w031371.w978593
