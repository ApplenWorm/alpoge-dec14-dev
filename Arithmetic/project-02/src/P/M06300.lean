import P.M72197
import P.M39133

open Function

namespace w439130.w705092.v256363.w438592.w031371.w032952
open w439130.w705092.v256363 w439130.w705092.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem w100288 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (w649264 ε v l).2.Sublist l
  | _, [] => by simp [w649264]
  | v, i :: l => by
    by_cases h : v ∈ ε i
    · simp only [w649264, h, ↓reduceIte]
      exact (w100288 ε _ l).cons_cons i
    · simp only [w649264, h, ↓reduceIte]
      exact (w100288 ε v l).cons i

private theorem w864287 (hN : v092584) (k : List (Fin d)) (hk : v035323 k) : w086941 (v333374 k) = k := by
  obtain ⟨l, _, hu⟩ := hN d (v333374 k)
  have hs : v035323 (w086941 (v333374 k)) ∧ v333374 (w086941 (v333374 k)) = v333374 k :=
    Classical.epsilon_spec (p := fun l => v035323 l ∧ v333374 l = v333374 k) ⟨k, hk, rfl⟩
  exact (hu _ hs).trans (hu k ⟨hk, rfl⟩).symm

private theorem w422547 : ∀ k : List (Fin d), k.Pairwise (· < ·) → k ≠ [] → w694462 k = k.length - 1
  | [], _, h => (h rfl).elim
  | [a], _, _ => by simp [w694462]
  | a :: b :: l, hk, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hk (by simp)
    have ih := w422547 (b :: l) hk.of_cons (by simp)
    have hlt : (a : ℕ) < b := hab
    rw [w694462, ih]
    simp only [v791119, List.length_cons]
    rw [Int.sign_eq_one_of_pos (by omega)]
    push_cast
    ring

private theorem pass [Fintype V] (hN : v092584) (hB : v782116) (hW : w014962) (ε : Fin (d + 2) → Sym2 V)
    (S : Finset (Fin (d + 2))) (w : V) : ∃ k : List (Fin (d + 2)), v809484 ε w (v394181 S) = v333374 k ∧
      w086941 (v809484 ε w (v394181 S)) = k ∧ (k ≠ [] → w077945 (v809484 ε w (v394181 S)) = k.length - 1) := by
  set w763331 := (List.finRange (d + 2)).filter (· ∈ S)
  have hc : v394181 S = v333374 w763331 := rfl
  refine ⟨(w649264 ε w w763331).2, ?_⟩
  have w450383 : v809484 ε w (v394181 S) = v333374 (w649264 ε w w763331).2 := by rw [hc]; exact ((hW d V ε w).1 w763331).2
  have w683248 : ((w649264 ε w w763331).2).Pairwise (· < ·) :=
    (((List.pairwise_lt_finRange (d + 2)).filter _)).sublist (w100288 ε w w763331)
  have w418967 : v035323 (w649264 ε w w763331).2 := w683248.isChain.imp (fun _ _ h => ne_of_lt h)
  refine ⟨w450383, by rw [w450383, w864287 hN _ w418967], fun w713276 => ?_⟩
  rw [w450383, (hB (d + 2)).1 _ w418967, w422547 _ w683248 w713276]

theorem w444542 (hN : v092584) (hB : v782116) (hW : w014962) (hC : w808590)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (w573381 : v556251 ε S v) :
    ∑ j ∈ Finset.range (minimalPeriod (fun w => v380217 ε w (v394181 S)) v),
        ((w086941 (v809484 ε ((fun w => v380217 ε w (v394181 S))^[j] v) (v394181 S))).length : ℤ) =
      2 * (minimalPeriod (fun w => v380217 ε w (v394181 S)) v : ℤ) - 2 := by
  classical
  set c := v394181 S with hc
  set f : V → V := fun w => v380217 ε w c with hf
  have W := hW d V ε
  have w462571 : ∀ j v, v380217 ε v (c ^ j) = f^[j] v := by
    intro j
    induction j with
    | zero => intro v; simp [(W v).2.1]
    | succ j ih =>
      intro v
      rw [pow_succ, (((W v).2.2.2.2 _).1 c).1, ih, iterate_succ_apply']
  set len : V → ℤ := fun w => ((w086941 (v809484 ε w c)).length : ℤ) with hlen
  change ∑ j ∈ Finset.range (minimalPeriod f v), len (f^[j] v) = 2 * (minimalPeriod f v : ℤ) - 2
  have hm := Nat.find_spec w573381
  set m := Nat.find w573381 with w358442
  have w159613 : ∀ j, 0 < j → j < m → v809484 ε v (c ^ j) ≠ 1 := fun j hj hjm h =>
    Nat.find_min w573381 hjm ⟨hj, h⟩
  have hsum : ∑ j ∈ Finset.range m, len (f^[j] v) = 2 * (m : ℤ) - 2 := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rcases n with _ | n
    ·
      have h1 : v809484 ε v c = 1 := by simpa [hn] using hm.2
      obtain ⟨k, hk, w581550, -⟩ := pass hN hB hW ε S v
      have w532320 : k = [] := by
        rw [← w581550, h1, show (1 : Order.v895175 (d + 2)) = v333374 [] from rfl, w864287 hN [] List.isChain_nil]
      rw [hn]
      simp only [zero_add, Finset.sum_range_one, iterate_zero_apply, Nat.cast_one]
      show ((w086941 (v809484 ε v (v394181 S))).length : ℤ) = 2 * 1 - 2
      rw [w581550, w532320]
      simp
    · have hbc := (hC d V ε S).1 v n (fun j hj => w159613 j (by simp at hj; omega) (by simp at hj; omega))
      set u := f^[n + 1] v with hu
      have hmul : v809484 ε v (c ^ (n + 1)) * v809484 ε u c = 1 := by
        rw [hu, ← w462571, ← (((W v).2.2.2.2 _).1 c).2, ← pow_succ, ← hn]
        exact hm.2
      have hinv : v809484 ε v (c ^ (n + 1)) = (v809484 ε u c)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      obtain ⟨k, hk, w581550, hw⟩ := pass hN hB hW ε S u
      have w895601 : k ≠ [] := by
        rintro rfl
        apply w159613 (n + 1) (by omega) (by omega)
        rw [hinv]
        show (v809484 ε u (v394181 S))⁻¹ = 1
        rw [hk]
        simp [v333374]
      rw [hinv, (hB (d + 2)).2.2.1, ← hc, hw w895601] at hbc
      have hsum' : ∑ j ∈ Finset.range (n + 1), ((w086941 (v809484 ε (v380217 ε v (v394181 S ^ j)) (v394181 S))).length : ℤ) =
          ∑ j ∈ Finset.range (n + 1), len (f^[j] v) :=
        Finset.sum_congr rfl fun j _ => by rw [← hc, w462571]
      rw [hsum'] at hbc
      have hlu : len u = k.length := by
        show ((w086941 (v809484 ε u (v394181 S))).length : ℤ) = k.length
        rw [w581550]
      rw [hn, Finset.sum_range_succ, ← hu, hlu]
      push_cast
      linarith
  have hper : IsPeriodicPt f m v := by
    show f^[m] v = v
    rw [← w462571, ← ((W v).2.2.2.2 _).2.1, hm.2, (W v).2.1]
  set p := minimalPeriod f v with w218842
  have hp : 0 < p := hper.minimalPeriod_pos hm.1
  obtain ⟨q, hq⟩ := hper.minimalPeriod_dvd
  have hrep : ∀ r, ∑ j ∈ Finset.range (p * r), len (f^[j] v) = r * ∑ j ∈ Finset.range p, len (f^[j] v) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hpr : f^[p * r] v = v := (isPeriodicPt_minimalPeriod f v).mul_const r
      have : ∀ x ∈ Finset.range p, len (f^[p * r + x] v) = len (f^[x] v) := fun x _ => by
        rw [add_comm, iterate_add_apply, hpr]
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hqm := hrep q
  rw [← hq, hsum] at hqm
  set L := ∑ j ∈ Finset.range p, len (f^[j] v)
  have w190203 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  have w125084 : (m : ℤ) = p * q := by rw [hq]; push_cast; ring
  rcases Nat.lt_or_ge q 2 with w094685 | w423175
  · have : q = 1 := by omega
    subst this
    rw [w125084] at hqm
    push_cast at hqm
    linarith
  · exfalso
    have w801041 : (2 : ℤ) ≤ q := by exact_mod_cast w423175
    have w137697 : (q : ℤ) * (2 * p - L) = 2 := by rw [w125084] at hqm; linarith
    have hx : 0 < 2 * (p : ℤ) - L := by
      by_contra hx
      push Not at hx
      nlinarith
    have w221290 : q = 2 := by
      have : (q : ℤ) ≤ 2 := by nlinarith
      omega
    subst w221290
    set g := v809484 ε v (c ^ p) with hg
    have hg1 : g ≠ 1 := w159613 p hp (by omega)
    have w519863 : v380217 ε v g = v := by
      rw [hg, ((W v).2.2.2.2 _).2.1, w462571]
      exact isPeriodicPt_minimalPeriod f v
    have hgg : g * g = 1 := by
      have h2 := hm.2
      rw [hq, pow_mul, pow_two, (((W v).2.2.2.2 _).1 _).2, w462571, isPeriodicPt_minimalPeriod f v] at h2
      exact h2
    exact w802297.w647110 hN hW ε hε v g (((W v).2.2.2.2 _).2.2.1) w519863 hg1 hgg

end w439130.w705092.v256363.w438592.w031371.w032952
