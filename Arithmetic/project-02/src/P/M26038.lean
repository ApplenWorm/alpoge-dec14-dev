import P.M94889
import P.M56982
import P.M06300

open Function

namespace w439130.w705092.w494574.w459383
open w439130.w705092.Order w439130.w705092.v256363

private lemma w328312 (hW : w014962) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.v895175 (d + 2)) (h1 : v809484 ε v x = 1) (w573381 : v380217 ε v x = v) :
    ∀ n : ℕ, v809484 ε v (x ^ n) = 1 ∧ v380217 ε v (x ^ n) = v
  | 0 => by simp [(hW d V ε v).2.1, (hW d V ε v).2.2.1]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := w328312 hW ε v x h1 w573381 n
    have hm := ((hW d V ε v).2.2.2.2 (x ^ n)).1 x
    rw [pow_succ, hm.1, hm.2, ih1, ih2, w573381, h1, mul_one]
    exact ⟨rfl, rfl⟩

private lemma w836357 (hW : w014962) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.v895175 (d + 2)) (h1 : v809484 ε v x = 1) (w573381 : v380217 ε v x = v)
    (n : ℤ) : v809484 ε v (x ^ n) = 1 ∧ v380217 ε v (x ^ n) = v := by
  have hm := ((hW d V ε v).2.2.2.2 x).1 x⁻¹
  rw [mul_inv_cancel, w573381] at hm
  have hd : v380217 ε v x⁻¹ = v := hm.1.symm.trans (hW d V ε v).2.1
  have hi : v809484 ε v x⁻¹ = 1 := by
    have := hm.2.symm.trans (hW d V ε v).2.2.1
    rwa [h1, one_mul] at this
  cases n with
  | ofNat n => simpa using w328312 hW ε v x h1 w573381 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact w328312 hW ε v x⁻¹ hi hd (n + 1)

private lemma w957038 (hW : w014962) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) :
    ∀ n : ℕ, v380217 ε v (v394181 S ^ n) = (fun w => v380217 ε w (v394181 S))^[n] v
  | 0 => by simp [(hW d V ε v).2.1]
  | n + 1 => by
    rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 _).1, w957038 hW ε S v n, iterate_succ_apply']

private lemma w189021 {a : ℕ → ℤ} {p : ℕ} (ha : ∀ j, a (p + j) = a j) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (p * k), a j = k * ∑ j ∈ Finset.range p, a j
  | 0 => by simp
  | k + 1 => by
    have hper : ∀ j, a (p * k + j) = a j := by
      intro j
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, add_comm (p * k) p, add_assoc, ha, ih]
    rw [mul_add, mul_one, Finset.sum_range_add, w189021 ha k]
    simp only [hper]
    push_cast
    ring

private lemma w312141 (hN : v092584) (hB : v782116) (hW : w014962) (hBC : w808590)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (w573381 : v556251 ε S v) :
    0 < minimalPeriod (fun w => v380217 ε w (v394181 S)) v ∧
      v809484 ε v (v394181 S ^ minimalPeriod (fun w => v380217 ε w (v394181 S)) v) = 1 := by
  classical
  set f := fun w => v380217 ε w (v394181 S)
  set p := minimalPeriod f v
  have hex : ∃ n : ℕ, 0 < n ∧ v809484 ε v (v394181 S ^ n) = 1 := w573381
  set N := Nat.find hex
  obtain ⟨w595136, hN1⟩ : 0 < N ∧ v809484 ε v (v394181 S ^ N) = 1 := Nat.find_spec hex
  have w159613 : ∀ j, 0 < j → j < N → v809484 ε v (v394181 S ^ j) ≠ 1 :=
    fun j hj w525050 h => Nat.find_min hex w525050 ⟨hj, h⟩
  have hsum := w439130.w705092.v256363.w438592.w031371.w978593.w831293 hN hB hW hBC ε S v N w595136 hN1 w159613
  have hper := w439130.w705092.v256363.w438592.w031371.w032952.w444542 hN hB hW hBC ε hε S v w573381
  have w398862 : f^[N] v = v := by
    rw [← w957038 hW ε S v N, ← (hW d V ε v).2.2.2.2 _ |>.2.1, hN1, (hW d V ε v).2.1]
  have w237598 : p ∣ N := IsPeriodicPt.minimalPeriod_dvd w398862
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts ⟨N, w595136, w398862⟩
  obtain ⟨k, hk⟩ := w237598
  have w710571 : IsPeriodicPt f p v := isPeriodicPt_minimalPeriod f v
  set a : ℕ → ℤ := fun j => ((w086941 (v809484 ε (f^[j] v) (v394181 S))).length : ℤ) with ha
  have w587143 : ∀ j, a (p + j) = a j := by
    intro j
    simp only [ha]
    rw [Nat.add_comm p j, iterate_add_apply, w710571.eq]
  have hsum' : ∑ j ∈ Finset.range N, a j = 2 * N - 2 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, w957038 hW ε S v j]
    rfl
  rw [hk, w189021 w587143 k] at hsum'
  change ∑ j ∈ Finset.range p, a j = 2 * (p : ℤ) - 2 at hper
  rw [hper] at hsum'
  have w578897 : (k : ℤ) = 1 := by push_cast at hsum'; nlinarith
  have : N = p := by rw [hk]; simp [show k = 1 by exact_mod_cast w578897]
  rw [← this]
  exact ⟨w595136, hN1⟩

theorem w835145 : w931428 := by
  intro hw d V _ _ ε S v hε w573381 g hg w519863
  have hW := hw.w631696
  have hL := fun z => hW d V ε z
  set f := fun w => v380217 ε w (v394181 S)
  set p := minimalPeriod f v
  have hoff : ¬w932892 ε S v g := fun h => ((hw.chain d V ε S v).2 g hg h).1 w573381
  simp only [w932892, not_forall, not_not] at hoff
  obtain ⟨n, hn⟩ := hoff
  have hdn : v380217 ε v (v394181 S ^ n) = v := by
    rw [← (hL v).2.2.2.2 _ |>.2.1, ← hn, (hL v).2.2.2.2 _ |>.2.1, w519863]
  obtain ⟨hp0, hP⟩ := w312141 hw.normalForm hw.branch hW hw.w166049 ε hε S v w573381
  have w513159 : v380217 ε v (v394181 S ^ p) = v := by
    rw [w957038 hW ε S v p]
    exact (isPeriodicPt_minimalPeriod f v).eq
  obtain ⟨w094685, w146431⟩ := w836357 hW ε v _ hP w513159 (n / p)
  have hr0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hsplit : v394181 S ^ n = (v394181 S ^ p) ^ (n / p) * v394181 S ^ (n % (p : ℤ)).toNat := by
    rw [← zpow_natCast (v394181 S) p, ← zpow_mul, ← zpow_natCast (v394181 S) (n % (p : ℤ)).toNat,
      Int.toNat_of_nonneg hr0, ← zpow_add, Int.mul_ediv_add_emod]
  set r := (n % (p : ℤ)).toNat
  have hm := ((hL v).2.2.2.2 ((v394181 S ^ p) ^ (n / p))).1 (v394181 S ^ r)
  rw [← hsplit, w146431, w094685, one_mul] at hm
  have hrp : r < p := by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast hp0)
    omega
  have hfr : IsPeriodicPt f r v := by
    change f^[r] v = v
    rw [← w957038 hW ε S v r, ← hm.1, hdn]
  have hr' : r = 0 := hfr.eq_zero_of_lt_minimalPeriod hrp
  rw [hn, hm.2, hr', pow_zero, (hL v).2.2.1]

end w439130.w705092.w494574.w459383
