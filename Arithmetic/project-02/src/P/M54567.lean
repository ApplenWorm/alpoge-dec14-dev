import Mathlib

noncomputable section

open PowerSeries Finset

namespace w439130.w705092.w541206.v228379.w398069

variable {R : Type} [CommRing R]

private def w895107 (n : ℕ) (p q : PowerSeries R) : Prop := ∀ i < n, coeff i p = coeff i q

private theorem w895107.mono {n m : ℕ} {p q : PowerSeries R} (h : w895107 n p q) (hm : m ≤ n) :
    w895107 m p q := fun i hi => h i (by omega)

private theorem w895107.trans {n : ℕ} {p q u : PowerSeries R} (h : w895107 n p q) (h' : w895107 n q u) :
    w895107 n p u := fun i hi => (h i hi).trans (h' i hi)

private theorem w895107.add {n : ℕ} {p p' q q' : PowerSeries R} (hp : w895107 n p p') (hq : w895107 n q q') :
    w895107 n (p + q) (p' + q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem w895107.v121055 {n : ℕ} {p p' q q' : PowerSeries R} (hp : w895107 n p p') (hq : w895107 n q q') :
    w895107 n (p - q) (p' - q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem w895107.mul {n : ℕ} {p p' q q' : PowerSeries R} (hp : w895107 n p p') (hq : w895107 n q q') :
    w895107 n (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem w895107.pow {n : ℕ} {p p' : PowerSeries R} (hp : w895107 n p p') (k : ℕ) :
    w895107 n (p ^ k) (p' ^ k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

private theorem w895107.v078602 {n : ℕ} {ι : Type} (L : Finset ι) {p p' : ι → PowerSeries R}
    (h : ∀ i ∈ L, w895107 n (p i) (p' i)) : w895107 n (∑ i ∈ L, p i) (∑ i ∈ L, p' i) := fun k hk => by
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i hi => h i hi k hk

private theorem w895107.v036191 {n : ℕ} {p p' q q' : PowerSeries R} (hp0 : constantCoeff p = 0)
    (w595742 : constantCoeff p' = 0) (w190203 : constantCoeff q = 0) (w363424 : constantCoeff q' = 0) (hp : w895107 n p p')
    (hq : w895107 n q q') : w895107 (n + 1) (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hp0, w595742, zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, w190203, w363424, mul_zero, mul_zero]
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem w895107.v957142 {n e : ℕ} (he : 1 ≤ e) {p p' : PowerSeries R} (hp : w895107 n p p') :
    w895107 (n + 1) (X ^ e * p) (X ^ e * p') := fun i hi => by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with h
  · exact hp _ (by omega)
  · rfl

theorem w735023 (Ψ : PowerSeries R → PowerSeries R)
    (h0 : ∀ p, constantCoeff p = 0 → constantCoeff (Ψ p) = 0)
    (h : ∀ (n : ℕ) (p q : PowerSeries R), constantCoeff p = 0 → constantCoeff q = 0 →
      (∀ i < n, coeff i p = coeff i q) → ∀ i < n + 1, coeff i (Ψ p) = coeff i (Ψ q)) :
    ∃! p, constantCoeff p = 0 ∧ Ψ p = p := by
  set u : ℕ → PowerSeries R := fun k => Ψ^[k] 0 with hu
  have hsucc : ∀ k, u (k + 1) = Ψ (u k) := fun k => Function.iterate_succ_apply' Ψ k 0
  have hu0 : ∀ k, constantCoeff (u k) = 0 := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih => rw [hsucc]; exact h0 _ ih
  have w424931 : ∀ k, w895107 k (u (k + 1)) (u k) := by
    intro k
    induction k with
    | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      have := h k _ _ (hu0 (k + 1)) (hu0 k) ih
      intro i hi
      rw [hsucc (k + 1), this i hi, ← hsucc k]
  have w362117 : ∀ k m, k ≤ m → w895107 k (u m) (u k) := by
    intro k m w815056
    induction m, w815056 using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m w815056 ih => exact ((w424931 m).mono w815056).trans ih
  set p := PowerSeries.mk fun i => coeff i (u (i + 1)) with hp
  have hpu : ∀ n, w895107 n p (u n) := by
    intro n i hi
    rw [hp, coeff_mk]
    exact (w362117 (i + 1) n hi i (Nat.lt_succ_self i)).symm
  have hp0 : constantCoeff p = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact hu0 1
  refine ⟨p, ⟨hp0, ?_⟩, ?_⟩
  · ext i
    rw [h i p (u i) hp0 (hu0 i) (hpu i) i (Nat.lt_succ_self i), ← hsucc, hp, coeff_mk]
  · rintro q ⟨w190203, hq⟩
    have w763468 : ∀ n, w895107 n q p := by
      intro n
      induction n with
      | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
      | succ n ih =>
        have := h n q p w190203 hp0 ih
        intro i hi
        have hpf : Ψ p = p := by
          ext j
          rw [h j p (u j) hp0 (hu0 j) (hpu j) j (Nat.lt_succ_self j), ← hsucc, hp, coeff_mk]
        rw [← hq, ← hpf]
        exact this i hi
    ext i
    exact w763468 (i + 1) i (Nat.lt_succ_self i)

def w895901 (a b : ℕ) (t : R) (Y : PowerSeries R) {ι : Type} (L : Finset ι) (c : ι → R) (e f g : ι → ℕ)
    (P : PowerSeries R) : PowerSeries R :=
  C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
    ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)

private theorem w009961 {P : PowerSeries R} (hP : constantCoeff P = 0) (a : ℕ) :
    constantCoeff (∑ j ∈ range a, ((1 + P) ^ j - 1)) = 0 := by
  simp [hP]

theorem w462435 (a b : ℕ) (t : R) {Y : PowerSeries R} (hY : constantCoeff Y = 1) {ι : Type}
    (L : Finset ι) (c : ι → R) (e f g : ι → ℕ) (he : ∀ i ∈ L, 1 ≤ e i) :
    ∃! P, constantCoeff P = 0 ∧ w895901 a b t Y L c e f g P = P := by
  have w220495 : ∀ (P : PowerSeries R), ∀ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i =
      X ^ e i * (C (c i) * Y ^ f i * (1 + P) ^ g i) := fun _ _ _ => by ring
  apply w735023
  · intro P hP
    have hsum : constantCoeff (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = 0 := by
      rw [sum_congr rfl (w220495 P), map_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [map_mul, map_pow, constantCoeff_X, zero_pow (by have := he i hi; omega), zero_mul]
    simp only [w895901, map_mul, map_sub, hsum, map_pow, hY, hP, w009961 hP]
    simp
  · intro n P Q hP hQ hPQ
    have hPQ' : w895107 n P Q := hPQ
    have h1 : w895107 n (1 + P) (1 + Q) := w895107.add (fun _ _ => rfl) hPQ'
    have hT : w895107 n (∑ j ∈ range a, ((1 + P) ^ j - 1)) (∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      w895107.v078602 _ fun j _ => (h1.pow j).v121055 fun _ _ => rfl
    have w137697 : w895107 (n + 1) (P * ∑ j ∈ range a, ((1 + P) ^ j - 1)) (Q * ∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      w895107.v036191 hP hQ (w009961 hP a) (w009961 hQ a) hPQ' hT
    have hsum : w895107 (n + 1) (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)
        (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + Q) ^ g i) := by
      rw [sum_congr rfl (w220495 P), sum_congr rfl (w220495 Q)]
      exact w895107.v078602 _ fun i hi =>
        w895107.v957142 (he i hi) (w895107.mul (fun _ _ => rfl) (h1.pow _))
    have w264725 : w895107 (n + 1) (w895901 a b t Y L c e f g P) (w895901 a b t Y L c e f g Q) :=
      w895107.mul (fun _ _ => rfl) (w895107.v121055 (w895107.v121055 (fun _ _ => rfl) w137697) hsum)
    exact w264725

end w439130.w705092.w541206.v228379.w398069
