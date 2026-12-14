module
public import P.M37810
public import P.M70918

@[expose] public section

namespace w387988

open PowerSeries w387988.v901288

variable {K : Type} [Field K]

private noncomputable def w203341 (j₀ : K) (ψ : K⟦X⟧) : MvPolynomial (Fin 2) K →ₐ[K] K⟦X⟧ :=
  MvPolynomial.aeval ![C j₀ + X, C j₀ + ψ]

private theorem w906438 (j₀ : K) (ψ : K⟦X⟧) :
    w203341 j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by
  simp [w203341]

private theorem w439463 (j₀ : K) (ψ : K⟦X⟧) :
    w203341 j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by
  simp [w203341]

private theorem w973071 (j₀ : K) (ψ : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    derivative (w203341 j₀ ψ P) = w203341 j₀ ψ (MvPolynomial.pderiv 0 P) +
      w203341 j₀ ψ (MvPolynomial.pderiv 1 P) * derivative ψ := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · simp only [map_add, hp, hq]; ring
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, w906438, hp]; ring
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, w439463, hp]; ring

private theorem w573210 (j₀ : K) {ψ χ : K⟦X⟧} {N : ℕ} (h : (X : K⟦X⟧) ^ N ∣ ψ - χ)
    (P : MvPolynomial (Fin 2) K) : (X : K⟦X⟧) ^ N ∣ w203341 j₀ ψ P - w203341 j₀ χ P := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [map_mul, w906438]
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
    · simp only [map_mul, w439463]
      have : w203341 j₀ ψ p * (C j₀ + ψ) - w203341 j₀ χ p * (C j₀ + χ) =
          (w203341 j₀ ψ p - w203341 j₀ χ p) * (C j₀ + ψ) + w203341 j₀ χ p * (ψ - χ) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)

private theorem w765636 (j₀ : K) (ψ t : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    t ^ 2 ∣ w203341 j₀ (ψ + t) P - w203341 j₀ ψ P - w203341 j₀ ψ (MvPolynomial.pderiv 1 P) * t := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · have : w203341 j₀ (ψ + t) (p + q) - w203341 j₀ ψ (p + q) -
        w203341 j₀ ψ (MvPolynomial.pderiv 1 (p + q)) * t =
        (w203341 j₀ (ψ + t) p - w203341 j₀ ψ p - w203341 j₀ ψ (MvPolynomial.pderiv 1 p) * t) +
        (w203341 j₀ (ψ + t) q - w203341 j₀ ψ q - w203341 j₀ ψ (MvPolynomial.pderiv 1 q) * t) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add hp hq
  · obtain ⟨r, hr⟩ := hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ⟨r * (C j₀ + X), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, w906438,
        smul_eq_mul]
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, map_zero, mul_zero, zero_add]
      linear_combination (C j₀ + X) * hr
    · refine ⟨w203341 j₀ ψ (MvPolynomial.pderiv 1 p) + r * (C j₀ + ψ + t), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, w439463,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      linear_combination (C j₀ + ψ + t) * hr

private noncomputable def w854555 (A P : MvPolynomial (Fin 2) K) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 1 A * (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P) -
    (m : MvPolynomial (Fin 2) K) * P * (MvPolynomial.pderiv 1 A *
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A) -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))

private noncomputable def w741440 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  -MvPolynomial.pderiv 0 A

private noncomputable def w027022 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  w854555 A (w741440 A) 1

private noncomputable def w955346 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  w854555 A (w027022 A) 3

private noncomputable def w942206 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let a := MvPolynomial.pderiv 1 A
  (2 * w741440 A * w955346 A - 3 * w027022 A ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    w741440 A ^ 4 * a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
    w741440 A ^ 2 * a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem w262809 {f : K⟦X⟧} {n : ℕ} (h : (X : K⟦X⟧) ^ n ∣ f) :
    (X : K⟦X⟧) ^ (n - 1) ∣ derivative f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_derivative, h (m + 1) (by omega), zero_mul]

private theorem w399517 (A P : MvPolynomial (Fin 2) K) (j₀ : K) (ψ d : K⟦X⟧) (m : ℕ) :
    w203341 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 3) * derivative d -
        w203341 j₀ ψ (w854555 A P (m + 1)) =
      w203341 j₀ ψ (MvPolynomial.pderiv 1 A) ^ 2 *
          derivative (w203341 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - w203341 j₀ ψ P) +
        w203341 j₀ ψ (MvPolynomial.pderiv 1 A) * w203341 j₀ ψ (MvPolynomial.pderiv 1 P) *
          derivative (w203341 j₀ ψ A) -
        (m + 1) * (w203341 j₀ ψ (MvPolynomial.pderiv 1 A) *
            w203341 j₀ ψ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A)) -
          w203341 j₀ ψ (MvPolynomial.pderiv 0 A) *
            w203341 j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))) *
          (w203341 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - w203341 j₀ ψ P) -
        (m + 1) * w203341 j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A)) *
          derivative (w203341 j₀ ψ A) *
          (w203341 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - w203341 j₀ ψ P +
            w203341 j₀ ψ P) := by
  rw [map_sub, Derivation.leibniz, derivative_pow, w973071 j₀ ψ P,
    w973071 j₀ ψ A, w973071 j₀ ψ (MvPolynomial.pderiv 1 A)]
  simp only [w854555, map_sub, map_mul, map_natCast, smul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem w506909 (A : MvPolynomial (Fin 2) K) (j₀ : K) (ψ : K⟦X⟧) {M : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ w203341 j₀ ψ A) :
    (X : K⟦X⟧) ^ (M - 3) ∣ w203341 j₀ ψ (MvPolynomial.pderiv 1 A) ^ 6 * w832615 j₀ ψ -
      w203341 j₀ ψ (w942206 A) := by
  set a := w203341 j₀ ψ (MvPolynomial.pderiv 1 A) with ha
  set p1 := w203341 j₀ ψ (w741440 A) with hp1
  set p2 := w203341 j₀ ψ (w027022 A) with hp2
  set w042049 := w203341 j₀ ψ (w955346 A) with hp3
  have hE : (X : K⟦X⟧) ^ (M - 1) ∣ derivative (w203341 j₀ ψ A) := w262809 hM
  have he1 : a ^ (0 + 1) * derivative ψ - p1 = derivative (w203341 j₀ ψ A) := by
    rw [w973071, hp1, w741440, map_neg, ha]; ring
  have h1 : (X : K⟦X⟧) ^ (M - 1) ∣ a ^ (0 + 1) * derivative ψ - p1 := he1 ▸ hE
  have h2 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 := by
    have hs := w399517 A (w741440 A) j₀ ψ (derivative ψ) 0
    rw [← ha, ← hp1] at hs
    rw [hp2, w027022, show (2 + 1 : ℕ) = 0 + 3 from rfl, hs]
    have hd := w262809 h1
    have w745764 : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (w203341 j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have w860464 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
      (pow_dvd_pow _ (by omega)).trans h1
    have hd' : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (a ^ (0 + 1) * derivative ψ - p1) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right w745764 _))
      (dvd_mul_of_dvd_right w860464 _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right w745764 _) _)
  have h3 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (4 + 1) * derivative (derivative (derivative ψ)) - w042049 := by
    have hs := w399517 A (w027022 A) j₀ ψ (derivative (derivative ψ)) 2
    rw [← ha, ← hp2] at hs
    rw [hp3, w955346, show (4 + 1 : ℕ) = 2 + 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl, hs]
    have hd := w262809 h2
    have w745764 : (X : K⟦X⟧) ^ (M - 3) ∣ derivative (w203341 j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h2' : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
      (pow_dvd_pow _ (by omega)).trans h2
    have hd' : (X : K⟦X⟧) ^ (M - 3) ∣
        derivative (a ^ (2 + 1) * derivative (derivative ψ) - p2) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right w745764 _))
      (dvd_mul_of_dvd_right h2' _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right w745764 _) _)
  have w291770 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
    (pow_dvd_pow _ (by omega)).trans h1
  have w155332 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
    (pow_dvd_pow _ (by omega)).trans h2
  set e1 := a ^ (0 + 1) * derivative ψ - p1 with w333272
  set e2 := a ^ (2 + 1) * derivative (derivative ψ) - p2 with w556810
  set w694113 := a ^ (4 + 1) * derivative (derivative (derivative ψ)) - w042049 with w348823
  have hx : w203341 j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by simp [w203341]
  have hy : w203341 j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by simp [w203341]
  set x := C j₀ + (X : K⟦X⟧) with hxd
  set y := C j₀ + ψ with w590547
  have key : a ^ 6 * w832615 j₀ ψ - w203341 j₀ ψ (w942206 A) =
      e1 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (2 * w042049 + 2 * w694113) +
          (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) * a ^ 2 *
            (4 * p1 ^ 3 + 6 * p1 ^ 2 * e1 + 4 * p1 * e1 ^ 2 + e1 ^ 3) -
          (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) * a ^ 4 * (2 * p1 + e1)) +
        e2 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (-3) * (2 * p2 + e2)) +
        w694113 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * 2 * p1) := by
    simp only [w942206, w832615, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy,
      ← ha, ← hp1, ← hp2, ← hp3, w333272, w556810, w348823]
    ring
  rw [key]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left w291770 _) (dvd_mul_of_dvd_left w155332 _))
    (dvd_mul_of_dvd_left h3 _)

private theorem w048364 (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem w943668 (i : Fin 2) (n : ℕ) :
    (n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem w715590 (i k : Fin 2) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) K).degreeOf i ≤ if i = k then 1 else 0 := by
  rw [MvPolynomial.degreeOf_X]

private theorem w006413 (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 * (MvPolynomial.X k - 1728) ^ 2).degreeOf i ≤
      if i = k then 4 else 0 := by
  have h1 := w715590 (K := K) i k
  have h2 : ((MvPolynomial.X k : MvPolynomial (Fin 2) K) - 1728).degreeOf i ≤
      if i = k then 1 else 0 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le h1 (by rw [w048364]; omega))
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h2)
  split_ifs at h3 h4 ⊢ <;> omega

private theorem w704090 (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 - 1968 * MvPolynomial.X k +
      2654208).degreeOf i ≤ if i = k then 2 else 0 := by
  have h1 := w715590 (K := K) i k
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_mul_le i (1968 : MvPolynomial (Fin 2) K)
    (MvPolynomial.X k)).trans (Nat.add_le_add_left h1 _)
  rw [w048364] at h4
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [w048364]; omega))
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
    split_ifs at h3 h4 ⊢ <;> omega

private theorem w513236 {A P : MvPolynomial (Fin 2) K} {δ d : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) (hP : P.degreeOf i ≤ d) (m : ℕ) :
    (w854555 A P m).degreeOf i ≤ 2 * δ + d := by
  have ha := (w881183 i 1 A).trans (hA i)
  have hx := (w881183 i 0 A).trans (hA i)
  have hax := ((w881183 i 0 _).trans (w881183 i 1 A)).trans (hA i)
  have hay := ((w881183 i 1 _).trans (w881183 i 1 A)).trans (hA i)
  have hpx := (w881183 i 0 P).trans hP
  have hpy := (w881183 i 1 P).trans hP
  unfold w854555
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have := (MvPolynomial.degreeOf_sub_le i (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P)
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P)).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hpx))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hpy)))
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (m : MvPolynomial (Fin 2) K) P).trans
      (Nat.add_le_add_right (le_of_eq (w943668 i m)) _)
    have h2 := (MvPolynomial.degreeOf_sub_le i
      (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A))
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hax))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hay)))
    omega

private theorem w140680 {A : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) : (w942206 A).degreeOf i ≤ 6 * δ + 4 := by
  have ha := (w881183 i 1 A).trans (hA i)
  have h1 : (w741440 A).degreeOf i ≤ δ := by
    unfold w741440
    rw [MvPolynomial.degreeOf_neg]
    exact (w881183 i 0 A).trans (hA i)
  have h2 : (w027022 A).degreeOf i ≤ 2 * δ + δ := w513236 hA i h1 1
  have h3 : (w955346 A).degreeOf i ≤ 2 * δ + (2 * δ + δ) := w513236 hA i h2 3
  have qx := w006413 (K := K) i 0
  have w115766 := w006413 (K := K) i 1
  have w986635 := w704090 (K := K) i 0
  have w419095 := w704090 (K := K) i 1
  have hxy : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  unfold w942206
  simp only
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have u1 : (2 * w741440 A * w955346 A).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i (2 * w741440 A) (w955346 A)).trans
          (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le i 2 (w741440 A)).trans
            (Nat.add_le_add (le_of_eq (w048364 i 2)) h1)) h3)
        omega
      have w780697 : (3 * w027022 A ^ 2).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i 3 (w027022 A ^ 2)).trans
          (Nat.add_le_add (le_of_eq (w048364 i 3))
            ((MvPolynomial.degreeOf_pow_le i (w027022 A) 2).trans (Nat.mul_le_mul_left 2 h2)))
        omega
      have t1 := (MvPolynomial.degreeOf_sub_le i (2 * w741440 A * w955346 A)
        (3 * w027022 A ^ 2)).trans (max_le u1 w780697)
      have t2 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add qx w115766)
      rcases hxy with rfl | rfl <;> simp at t2 <;> omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
          ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 h1))
          ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 ha)))) w419095)
      rcases hxy with rfl | rfl <;> simp at t1 qx <;> omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h1))
        ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 ha)))) w986635)
    rcases hxy with rfl | rfl <;> simp at t1 w115766 <;> omega

private theorem w481967 (j₀ : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) {M k : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ w203341 j₀ φ A) (hk : k ≤ M) {w : K⟦X⟧} (hw : IsUnit w)
    (ha : w203341 j₀ φ (MvPolynomial.pderiv 1 A) = X ^ k * w) :
    ∃ ψ : K⟦X⟧, (X : K⟦X⟧) ^ (M - k) ∣ ψ - φ ∧ (X : K⟦X⟧) ^ (2 * (M - k)) ∣ w203341 j₀ ψ A := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨r, hr⟩ := w765636 j₀ φ (-(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧))) A
  refine ⟨φ + -(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧)), ⟨-(e * (↑(v⁻¹) : K⟦X⟧)), by ring⟩,
    ⟨(e * (↑(v⁻¹) : K⟦X⟧)) ^ 2 * r, ?_⟩⟩
  have w540962 : (X : K⟦X⟧) ^ M = X ^ k * X ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have w573381 : (↑v : K⟦X⟧) * (↑(v⁻¹) : K⟦X⟧) = 1 := Units.mul_inv v
  rw [he, ha, w540962] at hr
  have h2 : (X : K⟦X⟧) ^ (2 * (M - k)) = (X ^ (M - k)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2]
  linear_combination hr - X ^ k * X ^ (M - k) * e * w573381

theorem w302059 : w218211 := by
  intro K _ _ j₀ u φ A δ w095346 hu hφ hA w795580 hdvd
  change (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ w203341 (j₀ : K) φ A at hdvd
  change w203341 (j₀ : K) φ A = 0
  have w976298 := w976033 hφ
  have w642067 : ∀ (ψ : K⟦X⟧) (R : Polynomial K), w203341 (j₀ : K) ψ
      (Polynomial.aeval (MvPolynomial.X 0) R) = Polynomial.aeval (C (j₀ : K) + X) R := by
    intro ψ R
    rw [← Polynomial.aeval_algHom_apply]
    simp [w203341]
  have helim : ∀ {B : MvPolynomial (Fin 2) K} {b N : ℕ}, 0 < A.degreeOf 1 → ¬ A ∣ B →
      (∀ i, B.degreeOf i ≤ b) → (X : K⟦X⟧) ^ N ∣ w203341 (j₀ : K) φ A →
      (X : K⟦X⟧) ^ N ∣ w203341 (j₀ : K) φ B → N ≤ 2 * δ * b := by
    intro B b N hpos hAB hb w631487 hNB
    obtain ⟨R, w221876, w528665, U, V, hUV⟩ := w129928 hA hpos hAB w795580 hb
    have hN : (X : K⟦X⟧) ^ N ∣ Polynomial.aeval (C (j₀ : K) + X) R := by
      rw [← w642067 φ R, hUV, map_add, map_mul, map_mul]
      exact dvd_add (dvd_mul_of_dvd_right w631487 _) (dvd_mul_of_dvd_right hNB _)
    exact (w998878 _ w221876 hN).trans w528665
  by_cases h1 : A.degreeOf 1 = 0
  · exfalso
    obtain ⟨R, w914978, rfl⟩ := w892934 h1
    have hR : R ≠ 0 := by
      rintro rfl
      simp at hA
    rw [w642067] at hdvd
    have := w998878 _ hR hdvd
    have := w795580 0
    nlinarith
  have hpos : 0 < A.degreeOf 1 := Nat.pos_of_ne_zero h1
  have hδ : 1 ≤ δ := hpos.trans_le (w795580 1)
  have w771466 : ¬ (X : K⟦X⟧) ^ (2 * δ * δ + 1) ∣
      w203341 (j₀ : K) φ (MvPolynomial.pderiv 1 A) := by
    intro h
    have := helim hpos (w743852 hA hpos)
      (fun i => (w881183 i 1 A).trans (w795580 i))
      ((pow_dvd_pow _ (by nlinarith)).trans hdvd) h
    omega
  obtain ⟨k, hk, w, hw, ha⟩ := w674974 w771466
  by_cases hB : A ∣ w942206 A
  · have step : ∀ M, 60 * δ ^ 2 + 1 ≤ M → (X : K⟦X⟧) ^ M ∣ w203341 (j₀ : K) φ A →
        (X : K⟦X⟧) ^ (M + 1) ∣ w203341 (j₀ : K) φ A := by
      intro M hM w091560
      have w433931 : 8 * k + 5 ≤ M := by nlinarith
      obtain ⟨ψ, hψφ, w920820⟩ := w481967 (j₀ : K) φ A w091560 (by omega) hw ha
      obtain ⟨w', hw', ha'⟩ : ∃ w' : K⟦X⟧, IsUnit w' ∧
          w203341 (j₀ : K) ψ (MvPolynomial.pderiv 1 A) = X ^ k * w' := by
        obtain ⟨r, hr⟩ := w573210 (j₀ : K) hψφ (MvPolynomial.pderiv 1 A)
        refine ⟨w + X ^ (M - k - k) * r, ?_, ?_⟩
        · rw [PowerSeries.isUnit_iff_constantCoeff] at hw ⊢
          have : M - k - k ≠ 0 := by omega
          simpa [map_add, map_mul, map_pow, constantCoeff_X, zero_pow this] using hw
        · have e : (X : K⟦X⟧) ^ (M - k) = X ^ k * X ^ (M - k - k) := by
            rw [← pow_add]; congr 1; omega
          rw [e] at hr
          linear_combination hr + ha
      have happ := w506909 A (j₀ : K) ψ w920820
      obtain ⟨w153377, w084730⟩ := hB
      have w724417 : (X : K⟦X⟧) ^ (2 * (M - k)) ∣ w203341 (j₀ : K) ψ (w942206 A) := by
        rw [w084730, map_mul]
        exact dvd_mul_of_dvd_left w920820 _
      have w911673 : (X : K⟦X⟧) ^ (2 * (M - k) - 3) ∣ (X ^ k * w') ^ 6 * w832615 (j₀ : K) ψ := by
        rw [← ha']
        have := dvd_add happ ((pow_dvd_pow X (Nat.sub_le _ 3)).trans w724417)
        simpa using this
      have w803232 : (X : K⟦X⟧) ^ (2 * (M - k) - 3 - 6 * k) ∣ w832615 (j₀ : K) ψ := by
        have e1 : 2 * (M - k) - 3 = 6 * k + (2 * (M - k) - 3 - 6 * k) := by omega
        rw [e1, pow_add, mul_pow, ← pow_mul, mul_comm k 6, mul_assoc] at w911673
        have w458281 := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w911673
        exact ((hw'.pow 6).dvd_mul_left).mp w458281
      have hc := PowerSeries.X_pow_dvd_iff.mp hψφ
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      simp only [map_sub, sub_eq_zero] at h0 h1
      have w774950 : constantCoeff ψ = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply, hφ.1]
      have w368949 : coeff 1 ψ = u := by rw [h1, hφ.2.1]
      have huniq := w379448 w095346 hu hφ.1 hφ.2.1 w774950 w368949 w976298 w803232
      have hdiff := w573210 (j₀ : K) huniq A
      have hfin : (X : K⟦X⟧) ^ (M + 1) ∣
          w203341 (j₀ : K) ψ A - (w203341 (j₀ : K) ψ A - w203341 (j₀ : K) φ A) :=
        dvd_sub ((pow_dvd_pow X (by omega)).trans w920820) ((pow_dvd_pow X (by omega)).trans hdiff)
      simpa using hfin
    have w264725 : ∀ n, (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1 + n) ∣ w203341 (j₀ : K) φ A := by
      intro n
      induction n with
      | zero => simpa using hdvd
      | succ n ih => simpa [add_assoc] using step _ (by omega) ih
    ext n
    have := PowerSeries.X_pow_dvd_iff.mp (w264725 n)
    simpa using this n (by omega)
  · have hres := w506909 A (j₀ : K) φ hdvd
    rw [w976298, mul_zero, zero_sub, dvd_neg] at hres
    have := helim hpos hB (w140680 w795580)
      ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hdvd) hres
    have h3 : 3 ≤ 60 * δ ^ 2 + 1 := by nlinarith
    zify [h3] at this
    nlinarith

end w387988
