import P.M95089

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w539536
open w280584

variable {R : Type} [CommRing R]

private lemma w713358 {A σ : Type} [CommRing A] [Algebra R A] (B : Subalgebra R A) (P : MvPolynomial σ R)
    (v : σ → A) (w573381 : ∀ i, v i ∈ B) : aeval v P ∈ B := by
  have h : aeval v P = B.val (aeval (fun i => (⟨v i, w573381 i⟩ : B)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h]; exact (aeval (fun i => (⟨v i, w573381 i⟩ : B)) P).2

theorem w959736 {A σ : Type} [CommRing A] [Algebra R A] [DecidableEq σ]
    (B : Subalgebra R A) (P : MvPolynomial σ R) (v : σ → A) (k : σ) (d : A) (w573381 : ∀ i, v i ∈ B)
    (hd : d ∈ B) : ∃ r ∈ B, aeval (Function.update v k (v k + d)) P =
      aeval v P + d * aeval v (pderiv k P) + d ^ 2 * r := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, B.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr, h⟩ := hp
    obtain ⟨r', hr', h'⟩ := hq
    exact ⟨r + r', B.add_mem hr hr', by rw [map_add, map_add, map_add, map_add, h, h']; ring⟩
  | mul_X p j hp =>
    obtain ⟨r, hr, h⟩ := hp
    by_cases hj : j = k
    · subst hj
      refine ⟨r * (v j + d) + aeval v (pderiv j p),
        B.add_mem (B.mul_mem hr (B.add_mem (w573381 j) hd)) (w713358 B _ v w573381), ?_⟩
      simp only [map_mul, aeval_X, Function.update_self, Derivation.leibniz, pderiv_X_self,
        smul_eq_mul, map_add, mul_one, h]
      ring
    · refine ⟨r * v j, B.mul_mem hr (w573381 j), ?_⟩
      simp only [map_mul, aeval_X, Function.update_of_ne hj, Derivation.leibniz,
        pderiv_X_of_ne hj, smul_eq_mul, mul_zero, zero_add, h]
      ring

private lemma w248803 {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    PowerSeries.constantCoeff (aeval p P) = eval (fun i => PowerSeries.constantCoeff (p i)) P := by
  rw [MvPolynomial.map_aeval]
  have h : (PowerSeries.constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
    ext r; simp
  rw [h]; rfl

private lemma w385889 {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    HahnSeries.ofPowerSeries ℤ R (aeval p P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (p i)) P := by
  rw [MvPolynomial.map_aeval, aeval_def]
  congr 1

private lemma w977480 (q : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R q).coeff 0 = PowerSeries.constantCoeff q := by
  simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0

private lemma w958675 {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R)
    (p : σ → PowerSeries R) (k : σ) (h0 : PowerSeries.constantCoeff (aeval p P) = 0)
    (hu : IsUnit (PowerSeries.constantCoeff (aeval p (pderiv k P)))) :
    ∃ e : PowerSeries R, PowerSeries.constantCoeff e = 0 ∧
      aeval (Function.update p k (p k + e)) P = 0 := by
  obtain ⟨u, hu⟩ := hu
  let F : PowerSeries R → PowerSeries R := fun e => aeval (Function.update p k (p k + e)) P
  let D : PowerSeries R → PowerSeries R := fun e => aeval (Function.update p k (p k + e)) (pderiv k P)
  have taylor : ∀ e t, ∃ r, F (e + t) = F e + t * D e + t ^ 2 * r := by
    intro e t
    obtain ⟨r, -, h⟩ := w959736 ⊤ P (Function.update p k (p k + e)) k t
      (fun _ => Algebra.mem_top) Algebra.mem_top
    refine ⟨r, ?_⟩
    simp only [F, D]
    rw [← h, Function.update_idem, Function.update_self, add_assoc]
  have hD : ∀ e, PowerSeries.constantCoeff e = 0 → PowerSeries.constantCoeff (D e) = u := by
    intro e he
    simp only [D]
    rw [w248803, hu, w248803]
    congr 1
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi; simp [he]
    · simp [Function.update_of_ne hi]
  let e : ℕ → PowerSeries R := fun n => Nat.rec 0 (fun _ a => a - PowerSeries.C (↑u⁻¹ : R) * F a) n
  have e_succ : ∀ n, e (n + 1) = e n + -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) := fun n => by
    simp only [e]; ring
  have key : ∀ n, PowerSeries.constantCoeff (e n) = 0 ∧ PowerSeries.X ^ (n + 1) ∣ F (e n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [e], ?_⟩
      rw [zero_add, pow_one, PowerSeries.X_dvd_iff]
      simpa [F, e] using h0
    | succ n ih =>
      obtain ⟨he, hd⟩ := ih
      have ht : PowerSeries.X ^ (n + 1) ∣ -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) :=
        (dvd_mul_of_dvd_right hd _).neg_right
      refine ⟨?_, ?_⟩
      · rw [e_succ, map_add, he, zero_add, ← PowerSeries.X_dvd_iff]
        exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) ht
      · obtain ⟨r, hr⟩ := taylor (e n) (-(PowerSeries.C (↑u⁻¹ : R) * F (e n)))
        rw [e_succ, hr]
        have hc : PowerSeries.X ∣ 1 - PowerSeries.C (↑u⁻¹ : R) * D (e n) := by
          rw [PowerSeries.X_dvd_iff, map_sub, map_mul, hD _ he, PowerSeries.constantCoeff_C, map_one,
            Units.inv_mul, sub_self]
        have h2 : PowerSeries.X ^ (n + 1 + 1) ∣ (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 := by
          refine dvd_trans (pow_dvd_pow _ (by omega : n + 1 + 1 ≤ (n + 1) * 2)) ?_
          rw [pow_mul]
          exact pow_dvd_pow_of_dvd ht 2
        have : F (e n) + -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) * D (e n) +
            (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 * r =
            F (e n) * (1 - PowerSeries.C (↑u⁻¹ : R) * D (e n)) +
            (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 * r := by ring
        rw [this, pow_succ]
        exact dvd_add (mul_dvd_mul hd hc) (dvd_mul_of_dvd_left (by rw [← pow_succ]; exact h2) r)
  have step : ∀ n, PowerSeries.X ^ (n + 1) ∣ e (n + 1) - e n := fun n => by
    rw [e_succ, add_sub_cancel_left]
    exact (dvd_mul_of_dvd_right (key n).2 _).neg_right
  have w050415 : ∀ m j, PowerSeries.coeff m (e (m + 1 + j)) = PowerSeries.coeff m (e (m + 1)) := by
    intro m j
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := PowerSeries.X_pow_dvd_iff.1 (step (m + 1 + j)) m (by omega)
      rw [map_sub, sub_eq_zero] at h
      rw [← ih, ← h]
      rfl
  let E : PowerSeries R := PowerSeries.mk fun m => PowerSeries.coeff m (e (m + 1))
  have lim : ∀ n, PowerSeries.X ^ n ∣ E - e n := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - (m + 1), by omega⟩
    rw [map_sub, PowerSeries.coeff_mk, w050415, sub_self]
  refine ⟨E, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (key 1).1
  · have w264725 : ∀ n, PowerSeries.X ^ n ∣ F E := by
      intro n
      obtain ⟨r, hr⟩ := taylor (e n) (E - e n)
      rw [add_sub_cancel] at hr
      rw [hr]
      refine dvd_add (dvd_add (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) (key n).2)
        (dvd_mul_of_dvd_left (lim n) _)) (dvd_mul_of_dvd_left ?_ r)
      exact dvd_trans (lim n) (dvd_pow_self _ two_ne_zero)
    ext m
    have := PowerSeries.X_pow_dvd_iff.1 (w264725 (m + 1)) m (by omega)
    simpa using this

theorem w391422 {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R) (v w : σ → R⸨X⸩) (k : σ)
    (w573381 : ∀ i, v i ∈ w649148 R) (hw : ∀ i, w i ∈ w649148 R) (hvw : ∀ i ≠ k, v i = w i)
    (h0 : (v k).coeff 0 = (w k).coeff 0) (w403388 : aeval v P = 0) (w106157 : aeval w P = 0)
    (hu : IsUnit ((aeval v (pderiv k P)).coeff 0)) : v = w := by
  set d := w k - v k with w760176
  have hd : d ∈ w649148 R := Subalgebra.sub_mem _ (hw k) (w573381 k)
  have w579870 : d.coeff 0 = 0 := by simp [d, h0]
  have hwv : w = Function.update v k (v k + d) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d]
    · simp [Function.update_of_ne hi, hvw i hi]
  obtain ⟨r, hr, h⟩ := w959736 (w649148 R) P v k d w573381 hd
  rw [← hwv, w106157, w403388, zero_add] at h
  have w672386 : aeval v (pderiv k P) + d * r ∈ w649148 R :=
    Subalgebra.add_mem _ (w853576 _ v w573381) (Subalgebra.mul_mem _ hd hr)
  have hcu : IsUnit ((aeval v (pderiv k P) + d * r).coeff 0) := by
    rw [HahnSeries.coeff_add, w258411 hd hr, w579870, zero_mul, add_zero]
    exact hu
  obtain ⟨z, -, hz⟩ := w152750 w672386 hcu
  have hd' : d = 0 := by
    calc d = d * ((aeval v (pderiv k P) + d * r) * z) := by rw [hz, mul_one]
      _ = (d * aeval v (pderiv k P) + d ^ 2 * r) * z := by ring
      _ = 0 := by rw [← h, zero_mul]
  rw [hwv, hd', add_zero, Function.update_eq_self]

theorem w539412 {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (k : σ) (w573381 : ∀ i, v i ∈ w649148 R) (h0 : (aeval v P).coeff 0 = 0)
    (hu : IsUnit ((aeval v (pderiv k P)).coeff 0)) :
    ∃ d ∈ w649148 R, d.coeff 0 = 0 ∧ aeval (Function.update v k (v k + d)) P = 0 := by
  choose p hp using w573381
  obtain rfl : v = fun i => HahnSeries.ofPowerSeries ℤ R (p i) := funext fun i => (hp i).symm
  rw [← w385889, w977480] at h0 hu
  obtain ⟨e, he0, he⟩ := w958675 P p k h0 hu
  refine ⟨HahnSeries.ofPowerSeries ℤ R e, ⟨e, rfl⟩, by rw [w977480, he0], ?_⟩
  have w500772 : Function.update (fun i => HahnSeries.ofPowerSeries ℤ R (p i)) k
      (HahnSeries.ofPowerSeries ℤ R (p k) + HahnSeries.ofPowerSeries ℤ R e) =
      fun i => HahnSeries.ofPowerSeries ℤ R (Function.update p k (p k + e) i) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [w500772, ← w385889, he, map_zero]

end w439130.w705092.w151119.w539536
