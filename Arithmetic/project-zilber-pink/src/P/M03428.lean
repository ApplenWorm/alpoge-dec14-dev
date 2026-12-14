import P.M63483

noncomputable section
namespace w439130.v274497
open MvPolynomial w439130.V.w618655
open PowerSeries (constantCoeff coeff X_pow_dvd_iff X_dvd_iff coeff_X_pow_mul' coeff_zero_eq_constantCoeff_apply coeff_mk)

namespace w446080

theorem w443468 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] (e : S) {x y : σ → S}
    (h : ∀ l, e ∣ x l - y l) (p : MvPolynomial σ R) : e ∣ aeval x p - aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval x (p + q) - aeval y (p + q) = (aeval x p - aeval y p) + (aeval x q - aeval y q) := by
      simp only [map_add]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hpn : aeval x (p * X n) - aeval y (p * X n) =
        (aeval x p - aeval y p) * x n + aeval y p * (x n - y n) := by
      simp only [map_mul, aeval_X]; ring
    rw [hpn]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h n) _)

theorem w207920 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ] (x h : σ → S)
    (n : σ) : ∑ l, h l * aeval x (pderiv l (X n : MvPolynomial σ R)) = h n := by
  classical
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [pderiv_X_of_ne (Ne.symm hl), map_zero, mul_zero])
    (fun hn => absurd (Finset.mem_univ n) hn)]
  rw [pderiv_X_self, map_one, mul_one]

theorem w738476 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ] (e : S)
    (x h : σ → S) (hh : ∀ l, e ∣ h l) (p : MvPolynomial σ R) :
    e ^ 2 ∣ aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval (x + h) (p + q) - aeval x (p + q) - ∑ l, h l * aeval x (pderiv l (p + q)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) +
        (aeval (x + h) q - aeval x q - ∑ l, h l * aeval x (pderiv l q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hsum : ∑ l, h l * aeval x (pderiv l (p * X n)) =
        (∑ l, h l * aeval x (pderiv l p)) * x n + aeval x p * h n := by
      rw [← w207920 (R := R) x h n, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [pderiv_mul, map_add, map_mul, aeval_X]
      ring
    have hpn : aeval (x + h) (p * X n) - aeval x (p * X n) - ∑ l, h l * aeval x (pderiv l (p * X n)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) * x n +
        (aeval (x + h) p - aeval x p) * h n := by
      rw [hsum]
      simp only [map_mul, aeval_X, Pi.add_apply]
      ring
    rw [hpn]
    refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
    rw [sq]
    refine mul_dvd_mul ?_ (hh n)
    exact w443468 e (fun l => by simpa using hh l) p

theorem w248803 {k σ : Type} [CommRing k] (x : σ → PowerSeries k) (p : MvPolynomial σ k) :
    constantCoeff (aeval x p) = aeval (fun l => constantCoeff (x l)) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1

theorem w079990 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k} {a : ι → k}
    (ha : w991101 T ρ a) (c : ι → k) : ∃ δ : ι → k, ∀ i ∉ T, ∑ l, δ l * aeval a (pderiv l (ρ i)) = c i := by
  classical
  let M : Matrix {i // i ∉ T} {l // l ∉ T} k := Matrix.of fun i l => aeval a (pderiv (l : ι) (ρ i))
  let ext : ({l // l ∉ T} → k) → ι → k := fun w l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
  have w855606 : ∀ w l, l ∈ T → ext w l = 0 := fun w l hl => by simp [ext, hl]
  have hsum : ∀ w (i : {i // i ∉ T}), ∑ l, ext w l * aeval a (pderiv l (ρ i)) = (M.mulVec w) i := by
    intro w i
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [w855606 w l l.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ext, M, l.2, mul_comm]
  have w557112 : M.det ≠ 0 := by
    intro w557112
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
    have w573381 : ext w = 0 := ha.2 (ext w) (w855606 w) fun i hi => by rw [hsum w ⟨i, hi⟩, hw]; rfl
    exact hw0 (funext fun l => by simpa [ext, l.2] using congrFun w573381 l)
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr w557112))) fun i => c i
  exact ⟨ext w, fun i hi => by rw [hsum w ⟨i, hi⟩, hw]⟩

theorem v791119 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k} {a : ι → k}
    (ha : w991101 T ρ a) {m : ℕ} (hm : 0 < m) (x : ι → PowerSeries k) (hx0 : ∀ l, constantCoeff (x l) = a l)
    (hx : ∀ i ∉ T, PowerSeries.X ^ m ∣ aeval x (ρ i)) : ∃ y : ι → PowerSeries k, (∀ l, PowerSeries.X ^ m ∣ y l - x l) ∧
      (∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (m + 1) ∣ aeval y (ρ i) := by
  obtain ⟨δ, hδ⟩ := w079990 ha fun i => -coeff m (aeval x (ρ i))
  have hxa : (fun l => constantCoeff (x l)) = a := funext hx0
  refine ⟨x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m, fun l => ?_, fun l => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact dvd_mul_left _ _
  · simp [hx0, hm.ne']
  · obtain ⟨A, hA⟩ := hx i hi
    obtain ⟨E, hE⟩ := w738476 (PowerSeries.X ^ m) x (fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (fun l => dvd_mul_left _ _) (ρ i)
    have key : aeval (x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (ρ i) =
        PowerSeries.X ^ m * (A + ∑ l, PowerSeries.C (δ l) * aeval x (pderiv l (ρ i)) + PowerSeries.X ^ m * E) := by
      rw [sub_sub, sub_eq_iff_eq_add] at hE
      rw [hE, hA, mul_add, mul_add, Finset.mul_sum]
      have hs : ∑ l, PowerSeries.C (δ l) * PowerSeries.X ^ m * aeval x (pderiv l (ρ i)) =
          ∑ l, PowerSeries.X ^ m * (PowerSeries.C (δ l) * aeval x (pderiv l (ρ i))) :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    have w970366 : constantCoeff A = coeff m (aeval x (ρ i)) := by
      rw [hA, coeff_X_pow_mul']
      simp
    rw [key, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    simp only [map_add, map_sum, map_mul, PowerSeries.constantCoeff_C, w248803, hxa, w970366, hδ i hi, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul, add_zero]
    ring

end w446080

open w446080 in
theorem w509453 : w446080 := by
  intro k ι _ _ T ρ a u ha hu
  have w424931 : ∀ (n : ℕ) (x : ι → PowerSeries k),
      ((∀ l, constantCoeff (x l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 2) ∣ aeval x (ρ i)) →
      ∃ y : ι → PowerSeries k, ((∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 3) ∣ aeval y (ρ i)) ∧
        ∀ l, PowerSeries.X ^ (n + 2) ∣ y l - x l := fun n x hx => by
    obtain ⟨y, h1, h2, h3⟩ := v791119 ha (m := n + 2) (by omega) x hx.1 hx.2
    exact ⟨y, ⟨h2, h3⟩, h1⟩
  choose! next hnext using w424931
  let x0 : ι → PowerSeries k := (fun l => PowerSeries.C (a l)) + fun l => PowerSeries.C (u l) * PowerSeries.X
  have h0 : (∀ l, constantCoeff (x0 l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (0 + 2) ∣ aeval x0 (ρ i) := by
    refine ⟨fun l => by simp [x0], fun i hi => ?_⟩
    obtain ⟨E, hE⟩ := w738476 (PowerSeries.X : PowerSeries k) (fun l => PowerSeries.C (a l)) (fun l => PowerSeries.C (u l) * PowerSeries.X)
      (fun l => dvd_mul_left _ _) (ρ i)
    have hC : ∀ p : MvPolynomial ι k, aeval (fun l => PowerSeries.C (a l)) p = PowerSeries.C (aeval a p) :=
      fun p => MvPolynomial.aeval_algebraMap_apply (R := k) (A := k) (B := PowerSeries k) a p
    have hs : ∑ l, PowerSeries.C (u l) * PowerSeries.X * aeval (fun l => PowerSeries.C (a l)) (pderiv l (ρ i)) = 0 := by
      simp_rw [hC]
      rw [show ∑ l, PowerSeries.C (u l) * PowerSeries.X * PowerSeries.C (aeval a (pderiv l (ρ i))) =
          PowerSeries.X * PowerSeries.C (∑ l, u l * aeval a (pderiv l (ρ i))) by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring, hu i hi, map_zero, mul_zero]
    rw [hC, ha.1 i hi, map_zero, hs, sub_zero, sub_zero] at hE
    exact ⟨E, hE⟩
  let s : ℕ → ι → PowerSeries k := fun n => Nat.rec x0 (fun n x => next n x) n
  have hs : ∀ n, (∀ l, constantCoeff (s n l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 2) ∣ aeval (s n) (ρ i) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hnext n (s n) ih).1
  have hsucc : ∀ n l, PowerSeries.X ^ (n + 2) ∣ s (n + 1) l - s n l := fun n => (hnext n (s n) (hs n)).2
  have hcoeff : ∀ j n l, j ≤ n → coeff j (s n l) = coeff j (s j l) := by
    intro j n l hjn
    induction n, hjn using Nat.le_induction with
    | base => rfl
    | succ n hjn ih =>
      rw [← ih]
      have h := X_pow_dvd_iff.mp (hsucc n l) j (by omega)
      rwa [map_sub, sub_eq_zero] at h
  let γ : ι → PowerSeries k := fun l => PowerSeries.mk fun j => coeff j (s j l)
  have hγ : ∀ n l, PowerSeries.X ^ (n + 1) ∣ γ l - s n l := fun n l => X_pow_dvd_iff.mpr fun j hj => by
    rw [map_sub, coeff_mk, hcoeff j n l (by omega), sub_self]
  refine ⟨γ, fun l => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [coeff_mk]
    simp [s, x0]
  · rw [coeff_mk]
    have h := X_pow_dvd_iff.mp (hsucc 0 l) 1 (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [show (1 : ℕ) = 0 + 1 from rfl, h]
    simp [s, x0]
  · ext n
    have h1 := w443468 _ (hγ n) (ρ i)
    have h2 := dvd_trans (pow_dvd_pow PowerSeries.X (Nat.le_succ (n + 1))) ((hs n).2 i hi)
    have h3 := X_pow_dvd_iff.mp (by simpa using dvd_add h1 h2) n (Nat.lt_succ_self n)
    simpa using h3

end w439130.v274497
