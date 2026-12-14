import Mathlib
import P.M42851
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w438664.w829775

section
open Matrix

variable {n : ℕ} (L : w148367 n)

abbrev w145145 (R : Type) [CommRing R] (i : Fin n) : Matrix (Fin n) (Fin n) R := (L.c i).map (Int.cast : ℤ → R)

theorem w303394 (R : Type) [CommRing R] (x : Fin n → R) : ad L R x = ∑ i, x i • w145145 L R i := rfl

theorem v620455 (R : Type) [CommRing R] (x : Fin n → R) (a b : Fin n) :
    ad L R x a b = ∑ i, x i * (L.c i a b : R) := by
  simp [ad, Matrix.sum_apply]

theorem w512220 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R (x + z) = ad L R x + ad L R z := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem w758509 (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem w963047 (R : Type) [CommRing R] {ι : Type} (s : Finset ι) (f : ι → Fin n → R) :
    ad L R (∑ k ∈ s, f k) = ∑ k ∈ s, ad L R (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, w512220, ih]

theorem w583629 (R : Type) [CommRing R] (i j : Fin n) :
    w145145 L R i * w145145 L R j - w145145 L R j * w145145 L R i = ∑ k, (L.c i k j : R) • w145145 L R k := by
  have h := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at h
  simpa [w145145, Int.cast_smul_eq_zsmul] using h

theorem w987773 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R x *ᵥ z = ∑ i, ∑ j, (x i * z j) • (fun k => (L.c i k j : R)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, v620455, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem w253371 (R : Type) [CommRing R] (i j : Fin n) :
    ad L R (fun k => (L.c i k j : R)) = w145145 L R i * w145145 L R j - w145145 L R j * w145145 L R i := by
  rw [w583629]; rfl

theorem w176864 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R (ad L R x *ᵥ z) = ad L R x * ad L R z - ad L R z * ad L R x := by
  rw [w987773, w963047]
  simp only [w963047, w758509, w253371]
  rw [w303394, w303394, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, (z i • w145145 L R i) * (x j • w145145 L R j) = ∑ i, ∑ j, (z j • w145145 L R j) * (x i • w145145 L R i) :=
    Finset.sum_comm
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, mul_comm (z j) (x i)]

theorem w445624 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, v620455, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]; push_cast; ring

theorem w458444 (R : Type) [CommRing R] (a b : Fin n) : w825663 L R a b = (w145145 L R a * w145145 L R b).trace := by
  simp only [w825663, Matrix.of_apply, w145145, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem w519622 (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * w825663 L R = -(w825663 L R * ad L R x) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, w458444, v620455]
  have e1 : ∑ k, (∑ i, x i * (L.c i k a : R)) * (w145145 L R k * w145145 L R b).trace =
      ∑ i, x i * ((w145145 L R i * w145145 L R a - w145145 L R a * w145145 L R i) * w145145 L R b).trace := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w583629, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring
  have e2 : ∑ k, (w145145 L R a * w145145 L R k).trace * (∑ i, x i * (L.c i k b : R)) =
      ∑ i, x i * (w145145 L R a * (w145145 L R i * w145145 L R b - w145145 L R b * w145145 L R i)).trace := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w583629, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (w145145 L R a * (w145145 L R b * w145145 L R i)).trace = (w145145 L R i * (w145145 L R a * w145145 L R b)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have : ((w145145 L R i * w145145 L R a - w145145 L R a * w145145 L R i) * w145145 L R b).trace +
      (w145145 L R a * (w145145 L R i * w145145 L R b - w145145 L R b * w145145 L R i)).trace = 0 := by
    have w694113 : (w145145 L R i * w145145 L R a * w145145 L R b).trace = (w145145 L R i * (w145145 L R a * w145145 L R b)).trace := by
      rw [Matrix.mul_assoc]
    have w033666 : (w145145 L R a * w145145 L R i * w145145 L R b).trace = (w145145 L R a * (w145145 L R i * w145145 L R b)).trace := by
      rw [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, w694113, w033666, hc]; ring
  linear_combination x i * this

end

section
open Matrix Polynomial

variable {n : ℕ}

theorem w360707 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (k : ℕ) :
    (A ^ k)ᵀ * G = G * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, pow_succ']
    simp [Matrix.mul_assoc]

theorem w609043 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (r : ℚ[X]) :
    (aeval A r)ᵀ * G = G * aeval (-A) r := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, w360707 G A h, mul_smul_comm]

theorem w896706 (G M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (M *ᵥ z) ⬝ᵥ (G *ᵥ (M *ᵥ z)) = z ⬝ᵥ ((Mᵀ * G * M) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z, Matrix.vecMul_transpose]

theorem w193807 (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (h : Aᵀ * G = -(G * A)) (r : ℚ[X])
    (v : Fin n → ℝ) (w573381 : (aeval A r) *ᵥ ((aeval A r) *ᵥ v) = 0) : aeval A r *ᵥ v = 0 := by
  set N := aeval A r
  set N' := aeval (-A) r
  have h' : (-A)ᵀ * G = -(G * (-A)) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, h, Matrix.mul_neg]
  have hN : Nᵀ * G = G * N' := w609043 G A h r
  have hN' : N'ᵀ * G = G * N := by
    have := w609043 G (-A) h' r; rwa [neg_neg] at this
  have hcomm : N * N' = N' * N := by
    have e : N' = aeval A (r.comp (-X)) := by simp [N', aeval_comp]
    rw [e]; simp only [N, ← map_mul, mul_comm]
  have hQ : ∀ w, (N *ᵥ w) ⬝ᵥ (G *ᵥ (N *ᵥ w)) = (N' *ᵥ w) ⬝ᵥ (G *ᵥ (N' *ᵥ w)) := by
    intro w
    rw [w896706, w896706, hN, hN', Matrix.mul_assoc, Matrix.mul_assoc, hcomm]
  have pos : ∀ w : Fin n → ℝ, w ⬝ᵥ (G *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra w713276
    have := hG.dotProduct_mulVec_pos w713276
    simp only [star_trivial] at this
    linarith
  have h1 : N' *ᵥ (N *ᵥ v) = 0 := by
    apply pos
    rw [← hQ, w573381]; simp
  apply pos
  rw [w896706, hN, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  simp

theorem w026556 (A : Matrix (Fin n) (Fin n) ℚ)
    (w441061 : ∀ (r : ℚ[X]) (v : Fin n → ℚ), aeval A r *ᵥ (aeval A r *ᵥ v) = 0 → aeval A r *ᵥ v = 0) :
    Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  have w029106 : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  intro r hr
  obtain ⟨h, hh⟩ := hr
  have hM : aeval A (r * h) = 0 := by
    ext i j
    have w573381 : aeval A r *ᵥ (aeval A r *ᵥ (aeval A h *ᵥ Pi.single j 1)) = 0 := by
      have e : aeval A r * aeval A r * aeval A h = aeval A (minpoly ℚ A) := by
        rw [hh]; simp only [map_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, minpoly.aeval, Matrix.zero_mulVec]
    have := congrFun (w441061 r _ w573381) i
    rw [Matrix.mulVec_mulVec, ← map_mul] at this
    simpa [Matrix.mulVec_single] using this
  have hd : minpoly ℚ A ∣ r * h := minpoly.dvd ℚ A hM
  rw [hh] at hd w029106
  have w062830 : r * h ≠ 0 := by
    intro e; apply w029106; rw [mul_assoc, e, mul_zero]
  have := Polynomial.natDegree_le_of_dvd hd w062830
  have hr0 : r ≠ 0 := by rintro rfl; simp at w029106
  have w767044 : h ≠ 0 := by rintro rfl; simp at w029106
  rw [mul_assoc, Polynomial.natDegree_mul hr0 (mul_ne_zero hr0 w767044), Polynomial.natDegree_mul hr0 w767044] at this
  have w795580 : r.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at w795580
  obtain ⟨c, rfl⟩ := w795580
  have hc : c ≠ 0 := by rintro rfl; simp at hr0
  exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 c hc))

end

section
open Polynomial

section w765278
variable {K : Type} [Field K] (p : ℕ)

def w765278 : Set K := {z | ∃ b : ℕ, ¬ p ∣ b ∧ (b : K) * z ∈ integralClosure ℤ K}

variable {p}

theorem w656284 (hp : p.Prime) {z : K} (hz : z ∈ integralClosure ℤ K) : z ∈ w765278 (K := K) p :=
  ⟨1, hp.not_dvd_one, by simpa using hz⟩

theorem w609725 (hp : p.Prime) {z w : K} (hz : z ∈ w765278 (K := K) p) (hw : w ∈ w765278 (K := K) p) :
    z + w ∈ w765278 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, w351557⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z + w) = (c : K) * ((b : K) * z) + (b : K) * ((c : K) * w) := by
    push_cast; ring
  rw [this]
  exact add_mem (mul_mem (Subalgebra.natCast_mem _ c) hbz) (mul_mem (Subalgebra.natCast_mem _ b) w351557)

theorem w002417 (hp : p.Prime) {z w : K} (hz : z ∈ w765278 (K := K) p) (hw : w ∈ w765278 (K := K) p) :
    z * w ∈ w765278 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, w351557⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z * w) = ((b : K) * z) * ((c : K) * w) := by push_cast; ring
  rw [this]; exact mul_mem hbz w351557

theorem w936828 {z : K} (hz : z ∈ w765278 (K := K) p) : -z ∈ w765278 (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  exact ⟨b, hb, by rw [mul_neg]; exact neg_mem hbz⟩

theorem w457909 (hp : p.Prime) {z w : K} (hz : z ∈ w765278 (K := K) p) (hw : w ∈ w765278 (K := K) p) :
    z - w ∈ w765278 (K := K) p := by
  rw [sub_eq_add_neg]; exact w609725 hp hz (w936828 hw)

theorem w581947 (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ w765278 (K := K) p) :
    ∑ i ∈ s, f i ∈ w765278 (K := K) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w656284 hp (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact w609725 hp (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w449722 [CharZero K] (hp : p.Prime) (q : ℚ) (hq : algebraMap ℚ K q ∈ w765278 (K := K) p) : ¬ p ∣ q.den := by
  obtain ⟨b, hb, hbq⟩ := hq
  have w055743 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
  have h1 : IsIntegral ℤ ((b : ℚ) * q) := by
    have : algebraMap ℚ K ((b : ℚ) * q) = (b : K) * algebraMap ℚ K q := by simp
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((b : ℚ) * q)) := by
      rw [this]; exact (mem_integralClosure_iff ℤ K).mp hbq
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hq : q = (t : ℚ) / (b : ℚ) := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast w055743
    rw [eq_div_iff hb']; simp at ht; rw [ht]; ring
  intro hpd
  have hd : ((q.den : ℤ)) ∣ (b : ℤ) := by
    have e : (t : ℚ) / (b : ℚ) = Rat.divInt t (b : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [hq, e]
    exact Rat.den_dvd t b
  exact hb (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpd).trans hd))

end w765278

section Norm
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}

theorem w069630 (σ : K ≃ₐ[ℚ] K) {a : K} (ha : a ∈ integralClosure ℤ K) :
    σ a ∈ integralClosure ℤ K := by
  rw [mem_integralClosure_iff] at *
  exact ha.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)

theorem w216508 (hp : p.Prime) (m : ℤ) {a : K} (ha : a ∈ integralClosure ℤ K) :
    (1 + ((p : K) * m) * a) ≠ 0 ∧ (1 + ((p : K) * m) * a)⁻¹ ∈ w765278 (K := K) p := by
  classical
  set s : K := (p : K) * m with hs
  set u : K := 1 + s * a with hu
  have w939158 : s ∈ integralClosure ℤ K := mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m)
  have w455039 : u ∈ integralClosure ℤ K := add_mem (one_mem _) (mul_mem w939158 ha)
  have hσ : ∀ σ : K ≃ₐ[ℚ] K, σ u = 1 + s * σ a := by intro σ; simp [hu, hs, map_add, map_mul]
  have w728137 : ∀ T : Finset (K ≃ₐ[ℚ] K), ∃ y ∈ integralClosure ℤ K, ∏ σ ∈ T, σ u = 1 + s * y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert τ T hτ ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨τ a + y + s * τ a * y, add_mem (add_mem (w069630 τ ha) hy)
        (mul_mem (mul_mem w939158 (w069630 τ ha)) hy), ?_⟩
      rw [Finset.prod_insert hτ, e, hσ]; ring
  obtain ⟨y, hy, hN⟩ := w728137 Finset.univ
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ u) = 1 + s * y :=
    (Algebra.norm_eq_prod_automorphisms ℚ u).trans hN
  set q := Algebra.norm ℚ u with w072005
  have w859421 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w094685 : IsIntegral ℤ ((q - 1) / p) := by
    have e : algebraMap ℚ K ((q - 1) / p) = (m : K) * y := by
      rw [map_div₀, map_sub, hnorm, map_one, map_natCast, hs]
      field_simp; ring
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((q - 1) / p)) := by
      rw [e]; exact (mem_integralClosure_iff ℤ K).mp (mul_mem (Subalgebra.intCast_mem _ m) hy)
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp w094685
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set z : ℤ := 1 + p * t with hz
  have hqt : q = (z : ℚ) := by
    simp only [algebraMap_int_eq, eq_intCast] at ht
    rw [hz]; push_cast; rw [ht]; field_simp; ring
  have hnd : ¬ (p : ℤ) ∣ z := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right (p : ℤ) t)).mp h
    have := Int.le_of_dvd one_pos h1
    have := hp.two_le
    omega
  have w190203 : q ≠ 0 := by
    intro h0; rw [hqt] at h0; apply hnd
    have : z = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hu0 : u ≠ 0 := by
    intro h0
    have : algebraMap ℚ K q = 0 := by
      rw [w072005, Algebra.norm_eq_prod_automorphisms]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0])
    exact w190203 ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp this)
  refine ⟨hu0, z.natAbs, fun h => hnd (Int.natCast_dvd.mpr h), ?_⟩
  have w679984 : algebraMap ℚ K q = u * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u := by
    rw [w072005, Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]; rfl
  have hI : ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u ∈ integralClosure ℤ K :=
    prod_mem fun σ _ => w069630 σ w455039
  have w769612 : algebraMap ℚ K q = (z : K) := by rw [hqt]; simp
  have e1 : ((z.natAbs : ℕ) : K) = ((|z| : ℤ) : K) := by rw [← Int.natCast_natAbs]; simp
  rcases abs_choice z with h | h <;> rw [e1, h]
  · rw [← w769612, w679984, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact hI
  · push_cast; rw [← w769612, w679984, neg_mul, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact neg_mem hI

theorem w217259 {z : K} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    z ^ NumberField.Units.torsionOrder K = 1 := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)
  let w : NumberField.RingOfIntegers K := ⟨z, hi⟩
  have hw : w ^ m = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow,
      map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact hz
  let v : (NumberField.RingOfIntegers K)ˣ := Units.ofPowEqOne w m hw hm.ne'
  have w573381 : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨m, hm, Units.pow_ofPowEqOne _ _⟩
  have h1 := NumberField.Units.pow_torsionOrder_eq_one (K := K) w573381
  have h2 : w ^ NumberField.Units.torsionOrder K = 1 := by
    have := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one] at this
  have h3 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h2
  rw [map_pow, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h3
  exact h3

end Norm

section w840385
variable {K : Type} [Field K]

theorem w146961 {G : Type} [Fintype G] [DecidableEq G] (a : G → K) (ha : Function.Injective a)
    (ha0 : ∀ σ, a σ ≠ 0) (k : G → ℤ) (w118748 : G) (hk : k w118748 ≠ 0) :
    ∃ T : Finset K, ∀ s : K, (∀ σ, 1 + s * a σ ≠ 0) → ∏ σ, (1 + s * a σ) ^ (k σ) = 1 → s ∈ T := by
  classical
  set w728383 : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (k σ).toNat
  set Pm : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (-k σ).toNat
  set w575353 : K := -(a w118748)⁻¹
  have hr0 : 1 + w575353 * a w118748 = 0 := by simp [w575353, ha0 w118748]
  have w222182 : ∀ σ, σ ≠ w118748 → 1 + w575353 * a σ ≠ 0 := by
    intro σ hσ h
    apply hσ; apply ha
    have : a σ = a w118748 := by
      have h0 := ha0 w118748
      simp only [w575353, neg_mul] at h
      field_simp at h
      linear_combination -h
    exact this
  have w713276 : w728383 - Pm ≠ 0 := by
    intro h
    have e := congrArg (eval w575353) h
    simp only [eval_sub, eval_zero, sub_eq_zero, w728383, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul,
      eval_X, eval_C] at e
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have w617143 : ∏ σ, (1 + w575353 * a σ) ^ (-k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ w118748) (by rw [hr0]; exact zero_pow (by omega))
      have w020316 : ∏ σ, (1 + w575353 * a σ) ^ (k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = w118748
        · subst hσ; rw [show (k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (w222182 σ hσ)
      exact w020316 (e.trans w617143)
    · have w617143 : ∏ σ, (1 + w575353 * a σ) ^ (k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ w118748) (by rw [hr0]; exact zero_pow (by omega))
      have w020316 : ∏ σ, (1 + w575353 * a σ) ^ (-k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = w118748
        · subst hσ; rw [show (-k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (w222182 σ hσ)
      exact w020316 (e.symm.trans w617143)
  refine ⟨(w728383 - Pm).roots.toFinset, fun s hs h1 => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots w713276, IsRoot, eval_sub, sub_eq_zero]
  have hz : ∀ σ, (1 + s * a σ) ^ (k σ) = (1 + s * a σ) ^ (k σ).toNat * ((1 + s * a σ) ^ (-k σ).toNat)⁻¹ := by
    intro σ
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (k σ)]
    rw [zpow_sub₀ (hs σ), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [Finset.prod_congr rfl (fun σ _ => hz σ), Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h1
  have hm0 : ∏ σ, (1 + s * a σ) ^ (-k σ).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hs σ)
  rw [mul_inv_eq_one₀ hm0] at h1
  simp only [w728383, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_X, eval_C]
  exact h1

end w840385
end

section
open Polynomial

section w796369
variable {K : Type} [Field K] [DecidableEq K]

def w407988 (w122350 : Finset K) (ν : K) : K := ∏ μ ∈ w122350.erase ν, (ν - μ)
def v921748 (w122350 : Finset K) (ν : K) : K[X] := ∏ μ ∈ w122350.erase ν, (X - C μ)
def w034678 (w122350 : Finset K) (c : K → K) : K[X] := 1 + ∑ ν ∈ w122350, C ((c ν - 1) * (w407988 w122350 ν)⁻¹) * v921748 w122350 ν

variable {w122350 : Finset K}

theorem w621255 {ν : K} : w407988 w122350 ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun μ hμ => sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm

theorem w394450 (ν ν' : K) : (v921748 w122350 ν).eval ν' = ∏ μ ∈ w122350.erase ν, (ν' - μ) := by
  simp [v921748, eval_prod]

theorem w972816 (ν : K) : (v921748 w122350 ν).eval ν = w407988 w122350 ν := by rw [w394450]; rfl

theorem w492682 {ν ν' : K} (hν' : ν' ∈ w122350) (h : ν' ≠ ν) : (v921748 w122350 ν).eval ν' = 0 := by
  rw [w394450]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hν'⟩) (sub_self _)

theorem w615096 (c : K → K) {ν' : K} (hν' : ν' ∈ w122350) : (w034678 w122350 c).eval ν' = c ν' := by
  simp only [w034678, eval_add, eval_one, eval_finset_sum, eval_mul, eval_C]
  rw [Finset.sum_eq_single ν']
  · rw [w972816]; have := w621255 (w122350 := w122350) (ν := ν'); field_simp; ring
  · intro ν _ w713276; rw [w492682 hν' (Ne.symm w713276), mul_zero]
  · intro h; exact absurd hν' h

theorem w511162 (σ : K ≃+* K) (w976298 : ∀ ν, ν ∈ w122350 ↔ σ ν ∈ w122350) (ν : K) :
    (v921748 w122350 ν).map (σ : K →+* K) = v921748 w122350 (σ ν) := by
  simp only [v921748, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (w976298 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [w976298]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem w161880 (σ : K ≃+* K) (w976298 : ∀ ν, ν ∈ w122350 ↔ σ ν ∈ w122350) (ν : K) : σ (w407988 w122350 ν) = w407988 w122350 (σ ν) := by
  simp only [w407988, map_prod, map_sub]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (w976298 μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [w976298]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem w269075 (σ : K ≃+* K) (w976298 : ∀ ν, ν ∈ w122350 ↔ σ ν ∈ w122350) (c : K → K)
    (hc : ∀ ν ∈ w122350, σ (c ν) = c (σ ν)) : (w034678 w122350 c).map (σ : K →+* K) = w034678 w122350 c := by
  simp only [w034678, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul, map_C]
  congr 1
  refine Finset.sum_nbij' (fun ν => σ ν) (fun ν => σ.symm ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; exact (w976298 ν).mp hν
  · intro ν hν; rw [w976298]; simpa using hν
  · intro ν _; simp
  · intro ν _; simp
  · intro ν hν
    rw [w511162 σ w976298]
    congr 2
    simp only [RingEquiv.coe_toRingHom, map_mul, map_sub, map_one, map_inv₀, hc ν hν, w161880 σ w976298]

theorem w799552 (w976298 : ∀ μ ∈ w122350, μ ∈ integralClosure ℤ K) (ν : K) :
    v921748 w122350 ν ∈ Polynomial.lifts (algebraMap (integralClosure ℤ K) K) := by
  refine Subsemiring.prod_mem _ fun μ hμ => ?_
  exact Polynomial.mem_lifts _ |>.mpr ⟨X - C ⟨μ, w976298 μ (Finset.mem_of_mem_erase hμ)⟩, by simp⟩

end w796369
end

section
open Polynomial
variable {K : Type} [Field K]

theorem w591109 [Algebra ℚ K] [FiniteDimensional ℚ K] (S : Finset K) (hS : (0 : K) ∉ S) :
    ∃ ℓ : K →ₗ[ℚ] ℚ, ∀ x ∈ S, ℓ x ≠ 0 := by
  classical
  let b := Module.finBasis ℚ K
  let P : K → ℚ[X] := fun x => ∑ i, C (b.repr x i) * X ^ (i : ℕ)
  have hP : ∀ x ∈ S, P x ≠ 0 := by
    intro x hx h
    apply hS
    have hr : b.repr x = 0 := by
      ext i
      have h2 := congrArg (fun q : ℚ[X] => q.coeff (i : ℕ)) h
      simp only [P, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at h2
      rw [Finset.sum_eq_single i] at h2
      · simpa using h2
      · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
      · intro h3; exact absurd (Finset.mem_univ i) h3
    have hx0 : x = 0 := b.repr.injective (hr.trans (map_zero _).symm)
    rw [hx0] at hx; exact hx
  have w728137 : ∏ x ∈ S, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((∏ x ∈ S, P x).roots.toFinset)
  refine ⟨∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i, fun x hx h0 => ht ?_⟩
  have w000881 : (∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i) x = (P x).eval t := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Multiset.mem_toFinset, mem_roots w728137, IsRoot, eval_prod]
  exact Finset.prod_eq_zero hx (by rw [← w000881]; exact h0)

theorem w878083 (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨k * q.num, ?_⟩
  push_cast
  calc (q.den : ℚ) * k * q = k * (q.den * (q.num / q.den)) := by rw [Rat.num_div_den]; ring
    _ = k * q.num := by field_simp

theorem w732552 [Algebra ℚ K] [FiniteDimensional ℚ K] (w122350 : Finset K) :
    ∃ e : K → ℤ, e 0 = 0 ∧ (∀ x ∈ w122350, ∀ y ∈ w122350, x + y ∈ w122350 → e (x + y) = e x + e y) ∧
      (∀ x ∈ w122350, x ≠ 0 → e x ≠ 0) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := w591109 (w122350.erase 0) (by simp)
  set N : ℕ := ∏ x ∈ w122350, (ℓ x).den with hN
  have w595136 : (N : ℚ) ≠ 0 := by
    have : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (ℓ x).den_pos.ne'
    exact_mod_cast this
  set w336998 : K →ₗ[ℚ] ℚ := (N : ℚ) • ℓ with w534591
  have hcast : ∀ x ∈ w122350, ((⌊w336998 x⌋ : ℤ) : ℚ) = w336998 x := fun x hx => by
    obtain ⟨z, hz⟩ := w878083 (ℓ x) N (Finset.dvd_prod_of_mem _ hx)
    have : w336998 x = z := by simp only [w534591, LinearMap.smul_apply, smul_eq_mul]; exact hz
    rw [this, Int.floor_intCast]
  refine ⟨fun x => ⌊w336998 x⌋, by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcast _ hxy, hcast _ hx, hcast _ hy, map_add]
  · intro x hx hx0 h
    have h1 := hcast x hx
    simp only [h, Int.cast_zero] at h1
    have h2 : (N : ℚ) * ℓ x = 0 := by
      have : w336998 x = (N : ℚ) * ℓ x := by simp [w534591]
      rw [← this, ← h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact w595136 h3
    · exact hℓ x (Finset.mem_erase.mpr ⟨hx0, hx⟩) h3

theorem w288477 [NumberField K] :
    ∃ x0 ∈ integralClosure ℤ K, x0 ≠ 0 ∧ Function.Injective (fun σ : K ≃ₐ[ℚ] K => σ x0) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have w855606 : ∀ σ τ : K ≃ₐ[ℚ] K, σ α = τ α → σ = τ := by
    intro σ τ h
    have key := IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ) (E := K) (K := K)
      (S := (⊤ : IntermediateField ℚ K)) (s := {α}) (hS := hα.symm)
      (φ₁ := (σ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (φ₂ := (τ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (h := fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; simpa using h)
    ext x
    have := AlgHom.congr_fun key ⟨x, IntermediateField.mem_top⟩
    simpa using this
  have halg : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy0, hyI⟩ := halg.exists_integral_multiple
  by_cases hα0 : α = 0
  · exact ⟨1, one_mem _, one_ne_zero, fun σ τ _ => w855606 σ τ (by simp [hα0])⟩
  · refine ⟨y • α, (mem_integralClosure_iff ℤ K).mpr hyI, smul_ne_zero hy0 hα0, fun σ τ h => w855606 σ τ ?_⟩
    simp only [map_zsmul] at h
    exact smul_right_injective K hy0 h

section NF
variable [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem w091357 (w122350 : Finset K) (hint : ∀ ν ∈ w122350, ν ∈ integralClosure ℤ K) :
    ∃ w109557 : ℤ, w109557 ≠ 0 ∧ ∀ ν ∈ w122350, (w109557 : K) * (w407988 w122350 ν)⁻¹ ∈ integralClosure ℤ K := by
  classical
  have w211852 : ∀ ν ∈ w122350, w407988 w122350 ν ∈ integralClosure ℤ K := fun ν hν =>
    prod_mem fun μ hμ => sub_mem (hint ν hν) (hint μ (Finset.mem_of_mem_erase hμ))
  set P := ∏ ν ∈ w122350, w407988 w122350 ν with w799076
  have w903072 : P ∈ integralClosure ℤ K := prod_mem w211852
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => w621255
  have hnI : IsIntegral ℤ (Algebra.norm ℚ P) := Algebra.isIntegral_norm ℚ ((mem_integralClosure_iff ℤ K).mp w903072)
  obtain ⟨w109557, hD0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
  have e : (w109557 : K) = P * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P := by
    have h1 := Algebra.norm_eq_prod_automorphisms ℚ P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hD0] at h1
    simpa using h1
  refine ⟨w109557, ?_, fun ν hν => ?_⟩
  · intro h
    rw [h] at hD0
    exact hP0 (by simpa using hD0.symm)
  · have w188036 : P = w407988 w122350 ν * ∏ μ ∈ w122350.erase ν, w407988 w122350 μ := (Finset.mul_prod_erase _ _ hν).symm
    have w713276 : w407988 w122350 ν ≠ 0 := w621255
    rw [e]
    have : P * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) * (w407988 w122350 ν)⁻¹ =
        (∏ μ ∈ w122350.erase ν, w407988 w122350 μ) * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) := by
      nth_rewrite 1 [w188036]; field_simp
    rw [this]
    exact mul_mem (prod_mem fun μ hμ => w211852 μ (Finset.mem_of_mem_erase hμ))
      (prod_mem fun σ _ => w069630 σ w903072)

end NF

section w767388
variable (p : ℕ) (s : K)
def w767388 (z : K) : Prop :=
  z ≠ 0 ∧ (∃ r ∈ w765278 (K := K) p, z = 1 + s * r) ∧ ∃ r ∈ w765278 (K := K) p, z⁻¹ = 1 + s * r
variable {p s}
theorem w733462 (hp : p.Prime) : w767388 p s (1 : K) :=
  ⟨one_ne_zero, ⟨0, w656284 hp (zero_mem _), by simp⟩, ⟨0, w656284 hp (zero_mem _), by simp⟩⟩
theorem w739556 (hp : p.Prime) (hs : s ∈ w765278 (K := K) p) {z w : K} (hz : w767388 p s z) (hw : w767388 p s w) :
    w767388 p s (z * w) := by
  obtain ⟨w333658, ⟨a, ha, w986238⟩, ⟨a', ha', ea'⟩⟩ := hz
  obtain ⟨hw0, ⟨b, hb, w779527⟩, ⟨b', hb', eb'⟩⟩ := hw
  refine ⟨mul_ne_zero w333658 hw0, ⟨a + b + s * a * b, ?_, ?_⟩, ⟨a' + b' + s * a' * b', ?_, ?_⟩⟩
  · exact w609725 hp (w609725 hp ha hb) (w002417 hp (w002417 hp hs ha) hb)
  · rw [w986238, w779527]; ring
  · exact w609725 hp (w609725 hp ha' hb') (w002417 hp (w002417 hp hs ha') hb')
  · rw [mul_inv, ea', eb']; ring
theorem w560699 {z : K} (hz : w767388 p s z) : w767388 p s z⁻¹ := by
  obtain ⟨w333658, h1, h2⟩ := hz
  exact ⟨inv_ne_zero w333658, h2, by rw [inv_inv]; exact h1⟩
theorem w773007 (hp : p.Prime) (hs : s ∈ w765278 (K := K) p) {z : K} (hz : w767388 p s z) (k : ℕ) :
    w767388 p s (z ^ k) := by
  induction k with
  | zero => simpa using w733462 hp
  | succ k ih => rw [pow_succ]; exact w739556 hp hs ih hz
theorem w352703 (hp : p.Prime) (hs : s ∈ w765278 (K := K) p) {z : K} (hz : w767388 p s z) (k : ℤ) :
    w767388 p s (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using w773007 hp hs hz m
  · rw [zpow_neg, zpow_natCast]; exact w560699 (w773007 hp hs hz m)
theorem w572032 (hp : p.Prime) (hs : s ∈ w765278 (K := K) p) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, w767388 p s (f i)) : w767388 p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w733462 hp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact w739556 hp hs (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end w767388
end

section Char
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem w026856 {p : ℕ} (hp : p.Prime) (w122350 : Finset K) (h0 : (0 : K) ∈ w122350)
    (hint : ∀ ν ∈ w122350, ν ∈ integralClosure ℤ K)
    (hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ w122350 ↔ σ ν ∈ w122350) :
    ∃ c : K → K, c 0 = 1 ∧ (∀ ν ∈ w122350, c ν ≠ 0) ∧ (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ w122350, σ (c ν) = c (σ ν)) ∧
      (∀ a ∈ w122350, ∀ b ∈ w122350, a + b ∈ w122350 → c (a + b) = c a * c b) ∧
      (∀ ν ∈ w122350, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) ∧
      (∀ ν ∈ w122350, (c ν - 1) * (w407988 w122350 ν)⁻¹ ∈ w765278 (K := K) p ∧ ((c ν)⁻¹ - 1) * (w407988 w122350 ν)⁻¹ ∈ w765278 (K := K) p) := by
  classical
  obtain ⟨e, he0, w081924, w713276⟩ := w732552 w122350
  obtain ⟨x0, w953241, w059461, hinj⟩ := w288477 (K := K)
  obtain ⟨w109557, w392105, hD0⟩ := w091357 w122350 hint
  have hW : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos (K := K)
  have hT : ∀ ν ∈ w122350.erase 0, ∃ T : Finset K, ∀ s : K, (∀ σ : K ≃ₐ[ℚ] K, 1 + s * σ x0 ≠ 0) →
      ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 → s ∈ T := by
    intro ν hν
    obtain ⟨w221587, w755423⟩ := Finset.mem_erase.mp hν
    exact w146961 (fun σ : K ≃ₐ[ℚ] K => σ x0) hinj (fun σ => (map_ne_zero σ).mpr w059461)
      (fun σ => (NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) 1
      (mul_ne_zero (by exact_mod_cast hW.ne') (by simpa using w713276 ν w755423 w221587))
  choose! T w061528 using hT
  have w859421 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w426507 : Function.Injective (fun j : ℕ => (p : K) * ((w109557 * (j : ℤ) : ℤ) : K)) := by
    intro j j' h
    have h1 : ((w109557 * (j : ℤ) : ℤ) : K) = ((w109557 * (j' : ℤ) : ℤ) : K) := mul_left_cancel₀ w859421 h
    have h2 : w109557 * (j : ℤ) = w109557 * (j' : ℤ) := Int.cast_injective h1
    exact_mod_cast mul_left_cancel₀ w392105 h2
  obtain ⟨_, ⟨j, rfl⟩, w496850⟩ :=
    Set.Infinite.exists_notMem_finset (Set.infinite_range_of_injective w426507) ((w122350.erase 0).biUnion T)
  set m : ℤ := w109557 * (j : ℤ) with hm
  set s : K := (p : K) * (m : K) with hs
  have w831213 : ∀ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ≠ 0 ∧ (1 + s * σ x0)⁻¹ ∈ w765278 (K := K) p :=
    fun σ => w216508 hp m (w069630 σ w953241)
  have w048101 : s ∈ w765278 (K := K) p :=
    w656284 hp (mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m))
  have w926297 : ∀ σ : K ≃ₐ[ℚ] K, w767388 p s (1 + s * σ x0) := by
    intro σ
    obtain ⟨h1, h2⟩ := w831213 σ
    refine ⟨h1, ⟨σ x0, w656284 hp (w069630 σ w953241), rfl⟩,
      ⟨-(σ x0) * (1 + s * σ x0)⁻¹, w002417 hp (w936828 (w656284 hp (w069630 σ w953241))) h2, ?_⟩⟩
    field_simp; ring
  let c : K → K := fun ν => ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ e (σ⁻¹ ν)
  have w407607 : ∀ ν, w767388 p s (c ν) := fun ν =>
    w572032 hp w048101 _ _ fun σ _ => w352703 hp w048101 (w926297 σ) _
  refine ⟨c, ?_, fun ν _ => (w407607 ν).1, ?_, ?_, ?_, ?_⟩
  · simp [c, he0]
  · intro τ ν hν
    simp only [c, map_prod, map_zpow₀]
    have h1 : ∀ σ : K ≃ₐ[ℚ] K, τ (1 + s * σ x0) = 1 + s * (τ * σ) x0 := by
      intro σ; simp [hs, AlgEquiv.mul_apply]
    have hinv : ∀ σ : K ≃ₐ[ℚ] K, (τ * σ)⁻¹ (τ ν) = σ⁻¹ ν := by
      intro σ
      rw [mul_inv_rev, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply τ⁻¹ τ, inv_mul_cancel, AlgEquiv.one_apply]
    simp only [h1]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rw [Equiv.coe_mulLeft, hinv])
  · intro a ha b hb hab
    simp only [c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_add, w081924 _ ((hstab σ⁻¹ a).mp ha) _ ((hstab σ⁻¹ b).mp hb)
      (by rw [← map_add]; exact (hstab σ⁻¹ _).mp hab), zpow_add₀ (w831213 σ).1]
  · intro ν hν w221587 k hk w462571
    have w537358 : c ν ^ NumberField.Units.torsionOrder K = 1 := w217259 hk w462571
    have hν' : ν ∈ w122350.erase 0 := Finset.mem_erase.mpr ⟨w221587, hν⟩
    have w728137 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 := by
      have e1 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) =
          c ν ^ NumberField.Units.torsionOrder K := by
        simp only [c, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun σ _ => ?_
        rw [mul_comm (NumberField.Units.torsionOrder K : ℤ), zpow_mul, zpow_natCast]
      rw [e1, w537358]
    exact w496850 (Finset.mem_biUnion.mpr ⟨ν, hν', w061528 ν hν' s (fun σ => (w831213 σ).1) w728137⟩)
  · intro ν hν
    obtain ⟨_, ⟨r, hr, w485201⟩, ⟨r', hr', w531925⟩⟩ := w407607 ν
    have hD : (w109557 : K) * (w407988 w122350 ν)⁻¹ ∈ w765278 (K := K) p := w656284 hp (hD0 ν hν)
    have key : ∀ r ∈ w765278 (K := K) p, (s * r) * (w407988 w122350 ν)⁻¹ ∈ w765278 (K := K) p := by
      intro r hr
      have : (s * r) * (w407988 w122350 ν)⁻¹ = ((p : K) * (j : K)) * r * ((w109557 : K) * (w407988 w122350 ν)⁻¹) := by
        rw [hs, hm]; push_cast; ring
      rw [this]
      exact w002417 hp (w002417 hp (w656284 hp (mul_mem (Subalgebra.natCast_mem _ p)
        (Subalgebra.natCast_mem _ j))) hr) hD
    constructor
    · rw [w485201, add_sub_cancel_left]; exact key r hr
    · rw [w531925, add_sub_cancel_left]; exact key r' hr'

end Char

section Mat
open Polynomial Matrix
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem w754706 (b : K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : (b • M) *ᵥ v = b • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem w035971 (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (v : Fin n → K) (κ : K)
    (h : A *ᵥ v = κ • v) : aeval A P *ᵥ v = P.eval κ • v := by
  have hk : ∀ k : ℕ, (A ^ k) *ᵥ v = κ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, eval_monomial]
    rw [w754706, hk, smul_smul]

def w435135 (w122350 : Finset K) (ν : K) : K[X] := C (w407988 w122350 ν)⁻¹ * v921748 w122350 ν

theorem w476230 {w122350 : Finset K} {ν ν' : K} (hν' : ν' ∈ w122350) :
    (w435135 w122350 ν).eval ν' = if ν' = ν then 1 else 0 := by
  unfold w435135
  split_ifs with h
  · subst h; rw [eval_mul, eval_C, w972816]; exact inv_mul_cancel₀ w621255
  · rw [eval_mul, w492682 hν' h, mul_zero]

variable (A : Matrix (Fin n) (Fin n) K) (Ω w122350 : Finset K)
  (w512847 : ∀ P : K[X], (∀ ν ∈ Ω, P.eval ν = 0) → aeval A P = 0) (hsub : Ω ⊆ w122350)
include w512847 hsub

theorem w717724 : ∑ ν ∈ w122350, aeval A (w435135 w122350 ν) = 1 := by
  have h := w512847 (∑ ν ∈ w122350, w435135 w122350 ν - 1) (fun ν' hν' => by
    rw [eval_sub, eval_finset_sum, eval_one, Finset.sum_congr rfl (fun ν _ => w476230 (hsub hν')),
      Finset.sum_ite_eq w122350 ν' (fun _ => (1 : K)), if_pos (hsub hν'), sub_self])
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

theorem w269025 (P : K[X]) {ν : K} (hν : ν ∈ w122350) :
    aeval A P * aeval A (w435135 w122350 ν) = P.eval ν • aeval A (w435135 w122350 ν) := by
  have h := w512847 ((P - C (P.eval ν)) * w435135 w122350 ν) (fun ν' hν' => by
    rw [eval_mul, w476230 (hsub hν')]
    split_ifs with h
    · subst h; simp
    · simp)
  rw [map_mul, map_sub, aeval_C, sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at h
  exact h

theorem w009697 (x : Fin n → K) : x = ∑ ν ∈ w122350, aeval A (w435135 w122350 ν) *ᵥ x := by
  rw [← Matrix.sum_mulVec, w717724 A Ω w122350 w512847 hsub, Matrix.one_mulVec]

theorem w736829 (P : K[X]) {ν : K} (hν : ν ∈ w122350) (x : Fin n → K) :
    aeval A P *ᵥ (aeval A (w435135 w122350 ν) *ᵥ x) = P.eval ν • (aeval A (w435135 w122350 ν) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, w269025 A Ω w122350 w512847 hsub P hν, w754706]

theorem w361451 {ν : K} (hν : ν ∈ w122350) (x : Fin n → K) :
    A *ᵥ (aeval A (w435135 w122350 ν) *ᵥ x) = ν • (aeval A (w435135 w122350 ν) *ᵥ x) := by
  have := w736829 A Ω w122350 w512847 hsub X hν x
  simpa using this

theorem w458921 {w : Fin n → K} {κ : K} (hw : A *ᵥ w = κ • w) (hκ : κ ∉ Ω) : w = 0 := by
  have h := w512847 (∏ ν ∈ Ω, (X - C ν)) (fun ν hν => by
    rw [eval_prod]; exact Finset.prod_eq_zero hν (by simp))
  have h2 := w035971 A (∏ ν ∈ Ω, (X - C ν)) w κ hw
  rw [h, Matrix.zero_mulVec, eval_prod] at h2
  have w713276 : ∏ ν ∈ Ω, eval κ (X - C ν) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ν hν; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun e => hκ (e ▸ hν))
  exact (smul_eq_zero.mp h2.symm).resolve_left w713276

theorem w722933 (c : K → K) (hmul : ∀ a ∈ w122350, ∀ b ∈ w122350, a + b ∈ Ω → c (a + b) = c a * c b)
    (w059037 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (w197245 : ∀ x y, A *ᵥ w059037 x y = w059037 (A *ᵥ x) y + w059037 x (A *ᵥ y)) (x y : Fin n → K) :
    aeval A (w034678 w122350 c) *ᵥ w059037 x y = w059037 (aeval A (w034678 w122350 c) *ᵥ x) (aeval A (w034678 w122350 c) *ᵥ y) := by
  set θ := aeval A (w034678 w122350 c)
  set π := fun ν => aeval A (w435135 w122350 ν)
  have hx := w009697 A Ω w122350 w512847 hsub x
  have hy := w009697 A Ω w122350 w512847 hsub y
  have hθπ : ∀ ν ∈ w122350, ∀ z, θ *ᵥ (π ν *ᵥ z) = c ν • (π ν *ᵥ z) := by
    intro ν hν z; rw [w736829 A Ω w122350 w512847 hsub _ hν, w615096 c hν]
  have term : ∀ a ∈ w122350, ∀ b ∈ w122350, θ *ᵥ w059037 (π a *ᵥ x) (π b *ᵥ y) = (c a * c b) • w059037 (π a *ᵥ x) (π b *ᵥ y) := by
    intro a ha b hb
    have hw : A *ᵥ w059037 (π a *ᵥ x) (π b *ᵥ y) = (a + b) • w059037 (π a *ᵥ x) (π b *ᵥ y) := by
      rw [w197245, w361451 A Ω w122350 w512847 hsub ha, w361451 A Ω w122350 w512847 hsub hb, map_smul, LinearMap.smul_apply,
        map_smul, add_smul]
    by_cases hab : a + b ∈ Ω
    · rw [w035971 A _ _ _ hw, w615096 c (hsub hab), hmul a ha b hb hab]
    · rw [w458921 A Ω w122350 w512847 hsub hw hab]; simp
  have w747341 : ∀ f g : K → Fin n → K, w059037 (∑ a ∈ w122350, f a) (∑ b ∈ w122350, g b) = ∑ a ∈ w122350, ∑ b ∈ w122350, w059037 (f a) (g b) := by
    intro f g
    rw [show w059037 (∑ a ∈ w122350, f a) = ∑ a ∈ w122350, w059037 (f a) from map_sum w059037 f w122350, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => map_sum (w059037 (f a)) g w122350
  have e1 : θ *ᵥ w059037 x y = ∑ a ∈ w122350, ∑ b ∈ w122350, (c a * c b) • w059037 (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [w747341, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun b hb => term a ha b hb
  have e2 : w059037 (θ *ᵥ x) (θ *ᵥ y) = ∑ a ∈ w122350, ∑ b ∈ w122350, (c a * c b) • w059037 (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, w747341]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hθπ a ha, hθπ b hb, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [e1, e2]

theorem w152317 (c : K → K) (hc : ∀ ν ∈ w122350, c ν ≠ 0) :
    aeval A (w034678 w122350 c) * aeval A (w034678 w122350 (fun ν => (c ν)⁻¹)) = 1 := by
  have h := w512847 (w034678 w122350 c * w034678 w122350 (fun ν => (c ν)⁻¹) - 1) (fun ν hν => by
    rw [eval_sub, eval_mul, w615096 c (hsub hν), w615096 _ (hsub hν), eval_one,
      mul_inv_cancel₀ (hc ν (hsub hν)), sub_self])
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at h

theorem w852767 (c : K → K) (h0 : (0 : K) ∈ w122350) (hc0 : c 0 = 1)
    (w432456 : ∀ ν ∈ w122350, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) (k : ℕ) (hk : 0 < k) (a : Fin n → K) :
    aeval A (w034678 w122350 c) ^ k *ᵥ a = a ↔ A *ᵥ a = 0 := by
  constructor
  · intro h
    have hπ : ∀ μ ∈ w122350, μ ≠ 0 → aeval A (w435135 w122350 μ) *ᵥ a = 0 := by
      intro μ hμ hμ0
      have e1 : aeval A (w435135 w122350 μ) * aeval A (w034678 w122350 c) ^ k = (c μ) ^ k • aeval A (w435135 w122350 μ) := by
        rw [← map_pow, ← map_mul, mul_comm, map_mul, w269025 A Ω w122350 w512847 hsub _ hμ, eval_pow, w615096 c hμ]
      have e2 := congrArg (fun M => M *ᵥ a) e1
      simp only [← Matrix.mulVec_mulVec, h, w754706] at e2
      have w694113 : ((c μ) ^ k - 1) • (aeval A (w435135 w122350 μ) *ᵥ a) = 0 := by rw [sub_smul, one_smul, ← e2, sub_self]
      exact (smul_eq_zero.mp w694113).resolve_left (sub_ne_zero.mpr (w432456 μ hμ hμ0 k hk))
    have ha : a = aeval A (w435135 w122350 0) *ᵥ a := by
      conv_lhs => rw [w009697 A Ω w122350 w512847 hsub a]
      rw [Finset.sum_eq_single (0 : K)]
      · intro μ hμ hμ0; exact hπ μ hμ hμ0
      · intro h; exact absurd h0 h
    rw [ha, w361451 A Ω w122350 w512847 hsub h0, zero_smul]
  · intro h
    have h1 : aeval A (w034678 w122350 c) *ᵥ a = a := by
      rw [w035971 A _ a 0 (by rw [h, zero_smul]), w615096 c h0, hc0, one_smul]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

end Mat

section Core
open Polynomial Matrix
variable {n : ℕ}

theorem w226735 {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) :
    (Algebra.ofId ℚ K).mapMatrix A = A.map (algebraMap ℚ K) := by
  ext i j; simp

theorem w777478 {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) (q : ℚ[X]) :
    aeval (A.map (algebraMap ℚ K)) (q.map (algebraMap ℚ K)) = (aeval A q).map (algebraMap ℚ K) := by
  rw [aeval_map_algebraMap, ← w226735, Polynomial.aeval_algHom_apply, w226735]

theorem w090099 {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) ℚ)
    (hsep : (minpoly ℚ A).Separable) (w749051 : Splits ((minpoly ℚ A).map (algebraMap ℚ K))) :
    ∀ P : K[X], (∀ ν ∈ ((minpoly ℚ A).map (algebraMap ℚ K)).roots.toFinset, P.eval ν = 0) →
      aeval (A.map (algebraMap ℚ K)) P = 0 := by
  set w413455 := (minpoly ℚ A).map (algebraMap ℚ K) with hfK
  have w295639 : w413455.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral A)).map _
  have hnd : w413455.roots.Nodup := nodup_roots hsep.map
  have w728137 : w413455 = (w413455.roots.map fun a => X - C a).prod := w749051.eq_prod_roots_of_monic w295639
  have w029106 : aeval (A.map (algebraMap ℚ K)) w413455 = 0 := by
    rw [hfK, w777478, minpoly.aeval, Matrix.map_zero _ (map_zero _)]
  intro P hP
  by_cases hP0 : P = 0
  · simp [hP0]
  have hdvd : w413455 ∣ P := by
    rw [w728137]
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 _).mpr ?_
    rw [Multiset.le_iff_subset hnd]
    intro ν hν
    exact (mem_roots hP0).mpr (hP ν (Multiset.mem_toFinset.mpr hν))
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, map_mul, w029106, zero_mul]

theorem w462020 {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) (ν : K) :
    ν ∈ (f.map (algebraMap ℚ K)).roots ↔ σ ν ∈ (f.map (algebraMap ℚ K)).roots := by
  rw [mem_roots_map hf, mem_roots_map hf, ← aeval_def, ← aeval_def, Polynomial.aeval_algHom_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩

theorem w585187 {K : Type} [Field K] [Algebra ℚ K] (B : Matrix (Fin n) (Fin n) ℤ) (ν : K)
    (hν : ν ∈ ((minpoly ℚ (B.map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots) :
    ν ∈ integralClosure ℤ K := by
  set A := B.map (Int.cast : ℤ → ℚ)
  have w029106 : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  have hch : aeval A (B.charpoly) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix B B.charpoly
    rw [Matrix.aeval_self_charpoly, map_zero] at h1
    have h2 : (Algebra.ofId ℤ ℚ).mapMatrix B = A := by ext i j; simp [A]
    rwa [h2] at h1
  have hdvd : minpoly ℚ A ∣ B.charpoly.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hch
  rw [mem_roots_map w029106, ← aeval_def] at hν
  obtain ⟨Q, hQ⟩ := hdvd
  have h3 : aeval ν (B.charpoly.map (algebraMap ℤ ℚ)) = 0 := by rw [hQ, map_mul, hν, zero_mul]
  rw [aeval_map_algebraMap] at h3
  exact (mem_integralClosure_iff ℤ K).mpr ⟨B.charpoly, Matrix.charpoly_monic B, by rw [← aeval_def]; exact h3⟩

variable (L : w148367 n)

theorem w600122 (K : Type) [Field K] [Algebra ℚ K] (x : Fin n → ℚ) :
    (ad L ℚ x).map (algebraMap ℚ K) = ad L K (fun i => algebraMap ℚ K (x i)) := by
  ext a b; simp [v620455, Matrix.map_apply, map_sum, map_mul]

theorem w198959 (t : Fin n → ℤ) : ad L ℚ (fun i => (t i : ℚ)) = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by
  ext a b; simp [v620455, Matrix.map_apply]

theorem w577301 {p : ℕ} {q : ℚ} (h : ¬ p ∣ q.den) : q ∈ w765278 (K := ℚ) p := by
  refine ⟨q.den, h, ?_⟩
  have : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  rw [this]; exact Subalgebra.intCast_mem _ _

theorem v537254 (p : ℕ) (hp : p.Prime) (t : Fin n → ℤ)
    (w827350 : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ))))) :
    ∃ g g' : ℚ[X], aeval (ad L ℚ (fun i => (t i : ℚ))) g * aeval (ad L ℚ (fun i => (t i : ℚ))) g' = 1 ∧
      g.eval 0 = 1 ∧ g'.eval 0 = 1 ∧ (∀ k, ¬ p ∣ (g.coeff k).den) ∧ (∀ k, ¬ p ∣ (g'.coeff k).den) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ v)) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ v)) ∧
      (∀ m : ℕ, 0 < m → ∀ a, aeval (ad L ℚ (fun i => (t i : ℚ))) g ^ m *ᵥ a = a ↔
        ad L ℚ (fun i => (t i : ℚ)) *ᵥ a = 0) := by
  classical
  set A := ad L ℚ (fun i => (t i : ℚ)) with hA
  set f := minpoly ℚ A with w388461
  have hsep : f.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr w827350
    | exact separable_iff_squarefree.mpr w827350
    | exact Polynomial.separable_iff_squarefree.mpr w827350
  have w029106 : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  let K := f.SplittingField
  haveI : NumberField K := ⟨⟩
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set Ω : Finset K := (f.map (algebraMap ℚ K)).roots.toFinset with w976298
  set w122350 : Finset K := insert 0 Ω with w286259
  have hsub : Ω ⊆ w122350 := Finset.subset_insert _ _
  have h0 : (0 : K) ∈ w122350 := Finset.mem_insert_self _ _
  have hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ w122350 ↔ σ ν ∈ w122350 := by
    intro σ ν
    simp only [w286259, w976298, Finset.mem_insert, Multiset.mem_toFinset]
    rw [← w462020 f w029106 σ ν, map_eq_zero_iff σ σ.injective]
  have hint : ∀ ν ∈ w122350, ν ∈ integralClosure ℤ K := by
    intro ν hν
    rcases Finset.mem_insert.mp hν with h | h
    · rw [h]; exact zero_mem _
    · have hAB : A = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by rw [hA]; exact w198959 L t
      have h' : ν ∈ ((minpoly ℚ ((ad L ℤ t).map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots := by
        rw [← hAB]; simpa [w976298, w388461] using h
      exact w585187 (ad L ℤ t) ν h'
  obtain ⟨c, hc0, w076920, w215363, w735892, w140240, hcR⟩ := w026856 hp w122350 h0 hint hstab
  have w775088 : ∀ c' : K → K, (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ w122350, σ (c' ν) = c' (σ ν)) →
      ∃ q : ℚ[X], q.map (algebraMap ℚ K) = w034678 w122350 c' := by
    intro c' hc'
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, (w034678 w122350 c').map (σ.toRingEquiv : K →+* K) = w034678 w122350 c' :=
      fun σ => w269075 σ.toRingEquiv (hstab σ) c' (hc' σ)
    have hl : w034678 w122350 c' ∈ lifts (algebraMap ℚ K) := by
      rw [lifts_iff_coeff_lifts]; intro k
      have hk : (w034678 w122350 c').coeff k ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed _).mpr fun σ => by
        have := congrArg (fun P => P.coeff k) (hfix σ); simpa [coeff_map] using this
      exact IntermediateField.mem_bot.mp hk
    exact (mem_lifts _).mp hl
  have w743543 : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ w122350, σ ((fun ν => (c ν)⁻¹) ν) = (fun ν => (c ν)⁻¹) (σ ν) := by
    intro σ ν hν; simp only [map_inv₀, w215363 σ ν hν]
  obtain ⟨w045403, w298011⟩ := w775088 c w215363
  obtain ⟨w450084, w140668⟩ := w775088 _ w743543
  have w639332 : ∀ c' : K → K, (∀ ν ∈ w122350, (c' ν - 1) * (w407988 w122350 ν)⁻¹ ∈ w765278 (K := K) p) →
      ∀ q : ℚ[X], q.map (algebraMap ℚ K) = w034678 w122350 c' → ∀ k, ¬ p ∣ (q.coeff k).den := by
    intro c' hc' q hq k
    apply w449722 (K := K) hp
    have : algebraMap ℚ K (q.coeff k) = (w034678 w122350 c').coeff k := by rw [← hq, coeff_map]
    rw [this]
    simp only [w034678, coeff_add, coeff_one, finset_sum_coeff, coeff_C_mul]
    refine w609725 hp ?_ (w581947 hp _ _ fun ν hν => w002417 hp (hc' ν hν) (w656284 hp ?_))
    · split_ifs
      · exact w656284 hp (one_mem _)
      · exact w656284 hp (zero_mem _)
    · have hl := w799552 (w122350 := w122350) hint ν
      rw [lifts_iff_coeff_lifts] at hl
      obtain ⟨z, hz⟩ := hl k
      rw [← hz]; exact z.2
  have w512847 := w090099 (K := K) A hsep (SplittingField.splits f)
  set w984108 := A.map (algebraMap ℚ K) with w307652
  have hAK : w984108 = ad L K (fun i => (t i : K)) := by
    rw [w307652, hA, w600122]; congr 1 <;> (try funext i) <;> (try simp)
  let w059037 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
    LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y)
      (fun x x' y => by simp only [w512220, Matrix.add_mulVec])
      (fun a x y => by simp only [w758509]; exact w754706 a _ y)
      (fun x y y' => Matrix.mulVec_add _ _ _)
      (fun a x y => Matrix.mulVec_smul _ _ _)
  have w751357 : ∀ x y, w059037 x y = ad L K x *ᵥ y := fun x y => rfl
  have w197245 : ∀ x y, w984108 *ᵥ w059037 x y = w059037 (w984108 *ᵥ x) y + w059037 x (w984108 *ᵥ y) := by
    intro x y
    simp only [w751357]
    rw [hAK, w176864, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]
  have hmul : ∀ a ∈ w122350, ∀ b ∈ w122350, a + b ∈ Ω → c (a + b) = c a * c b :=
    fun a ha b hb hab => w735892 a ha b hb (hsub hab)
  have hmul' : ∀ a ∈ w122350, ∀ b ∈ w122350, a + b ∈ Ω → (c (a + b))⁻¹ = (c a)⁻¹ * (c b)⁻¹ :=
    fun a ha b hb hab => by rw [w735892 a ha b hb (hsub hab), mul_inv]
  have w422795 : Function.Injective (fun v : Fin n → ℚ => fun i => algebraMap ℚ K (v i)) :=
    fun v w h => funext fun i => (algebraMap ℚ K).injective (congrFun h i)
  have w495259 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ),
      (fun i => algebraMap ℚ K ((M *ᵥ v) i)) = M.map (algebraMap ℚ K) *ᵥ (fun i => algebraMap ℚ K (v i)) :=
    fun M v => funext fun i => RingHom.map_mulVec _ M v i
  have w145591 : (aeval A w045403).map (algebraMap ℚ K) = aeval w984108 (w034678 w122350 c) := by
    rw [← w298011, w307652, w777478]
  have w413635 : (aeval A w450084).map (algebraMap ℚ K) = aeval w984108 (w034678 w122350 (fun ν => (c ν)⁻¹)) := by
    rw [← w140668, w307652, w777478]
  have w845398 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = w034678 w122350 c' →
      (∀ a ∈ w122350, ∀ b ∈ w122350, a + b ∈ Ω → c' (a + b) = c' a * c' b) →
      ∀ x v : Fin n → ℚ, aeval A q *ᵥ (ad L ℚ x *ᵥ v) = ad L ℚ (aeval A q *ᵥ x) *ᵥ (aeval A q *ᵥ v) := by
    intro q c' hq hm x v
    apply w422795
    have w469301 : (aeval A q).map (algebraMap ℚ K) = aeval w984108 (w034678 w122350 c') := by rw [← hq, w307652, w777478]
    simp only [w495259, w600122, w469301]
    have := w722933 w984108 Ω w122350 w512847 hsub c' hm w059037 w197245 (fun i => algebraMap ℚ K (x i)) (fun i => algebraMap ℚ K (v i))
    simp only [w751357] at this
    rw [this]
  have w215382 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = w034678 w122350 c' → c' 0 = 1 → q.eval 0 = 1 := by
    intro q c' hq h1
    apply (algebraMap ℚ K).injective
    rw [map_one, ← Polynomial.coeff_zero_eq_eval_zero, ← coeff_map, hq, Polynomial.coeff_zero_eq_eval_zero,
      w615096 c' h0, h1]
  refine ⟨w045403, w450084, ?_, w215382 w045403 c w298011 hc0, w215382 w450084 _ w140668 (by simp [hc0]),
    w639332 c (fun ν hν => (hcR ν hν).1) w045403 w298011, w639332 _ (fun ν hν => (hcR ν hν).2) w450084 w140668,
    w845398 w045403 c w298011 hmul, w845398 w450084 _ w140668 hmul', ?_⟩
  · apply Matrix.map_injective (algebraMap ℚ K).injective
    beta_reduce
    rw [Matrix.map_mul, w145591, w413635, w152317 w984108 Ω w122350 w512847 hsub c w076920, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro m hm a
    rw [← w422795.eq_iff, ← w422795.eq_iff (b := 0)]
    simp only [w495259, Matrix.map_pow, w145591]
    have := w852767 w984108 Ω w122350 w512847 hsub c h0 hc0 w140240 m hm (fun i => algebraMap ℚ K (a i))
    rw [this]
    simp [w307652] <;> exact Iff.rfl

end Core

section Dom
open Matrix Polynomial
variable {n : ℕ} (L : w148367 n)

theorem w471344 (R : Type) [CommRing R] : ad L R 0 = 0 := by simp [ad]

theorem w216438 (R : Type) [CommRing R] (l : Fin n) : ad L R (Pi.single l 1) = w145145 L R l := by
  rw [w303394]; simp [Pi.single_apply]

theorem w986956 (a b : Fin n → ℝ) : a ⬝ᵥ (w825663 L ℝ *ᵥ b) = (ad L ℝ a * ad L ℝ b).trace := by
  rw [w303394, w303394, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, w458444, Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem w044677 (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Mᵀ * w825663 L ℝ * M) i j = (ad L ℝ (fun k => M k i) * ad L ℝ (fun k => M k j)).trace := by
  rw [← w986956]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

local notation "rR" => (algebraMap ℚ ℝ)

theorem w711385 (M N : Matrix (Fin n) (Fin n) ℚ) : (M * N).map rR = M.map rR * N.map rR :=
  Matrix.map_mul

theorem w281568 (θ : Matrix (Fin n) (Fin n) ℚ) (w148330 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ)
    (x : Fin n → ℝ) : θ.map rR * ad L ℝ x = ad L ℝ (θ.map rR *ᵥ x) * θ.map rR := by
  set w965301 := θ.map rR
  have hb : ∀ i, w965301 * w145145 L ℝ i = ad L ℝ (fun k => w965301 k i) * w965301 := by
    intro i
    have h := congrArg (fun M => M.map rR) (w148330 (Pi.single i 1))
    simp only [w711385, w600122] at h
    have e1 : (fun j => rR ((Pi.single i (1 : ℚ) : Fin n → ℚ) j)) = Pi.single i 1 := by
      funext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have e2 : (fun j => rR ((θ *ᵥ Pi.single i 1) j)) = fun k => w965301 k i := by
      funext k; simp [w965301, Matrix.mulVec_single_one]
    rw [e1, e2, w216438] at h
    exact h
  have w551663 : w965301 *ᵥ x = ∑ i, x i • (fun k => w965301 k i) := by
    ext k; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [w303394 L ℝ x, w551663, w963047, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w758509, mul_smul_comm, smul_mul_assoc, hb]

theorem v332115 (θ β X : Matrix (Fin n) (Fin n) ℝ) (h1 : θ * β = 1) (h2 : β * θ = 1) (k : ℕ) :
    (θ * X * β) ^ k = θ * X ^ k * β := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc θ * X ^ k * β * (θ * X * β) = θ * X ^ k * (β * θ) * X * β := by simp only [Matrix.mul_assoc]
      _ = θ * (X ^ k * X) * β := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem w749811 (θ β : Matrix (Fin n) (Fin n) ℚ) (w210686 : θ * β = 1) (w400197 : β * θ = 1)
    (w148330 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ) (J : Fin n → ℝ) (w513829 : J ∈ w715738 L) :
    θ.map rR *ᵥ J ∈ w715738 L := by
  set w965301 := θ.map rR with w457561
  set w295289 := β.map rR with w668084
  have h1 : w965301 * w295289 = 1 := by rw [w457561, w668084, ← w711385, w210686, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : w295289 * w965301 = 1 := by rw [w457561, w668084, ← w711385, w400197, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : ∀ x : Fin n → ℝ, ad L ℝ (w965301 *ᵥ x) = w965301 * ad L ℝ x * w295289 := by
    intro x
    calc ad L ℝ (w965301 *ᵥ x) = ad L ℝ (w965301 *ᵥ x) * (w965301 * w295289) := by rw [h1, Matrix.mul_one]
      _ = w965301 * ad L ℝ x * w295289 := by rw [← Matrix.mul_assoc, ← w281568      L θ w148330 x]
  have hK : w965301ᵀ * w825663 L ℝ * w965301 = w825663 L ℝ := by
    ext i j
    rw [w044677, w458444]
    have e : ∀ l, (fun k => w965301 k l) = w965301 *ᵥ Pi.single l 1 := by
      intro l; ext k; simp [Matrix.mulVec_single_one]
    rw [e i, e j, hconj, hconj, w216438, w216438]
    have : w965301 * w145145 L ℝ i * w295289 * (w965301 * w145145 L ℝ j * w295289) = w965301 * (w145145 L ℝ i * w145145 L ℝ j * w295289) := by
      calc w965301 * w145145 L ℝ i * w295289 * (w965301 * w145145 L ℝ j * w295289) = w965301 * w145145 L ℝ i * (w295289 * w965301) * w145145 L ℝ j * w295289 := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have w153682 : w825663 L ℝ * w965301 = w295289ᵀ * w825663 L ℝ := by
    calc w825663 L ℝ * w965301 = (w965301 * w295289)ᵀ * (w825663 L ℝ * w965301) := by rw [h1, Matrix.transpose_one, Matrix.one_mul]
      _ = w295289ᵀ * (w965301ᵀ * w825663 L ℝ * w965301) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = w295289ᵀ * w825663 L ℝ := by rw [hK]
  obtain ⟨hc, hpd⟩ := w513829
  refine ⟨?_, ?_⟩
  · rw [hconj, v332115 _ _ _ h1 h2, hc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [hconj, v332115 _ _ _ h1 h2]
    have e : -(w825663 L ℝ * (1 + (2 : ℝ) • (w965301 * ad L ℝ J ^ 2 * w295289))) =
        w295289ᴴ * (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * w295289 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have : (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • (w965301 * ad L ℝ J ^ 2 * w295289) =
          w965301 * (1 + (2 : ℝ) • ad L ℝ J ^ 2) * w295289 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w153682]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e]
    refine hpd.conjTranspose_mul_mul_same ?_
    intro v w hvw
    have := congrArg (fun u => w965301 *ᵥ u) hvw
    simpa [Matrix.mulVec_mulVec, h1] using this

theorem w066167 (y₀ y : Fin n → ℝ) (hy : y ∈ v202846 L y₀) (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (w557215 : ∀ J ∈ w715738 L, F J ∈ w715738 L) (hfix : F y = y) : ∀ y' ∈ v202846 L y₀, F y' ∈ v202846 L y₀ := by
  intro y' hy'
  have hd : v202846 L y₀ = connectedComponentIn (w715738 L) y := connectedComponentIn_eq hy
  rw [hd] at hy' ⊢
  have hyp : y ∈ w715738 L := connectedComponentIn_subset _ _ hy
  have hpre : IsPreconnected (F '' connectedComponentIn (w715738 L) y) :=
    isPreconnected_connectedComponentIn.image F hF.continuousOn
  have hsub : F '' connectedComponentIn (w715738 L) y ⊆ w715738 L := by
    rintro _ ⟨z, hz, rfl⟩; exact w557215 z (connectedComponentIn_subset _ _ hz)
  have hmem : y ∈ F '' connectedComponentIn (w715738 L) y := ⟨y, mem_connectedComponentIn hyp, hfix⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨y', hy', rfl⟩

theorem w096032 (y : Fin n → ℝ) (hy : y ∈ w715738 L) (t : Fin n → ℤ)
    (ht : ad L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0) : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ)))) := by
  set A := ad L ℚ (fun i => (t i : ℚ))
  set G := -(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))
  have hG : G.PosDef := hy.2
  set w642562 := A.map rR with w180920
  have w878259 : w642562 = ad L ℝ (fun i => (t i : ℝ)) := by rw [w180920, w600122]; congr 1 <;> (try funext i) <;> (try simp)
  have hcomm : w642562 * ad L ℝ y = ad L ℝ y * w642562 := by
    have h := w176864 L ℝ y (fun i => (t i : ℝ))
    rw [ht, w471344] at h
    rw [w878259]; exact (sub_eq_zero.mp h.symm).symm
  have w301260 : w642562ᵀ * G = -(G * w642562) := by
    have hk := w519622 L ℝ (fun i => (t i : ℝ))
    rw [← w878259] at hk
    have w009678 : w642562 * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = (1 + (2 : ℝ) • ad L ℝ y ^ 2) * w642562 := by
      have hc : Commute w642562 (ad L ℝ y) := hcomm
      exact (Commute.one_right w642562).add_right ((hc.pow_right 2).smul_right 2)
    simp only [G, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.mul_assoc, w009678, Matrix.mul_assoc]
    exact neg_neg _
  apply w026556
  intro r v w573381
  have w449963 : (aeval A r).map rR = aeval w642562 r := by
    rw [w180920, ← w777478 (K := ℝ), aeval_map_algebraMap]
  have hinj : Function.Injective (fun w : Fin n → ℚ => fun i => rR (w i)) :=
    fun w w' h => funext fun i => (algebraMap ℚ ℝ).injective (congrFun h i)
  apply hinj
  have w495259 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℚ),
      (fun i => rR ((M *ᵥ w) i)) = M.map rR *ᵥ (fun i => rR (w i)) :=
    fun M w => funext fun i => RingHom.map_mulVec _ M w i
  have hv' := congrArg (fun w : Fin n → ℚ => fun i => rR (w i)) w573381
  simp only [w495259, w449963, map_zero] at hv'
  have := w193807 G w642562 hG w301260 r _ (by ext i; simpa [Matrix.mulVec_mulVec] using congrFun hv' i)
  simp only [w495259, w449963]
  ext i; simpa using congrFun this i

end Dom

end w581521.w438664.w829775

namespace w581521.w438664
open Matrix Polynomial

theorem w522718 : w673385 := by
  intro D p hp y hy t w830699
  classical
  set A := ad D.L ℚ (w684624 t) with hA
  have w552858 : A = ad D.L ℚ (fun i => (t i : ℚ)) := rfl
  have w365260 : y ∈ w715738 D.L := connectedComponentIn_subset _ _ hy
  have w733085 : (fun i => (algebraMap ℚ ℝ) (w684624 t i)) = fun i => (t i : ℝ) := by funext i; simp [w684624]
  have ht : ad D.L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0 := by
    have h := w830699
    simp only [w234091.w776185] at h
    have e : w729349 (w684624 t) = fun i => (t i : ℝ) := by funext i; simp [w729349, w684624]
    rwa [e] at h
  have w827350 := w829775.w096032 D.L y w365260 t ht
  obtain ⟨g, g', w210686, hg0, w568271, w783857, w198044, w148330, w481442, hfix⟩ := w829775.v537254 D.L p hp t w827350
  have w400197 : aeval A g' * aeval A g = 1 := mul_eq_one_comm.mp w210686
  have w023342 : ∀ q : ℚ[X], (∀ k, ¬ p ∣ (q.coeff k).den) → ∀ i j, ¬ p ∣ ((aeval A q) i j).den := by
    intro q hq i j
    have hmem : (aeval A q) i j ∈ w829775.w765278 (K := ℚ) p := by
      rw [aeval_eq_sum_range, Matrix.sum_apply]
      refine w829775.w581947 hp _ _ fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      refine w829775.w002417 hp (w829775.w577301 (hq k)) (w829775.w656284 hp ?_)
      have e : A ^ k = ((ad D.L ℤ t) ^ k).map (Int.cast : ℤ → ℚ) := by
        rw [w552858, w829775.w198959]; exact (map_pow (Int.castRingHom ℚ).mapMatrix _ k).symm
      rw [e, Matrix.map_apply]; exact Subalgebra.intCast_mem _ _
    first
    | exact w829775.w449722 hp _ hmem
    | exact w829775.w449722 hp _ (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmem)
  have w073250 : ∀ q : ℚ, ¬ p ∣ q.den → Nat.Coprime q.den p := fun q h =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have w265318 : ∀ (q : ℚ) (N : ℕ), q.den ∣ N → ((N : ℚ) * q).den = 1 := by
    intro q N h; obtain ⟨z, hz⟩ := w829775.w878083 q N h; rw [hz]; simp
  set θ := aeval A g with hθ
  set β := aeval A g' with hβ
  set N : ℕ := ∏ i, ∏ j, ((θ i j).den * (β i j).den) with hN
  have w644369 : ∀ i j, (θ i j).den ∣ N := fun i j =>
    (dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have w787461 : ∀ i j, (β i j).den ∣ N := fun i j =>
    (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have w582805 : ∀ (M : Matrix (Fin D.n) (Fin D.n) ℚ),
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) →
      ∀ x, M * ad D.L ℚ x = ad D.L ℚ (M *ᵥ x) * M := by
    intro M hM x; ext a b
    have h := hM x (Pi.single b 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have := congrFun h a
    simpa [Matrix.mulVec_single_one] using this
  have hcast : ∀ M : Matrix (Fin D.n) (Fin D.n) ℚ, M.map (Rat.cast : ℚ → ℝ) = M.map (algebraMap ℚ ℝ) := by
    intro M; ext i j; simp
  have w771466 : A.map (algebraMap ℚ ℝ) *ᵥ y = 0 := by
    rw [hA, w829775.w600122, w829775.w445624, w733085, ht, neg_zero]
  have w972530 : ∀ q : ℚ[X], q.eval 0 = 1 → (aeval A q).map (algebraMap ℚ ℝ) *ᵥ y = y := by
    intro q hq
    rw [← w829775.w777478, w829775.w035971 _ _ y 0 (by rw [w771466, zero_smul]), Polynomial.eval_map,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hq, map_one, one_smul]
  have hcont : ∀ M : Matrix (Fin D.n) (Fin D.n) ℝ, Continuous (fun v : Fin D.n → ℝ => M *ᵥ v) :=
    fun M => (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have w725063 : ∀ (M M' : Matrix (Fin D.n) (Fin D.n) ℚ) (q : ℚ[X]), M = aeval A q → q.eval 0 = 1 → M * M' = 1 → M' * M = 1 →
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) → D.Hom D M := by
    intro M M' q hMq hq h1 h2 hM
    refine ⟨w582805 M hM, fun y' hy' => ?_⟩
    rw [hcast]
    exact w829775.w066167 D.L D.y₀ y hy (fun v => M.map (algebraMap ℚ ℝ) *ᵥ v) (hcont _)
      (fun J w513829 => w829775.w749811 D.L M M' h1 h2 (w582805 M hM) J w513829) (by rw [hMq]; exact w972530 q hq) y' hy'
  refine ⟨θ, N, ?_, ⟨?_, w725063 θ β g rfl hg0 w210686 w400197 w148330, β, w725063 β θ g' rfl w568271 w400197 w210686 w481442, w400197, w210686,
    fun i j => ⟨w265318 _ _ (w644369 i j), w265318 _ _ (w787461 j i)⟩⟩, Polynomial.aeval_mem_adjoin_singleton ℚ A, hfix⟩
  · exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun j _ =>
      Nat.coprime_mul_iff_left.mpr ⟨w073250 _ (w023342 g w783857 i j), w073250 _ (w023342 g' w198044 i j)⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.mul_pos (θ i j).den_pos (β i j).den_pos

end w581521.w438664
