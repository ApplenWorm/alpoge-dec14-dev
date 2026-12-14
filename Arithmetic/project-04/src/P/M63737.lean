module
public import P.M91772
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace w387988

noncomputable def w940432 (A : Type) [CommRing A] (p : ℕ) (c : ℕ → ℤ) : PowerSeries A :=
  PowerSeries.mk fun r => if p ∣ r then ((c (r / p) : ℤ) : A) else 0

private def w798991 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) : Subring Ω where
  carrier := {z | 0 ≤ ν z}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp [AddValuation.map_one]
  add_mem' {a b} ha hb := AddValuation.map_le_add ν ha hb
  zero_mem' := by simp [AddValuation.map_zero]
  neg_mem' {a} ha := by simpa [AddValuation.map_neg] using ha

private def w714326 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) (Λ : ℝ) :
    Ideal (w798991 ν) where
  carrier := {z | ((Λ : ℝ) : WithTop ℝ) ≤ ν (z : Ω)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact AddValuation.map_le_add ν ha hb
  zero_mem' := by simp [AddValuation.map_zero]
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, AddValuation.map_mul] at *
    calc ((Λ : ℝ) : WithTop ℝ) = 0 + ((Λ : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ ν (c : Ω) + ν (z : Ω) := add_le_add c.2 hz

private noncomputable def w445778 {A R : Type} [CommRing A] [CommRing R] (w269957 : A →+* R)
    (x0 : R) (I : Ideal R) (n : ℕ) (hn : 1 ≤ n) (hx : x0 ^ n ∈ I) :
    PowerSeries A →+* R ⧸ I where
  toFun f := Ideal.Quotient.mk I ((PowerSeries.trunc n f).eval₂ w269957 x0)
  map_one' := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
  map_mul' f g := by
    change Ideal.Quotient.mk I ((PowerSeries.trunc n (f * g)).eval₂ w269957 x0) =
      Ideal.Quotient.mk I ((PowerSeries.trunc n f).eval₂ w269957 x0) *
        Ideal.Quotient.mk I ((PowerSeries.trunc n g).eval₂ w269957 x0)
    rw [← map_mul, ← Polynomial.eval₂_mul, Ideal.Quotient.eq, ← PowerSeries.trunc_trunc_mul_trunc,
      ← Polynomial.coe_mul]
    set P := PowerSeries.trunc n f * PowerSeries.trunc n g
    obtain ⟨Q, hQ⟩ : Polynomial.X ^ n ∣ P - PowerSeries.trunc n (P : PowerSeries A) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      simp [PowerSeries.coeff_trunc, hd]
    have h : (P - PowerSeries.trunc n (P : PowerSeries A)).eval₂ w269957 x0 =
        x0 ^ n * Q.eval₂ w269957 x0 := by
      rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [Polynomial.eval₂_sub] at h
    rw [show (PowerSeries.trunc n (P : PowerSeries A)).eval₂ w269957 x0 - P.eval₂ w269957 x0 =
      -(x0 ^ n * Q.eval₂ w269957 x0) by rw [← h]; ring]
    exact I.neg_mem (I.mul_mem_right _ hx)
  map_zero' := by simp
  map_add' f g := by simp [Polynomial.eval₂_add]

private lemma w901117 {σ R : Type} [CommRing R] (τ : σ → R)
    (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C (τ i) * MvPolynomial.X i) P).coeff m =
      (m.prod fun i k => τ i ^ k) * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : MvPolynomial.aeval (fun i => MvPolynomial.C (τ i) * MvPolynomial.X i)
        (MvPolynomial.monomial u a) =
        MvPolynomial.monomial u (a * u.prod fun i k => τ i ^ k) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq,
        MvPolynomial.C_mul, mul_assoc]
      congr 1
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
    rw [key, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      ring
    · simp
  | add P Q hP hQ => simp [hP, hQ, mul_add]

private lemma w976865 {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S]
    (f : R →+* S) (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (w072594 E y) = w072594 E fun a => f (y a) := by
  simp [w072594, map_prod, map_sub, map_sum, map_mul]

private lemma w201899 {ι R : Type} [Fintype ι] [CommRing R]
    (E : Finset (Equiv.Perm ι)) (y : ι → R) : (w072594 E y).IsHomogeneous E.card := by
  have h := MvPolynomial.IsHomogeneous.prod E
    (fun e => MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))
    (fun _ => 1) fun e _ => (MvPolynomial.isHomogeneous_X R none).sub
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
        simpa using (MvPolynomial.isHomogeneous_X R (some a)).mul
          (MvPolynomial.isHomogeneous_C (Option ι) (y (e a))))
  simpa [w072594] using h

private lemma w660654 {ι R : Type} [Fintype ι] [CommRing R]
    (E : Finset (Equiv.Perm ι)) (y : ι → R) (t : R) (m : Option ι →₀ ℕ) :
    (w072594 E fun a => t * y a).coeff m =
      t ^ (E.card - m none) * (w072594 E y).coeff m := by
  classical
  set τ : Option ι → R := fun o => o.elim 1 fun _ => t
  have hσ : MvPolynomial.aeval (fun o => MvPolynomial.C (τ o) * MvPolynomial.X o)
      (w072594 E y) = w072594 E fun a => t * y a := by
    simp only [w072594, map_prod, map_sub, map_sum, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, τ, Option.elim, map_one, one_mul]
    refine Finset.prod_congr rfl fun e _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [← hσ, w901117]
  by_cases h0 : (w072594 E y).coeff m = 0
  · simp [h0]
  have w795580 := MvPolynomial.IsHomogeneous.coeff_eq_zero (w201899 E y)
    (d := m)
  have hm : m.degree = E.card := by
    by_contra w713276
    exact h0 (w795580 w713276)
  rw [Finsupp.degree_eq_sum, Fintype.sum_option] at hm
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [τ, Option.elim, one_pow, one_mul, Finset.prod_pow_eq_pow_sum]
  congr 1
  omega

private lemma w129372 {K : Type} [CommRing K] (x : K) {p : ℕ} (hp : 0 < p) (c : ℕ → ℤ)
    (D : ℕ) :
    ∑ r ∈ Finset.range (D + 1), (if p ∣ r then ((c (r / p) : ℤ) : K) else 0) * x ^ r =
      ∑ i ∈ Finset.range (D / p + 1), ((c i : ℤ) : K) * x ^ (p * i) := by
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij' (fun r => r / p) (fun i => p * i) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.1 hr.1))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.lt_succ_of_le ?_, dvd_mul_right p i⟩
    calc p * i ≤ p * (D / p) := Nat.mul_le_mul_left p (Nat.lt_succ_iff.1 hi)
      _ ≤ D := Nat.mul_div_le D p
  · intro r hr
    simp only [Finset.mem_filter] at hr
    exact Nat.mul_div_cancel' hr.2
  · intro i _
    exact Nat.mul_div_cancel_left i hp
  · intro r hr
    simp only [Finset.mem_filter] at hr
    rw [Nat.mul_div_cancel' hr.2]

private lemma w140726 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x : Ω} (hx : 0 < ν x) (Λ : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n → ((Λ : ℝ) : WithTop ℝ) ≤ ν (x ^ n) := by
  cases h : ν x with
  | top =>
    have hx0 : x = 0 := (AddValuation.top_iff ν).1 h
    refine ⟨1, le_rfl, fun n hn => ?_⟩
    rw [hx0, zero_pow (by omega), AddValuation.map_zero]
    exact le_top
  | coe r =>
    have hr : 0 < r := by rw [h] at hx; exact_mod_cast hx
    obtain ⟨N, hN⟩ := exists_nat_ge (Λ / r)
    refine ⟨N + 1, by omega, fun n hn => ?_⟩
    rw [AddValuation.map_pow, h, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
    have w815254 : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    calc Λ ≤ N * r := (div_le_iff₀ hr).1 hN
      _ ≤ n * r := mul_le_mul_of_nonneg_right w815254 hr.le

theorem w232980 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {A : Type} [CommRing A] (κ : A →+* Ω) (hκ : ∀ z, 0 ≤ ν (κ z)) {ι : Type} [Fintype ι]
    (E : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial A))
    (S : ι → PowerSeries A) {p : ℕ} (hp : 0 < p) (c : ℕ → ℤ)
    (w365541 : ∀ m, (H.coeff m).natDegree ≤ E.card - m none ∧
      (w072594 E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          w940432 A p c ^ i)
    {x J₀ : Ω} (hx : 0 < ν x) {y : ι → Ω}
    (hy : w072594 E y = MvPolynomial.map (Polynomial.eval₂RingHom κ J₀) H)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (w513829 : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i))) :
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ∀ m, ((Λ : ℝ) : WithTop ℝ) ≤
      ν ((w072594 E fun a => x ^ p * y a).coeff m -
        (w072594 E fun a =>
          ∑ r ∈ Finset.range (D + 1), κ (PowerSeries.coeff r (S a)) * x ^ r).coeff m) := by
  classical
  obtain ⟨N, hN1, hN⟩ := w140726 ν hx Λ
  obtain ⟨D₁, w731726⟩ := w513829
  refine ⟨max (p * D₁) N, fun D hD m => ?_⟩
  have w643336 := max_le_iff.1 hD
  have w238492 : D₁ ≤ D / p := (Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; exact w643336.1)
  let w669257 := w798991 ν
  let I := w714326 ν Λ
  let w269957 : A →+* w669257 := κ.codRestrict w669257 hκ
  let x0 : w669257 := ⟨x, hx.le⟩
  have hxI : x0 ^ (D + 1) ∈ I := by
    show ((Λ : ℝ) : WithTop ℝ) ≤ ν (((x0 ^ (D + 1) : w669257)) : Ω)
    push_cast
    exact hN _ (by omega)
  let Φ := w445778 w269957 x0 I (D + 1) (by omega) hxI
  have hΦ : ∀ f, Φ f = Ideal.Quotient.mk I (Polynomial.eval₂ w269957 x0 (PowerSeries.trunc (D + 1) f)) :=
    fun _ => rfl
  have w000881 : ∀ f : PowerSeries A,
      ((Polynomial.eval₂ w269957 x0 (PowerSeries.trunc (D + 1) f) : w669257) : Ω) =
        ∑ r ∈ Finset.range (D + 1), κ (PowerSeries.coeff r f) * x ^ r := by
    intro f
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    push_cast
    rfl
  have hC : ∀ a, Φ (PowerSeries.C a) = Ideal.Quotient.mk I (w269957 a) := by
    intro a
    rw [hΦ, PowerSeries.trunc_C, Polynomial.eval₂_C]
  have hX : Φ PowerSeries.X = Ideal.Quotient.mk I x0 := by
    rw [hΦ, PowerSeries.trunc_X_of (by omega), Polynomial.eval₂_X]
  set t0 : w669257 := Polynomial.eval₂ w269957 x0 (PowerSeries.trunc (D + 1) (w940432 A p c)) with w846707
  have w115622 : Φ (w940432 A p c) = Ideal.Quotient.mk I t0 := rfl
  have w842969 : (t0 : Ω) = ∑ i ∈ Finset.range (D / p + 1), ((c i : ℤ) : Ω) * x ^ (p * i) := by
    rw [w846707, w000881, ← w129372 x hp c D]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [w940432, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have w328243 := w731726 (D / p) w238492
  rw [← w842969] at w328243
  have hu : 0 ≤ ν (x ^ p * J₀) := by
    have h := AddValuation.map_le_add ν (le_trans (by exact_mod_cast hΛ) w328243) t0.2
    rwa [sub_add_cancel] at h
  let u0 : w669257 := ⟨x ^ p * J₀, hu⟩
  have hut : Ideal.Quotient.mk I u0 = Ideal.Quotient.mk I t0 := Ideal.Quotient.eq.2 (by
    show ((Λ : ℝ) : WithTop ℝ) ≤ ν (((u0 - t0 : w669257)) : Ω)
    push_cast
    exact w328243)
  set d := E.card - m none with hd
  set h := H.coeff m with hh
  let w579066 : w669257 := ∑ i ∈ Finset.range (h.natDegree + 1),
    w269957 (h.coeff i) * x0 ^ (p * (d - i)) * u0 ^ i
  have hw0 : (w579066 : Ω) = (w072594 E fun a => x ^ p * y a).coeff m := by
    rw [w660654, hy, MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom,
      ← hh, ← hd, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    simp only [w579066]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have w759487 : i ≤ d := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (w365541 m).1
    have hpd : p * d = p * (d - i) + p * i := by rw [← mul_add, Nat.sub_add_cancel w759487]
    show κ (h.coeff i) * x ^ (p * (d - i)) * (x ^ p * J₀) ^ i =
      (x ^ p) ^ d * (κ (h.coeff i) * J₀ ^ i)
    rw [← pow_mul, hpd, pow_add, mul_pow, ← pow_mul]
    ring
  let w998085 : ι → w669257 := fun a => Polynomial.eval₂ w269957 x0 (PowerSeries.trunc (D + 1) (S a))
  have hz : (((w072594 E w998085).coeff m : w669257) : Ω) = (w072594 E fun a =>
      ∑ r ∈ Finset.range (D + 1), κ (PowerSeries.coeff r (S a)) * x ^ r).coeff m := by
    have h1 := congrArg (fun P : MvPolynomial (Option ι) Ω => P.coeff m)
      (w976865 w669257.subtype E w998085)
    rw [MvPolynomial.coeff_map] at h1
    rw [show (((w072594 E w998085).coeff m : w669257) : Ω) = w669257.subtype ((w072594 E w998085).coeff m)
      from rfl, h1]
    exact congrArg (fun P : MvPolynomial (Option ι) Ω => P.coeff m)
      (congrArg (w072594 E) (funext fun a => w000881 (S a)))
  have w062960 : Ideal.Quotient.mk I w579066 = Ideal.Quotient.mk I ((w072594 E w998085).coeff m) := by
    have h1 : Ideal.Quotient.mk I ((w072594 E w998085).coeff m) =
        Φ ((w072594 E S).coeff m) := by
      rw [← MvPolynomial.coeff_map (Ideal.Quotient.mk I), ← MvPolynomial.coeff_map Φ,
        w976865, w976865]
      rfl
    rw [h1, (w365541 m).2]
    simp only [w579066, map_sum, map_mul, map_pow, hC, hX, w115622, hut, ← hh, ← hd]
  have hmem := Ideal.Quotient.eq.1 w062960
  have hfin : ((Λ : ℝ) : WithTop ℝ) ≤ ν (((w579066 - (w072594 E w998085).coeff m : w669257)) : Ω) := hmem
  push_cast at hfin
  rw [hw0, hz] at hfin
  exact hfin

end w387988
