import P.M65069
import P.M13648

noncomputable section
namespace w439130.w660845
open Polynomial
open w439130.D hiding w049288 w943200 w456038 w601201 w556601 w792882 w003172 w075576 w093960 w172429 w940527

theorem w940527 : w003172 := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.w403806
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let w427540 := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis w427540
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis w427540
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with w099048
  set y : AdjoinRoot G := AdjoinRoot.mk G (v409239 G ^ p) with w198322
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * v409239 G) ^ p) with w381514
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * v409239 G)) with w149044
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [w381514, w099048, w198322, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have w647932 : Δ ≠ 0 := by
    intro h
    have := hA.w178677
    rw [h, natDegree_zero] at this
    omega
  have w120671 : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [w099048, map_pow, map_pow, ← hA.norm]
  have w653346 : Algebra.norm K[X] w = Φ ^ p := by rw [w381514, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ w647932 hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at w653346
    exact pow_ne_zero _ w120671 w653346.symm
  obtain ⟨hfx, w969964⟩ := w835927 (K := K) w427540 hx0
  obtain ⟨hfw, w794466⟩ := w835927 (K := K) w427540 hw0
  set J := Ideal.span {x, w} with w094489
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have w976717 : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := w511261 hxJ
  have w078771 : (w663527 K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (w177083 hxJ).trans (hnx ▸ w969964.dvd)
  have w736803 : (w663527 K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (w177083 w976717).trans (w653346 ▸ w794466.dvd)
  set γ := gcd Δ Φ with w228540
  have w528902 : γ ≠ 0 := fun h => w647932 ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd w120671
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have w086869 : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' w528902 (gcd_dvd_left Δ Φ)).symm
  have w282888 : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' w528902 (gcd_dvd_right Δ Φ)).symm
  have w036682 : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [w086869, w282888]
    linear_combination (-(γ ^ p)) * hαβ
  have w227506 : (w663527 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    w036682 ▸ dvd_add (dvd_mul_of_dvd_right w078771 α) (dvd_mul_of_dvd_right w736803 β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (w663527 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd w227506 (pow_ne_zero _ w528902)
  have w435839 : γ.natDegree + N < Δ.natDegree := by
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (w663527 K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated w969964)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with w842274
  let w425015 : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have w441061 : J.restrictScalars K ≤ LinearMap.ker w425015 := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ w425015 w441061 ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have w331115 := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end w439130.w660845
