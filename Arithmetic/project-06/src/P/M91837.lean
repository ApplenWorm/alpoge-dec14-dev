import P.M65069

noncomputable section
namespace w439130.w660845
open w439130.D hiding w049288 w943200 w456038 w601201 w556601 w792882 w003172 w075576 w093960 w172429
open Polynomial

section
variable {K : Type} [Field K]

private theorem w385417 (u : K[X][X]) (n : ℕ) : (v409239 u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [v409239, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem w673528 (u v : K[X][X]) : v409239 (u + v) = v409239 u + v409239 v :=
  Polynomial.ext fun n => by simp only [w385417, coeff_add, derivative_add]

private theorem w638399 (u v : K[X][X]) : v409239 (u - v) = v409239 u - v409239 v :=
  Polynomial.ext fun n => by simp only [w385417, coeff_sub, derivative_sub]

private theorem w273768 (u v : K[X][X]) : v409239 (u * v) = v409239 u * v + u * v409239 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, w385417, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem w352393 (G u v : K[X][X]) : v597811 G (u + v) = v597811 G u + v597811 G v := by
  simp only [v597811, w673528, derivative_add]; ring

private theorem w474470 (G u v : K[X][X]) : v597811 G (u - v) = v597811 G u - v597811 G v := by
  simp only [v597811, w638399, derivative_sub]; ring

private theorem w309191 (G u v : K[X][X]) : v597811 G (u * v) = v597811 G u * v + u * v597811 G v := by
  simp only [v597811, w273768, derivative_mul]; ring

private theorem w643722 (G : K[X][X]) : v597811 G G = 0 := by
  simp only [v597811]; ring

private theorem w216653 (G u : K[X][X]) (n : ℕ) :
    v597811 G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * v597811 G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, w309191, ih]; push_cast; ring

private theorem w460506 (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : v597811 G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, w216653, hp, zero_mul, zero_mul]

private theorem w973346 {G x : K[X][X]} (h : G ∣ x) : G ∣ v597811 G x := by
  obtain ⟨y, rfl⟩ := h
  rw [w309191, w643722, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem w322217 : w556601 := by
  intro K _ p _ _ a N G b c Δ h
  have w222260 : v597811 G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact w460506 p G _
  have w539633 : v597811 G (b ^ p) = 0 := w460506 p G b
  have hgp : v597811 G (v409239 G ^ p) = 0 := w460506 p G (v409239 G)
  have hc : v597811 G c = derivative G * v409239 G ^ p * w504903 p - v409239 G * derivative G ^ p * X ^ (p - 1) := by
    simp only [v597811, h.cs, h.w130284]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs w020806 R R' ⟨hA, hB⟩
    constructor
    · have h1 := w973346 hA
      have e1 : v597811 G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * v597811 G q - b ^ p * (v597811 G c * qs + c * v597811 G qs) - v597811 G R := by
        simp only [w474470, w309191, w222260, w539633]; ring
      have key : C (Δ ^ p) * (v597811 G q - derivative G * w504903 p * w020806 + v409239 G * X ^ (p - 1) * qs) -
          b ^ p * c * v597811 G qs - (v597811 G R - derivative G * w504903 p * R') =
          v597811 G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * w504903 p * (C (Δ ^ p) * w020806 - b ^ p * v409239 G ^ p * qs - R') +
            v409239 G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := w973346 hB
      have e2 : v597811 G (C (Δ ^ p) * w020806 - b ^ p * v409239 G ^ p * qs - R') =
          C (Δ ^ p) * v597811 G w020806 - b ^ p * v409239 G ^ p * v597811 G qs - v597811 G R' := by
        simp only [w474470, w309191, w222260, w539633, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs w020806 R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs w020806 R R' q₂ w745234 w552711 R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end w439130.w660845
