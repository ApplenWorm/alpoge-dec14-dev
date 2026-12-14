import P.M89961
import P.M82132
import P.M86456
import P.M68125
import P.M31227

noncomputable section
namespace w439130.w660845
open MvPolynomial D

namespace w330305
variable {K : Type} [Field K]

theorem w545720 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {u : w101995 K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ)) n) :
    (w519127 p K u).IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ)) (n - ω 1) := by
  have e0 : ((w499190 ω p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = ω 1 := by simp [w499190]
  have e1 : ((w499190 ω p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * ω 1 := by simp [w499190]
  have h0 := w814287 hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := w814287 hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (w499190 ω p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [w196061]
  refine w069832 h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem w417768 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g u : w101995 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ)) e) (j : ℕ) :
    (v424999 (w519127 p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (ω 1 : ℤ)) := by
  induction j with
  | zero =>
    have h := w545720 (K := K) hp ω hu
    show (w519127 p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := w545720 hp ω hg
    have h1 := hg.mul (w545720 hp ω ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (w499190 ω p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * w519127 p K (v424999 (w519127 p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : w101995 K) * (w519127 p K g * v424999 (w519127 p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine w069832 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem w010549 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g w579066 u : w101995 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ)) eg)
    (hw : w579066.IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ)) (eg + ω 1))
    (hu : u.IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ)) e) :
    (proj p (w519127 p K) g w579066 u).IsWeightedHomogeneous (fun v => (w499190 ω p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine w706588 _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((w309998 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (w499190 ω p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (w417768 hp ω hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

end w330305

theorem w123333 : w330305 := by
  intro p _ K _ _ ω eg D κ δ T e w579066 w247127 Q w407988 hω hg hw1 w731111 hw0 w663607 hQ hΔ hmem hle
  obtain ⟨w745081, w081924, hdiff, w547959⟩ := w514587 p K (w101995 K) (w519127 p K) (w519127 p K w579066) w579066 w247127 hg rfl hw1
  have hX : ∀ k : ℕ, w519127 p K (X ((2 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, w732885 p K 2 (by decide), smul_zero, smul_zero]
  have w106157 : (proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ T)).IsWeightedHomogeneous (w499190 ω p) (T * D + 2 * p * eg) := by
    have w455624 := (w739522 (w499190 ω p) _ _).2 w731111
    have w155868 := (w739522 (w499190 ω p) _ _).2 hw0
    rw [Nat.cast_add] at w155868
    have w692474 := (w739522 (w499190 ω p) _ _).2 (w314397 hQ T)
    have h := w330305.w010549 (Fact.out : p.Prime).one_lt.le ω w455624 w155868 w692474
    refine (w739522 (w499190 ω p) _ _).1 ?_
    convert h using 1
    push_cast
    ring
  have w000881 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ w579066 = 0 →
      eval ξ (proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ T)) =
        eval ξ (w519127 p K w579066) ^ (2 * p) * eval ξ Q ^ T := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ T))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, w327511⟩ := Ideal.mem_span_insert.1 hmem
  have w538115 : (w407988 ^ p * Q) ^ T -
      (α * X ((2 : Fin 3), (0 : Fin 2)) ^ (D + κ)) ^ T ∈ Ideal.span {w579066, w247127} := by
    rw [← Ideal.Quotient.eq, w327511]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', w711157⟩ := Ideal.mem_span_pair.1 w538115
  have hc : w519127 p K (w407988 ^ (p * T)) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero (w101995 K) p, zero_mul, zero_mul]
  have w036682 : w407988 ^ (p * T) * proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ T) =
      X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * proj p (w519127 p K) (w519127 p K w579066) w579066 (α ^ T) +
        (proj p (w519127 p K) (w519127 p K w579066) w579066 (w579066 * E) + proj p (w519127 p K) (w519127 p K w579066) w579066 (w247127 * E')) := by
    rw [← w745081 _ _ hc]
    have e' : w407988 ^ (p * T) * Q ^ T =
        X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * α ^ T + (w579066 * E + w247127 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -w711157
    rw [e', w081924, w081924, w745081 _ _ (hX _)]
  rw [mul_comm] at hle
  have w703215 : w407988 ^ (p * T) * proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ T) ∈
      Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, w579066 ^ p, w247127]) := by
    have hsub : Ideal.span {w579066 ^ p, w247127} ≤
        Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, w579066 ^ p, w247127]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [w036682]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (w547959 E).1) (hsub (w547959 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have w480907 : ∀ i, (![X ((2 : Fin 3), (0 : Fin 2)) ^ e, w579066 ^ p, w247127] i).IsWeightedHomogeneous (w499190 ω p)
      (![e, p * (eg + ω 1), p * (eg + ω 1)] i) := by
    intro i
    fin_cases i
    · have h := w314397 (isWeightedHomogeneous_X K (w499190 ω p) ((2 : Fin 3), (0 : Fin 2)))
        e
      simpa [w499190, hω] using h
    · exact w314397 hw0 p
    · exact w663607
  have hPe := (w314397 hΔ (p * T)).mul w106157
  obtain ⟨c, hc, w351557⟩ := w676780 K (w499190 ω p) _ _ _ _ w480907 hPe w703215
  refine ⟨proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ T), c 0, c 1, c 2, w106157, w000881, ?_, (w351557 0).1, (w351557 1).1,
    (w351557 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end w439130.w660845
