module
public import P.M28838
public import P.M47451

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {k K : Type} [Field k] [Field K] [Algebra k K] {b : w201712 s k} {η : s.w114624} {x y : K}
  {sc : w852238 s.σ.g → k}

namespace w201712

theorem w466675 (b : w201712 s k) (sc : w852238 s.σ.g → k) (η : s.w114624) (x : K) :
    (b.v761929 sc η).v724479 x = aeval x (b.w393044 η) := rfl

theorem w203847 : (b.v761929 sc η).v080867 x y (.inr true) =
    algebraMap k K (sc (.inr true)) * aevalAeval x y (b.w611455 η) := by
  simp [w390194.v080867, v761929, w119141.w382562]

theorem w427281 : (b.v761929 sc η).v080867 x y (.inr false) = algebraMap k K (sc (.inr false)) * y := by
  simp [w390194.v080867, v761929, w119141.w382562]

theorem w701941 (D : Derivation k K K) : D (aeval x (b.w393044 η)) =
    algebraMap k K (b.w774887 η) * aeval x (derivative (b.w418377 η)) * D x := by
  rw [Derivation.map_aeval, w393044, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_C, sub_zero, map_mul, aeval_C, smul_eq_mul]

theorem w427319 (h : w609803.v782116 b.branch b.core) {q : w483981 (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) :
    b.v455516 q = v370472.w252216 b.v080867 q := by
  have hi := h.inverse _ _ hq
  have w713276 : b.v080867 q.2.2.1 - b.v080867 q.2.2.2 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [v455516, v370472.w252216, eq_div_iff w713276, mul_assoc, mul_comm (b.branch _), v080867, v080867, hi, mul_one]

theorem w844330 (h : w609803.v782116 b.branch b.core) (v : v189202 (Fin s.β.r)) :
    w473284 b.v455516 v = w473284 (v370472.w252216 b.v080867) v := by
  obtain ⟨⟨T, i, j⟩, hij, w941877, w415066⟩ := v
  simp only [w473284, v370472.w617463, v370472.w379305]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [w427319 h (Ne.symm hij)]
  · rw [w427319 h (q := (j, i, l, i)) fun e => hl (by rw [show l = i from e]; exact w941877)]

theorem w695494 (h : w609803.v782116 b.branch b.core) (v : v189202 (Fin s.β.r)) (x : K) :
    aeval x (b.w393044 (.inr v)) = (aeval x (w609803.w270279 b.branch) - algebraMap k K (b.v080867 v.1.2.1)) /
      algebraMap k K (b.v080867 v.1.2.2 - b.v080867 v.1.2.1) := by
  have hi := h.inverse _ _ (Ne.symm v.2.1)
  have w713276 : b.v080867 v.1.2.2 - b.v080867 v.1.2.1 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [eq_div_iff ((_root_.map_ne_zero _).2 w713276), w393044, map_mul, aeval_C, map_sub, aeval_C]
  simp only [w774887, v903378, w418377, Sum.elim_inr]
  rw [mul_comm, ← mul_assoc, ← map_mul, v080867, v080867, hi, map_one, one_mul]

theorem w453918 (v : v189202 (Fin s.β.r)) (x y : K) :
    aevalAeval x y (b.w611455 (.inr v)) = aeval (aeval x (b.w393044 (.inr v))) (w473284 b.v455516 v) := by
  rw [w611455, aevalAeval_C, aeval_comp]

private theorem w776169.v137001 (hb : b.w776169) : b.denom η ≠ 0 := by
  intro h0
  have h1 := hb.nonzero η
  rw [w974128, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

variable (hb : b.w776169) (hxy : w309741 x y (b.w399135 (s.w702092 η)))
  (hG : aevalAeval x y (derivative (b.w399135 (s.w702092 η))) ≠ 0)
include hb hxy

theorem w776169.w021219 : Transcendental k (aeval x (b.w393044 η)) :=
  (w322866 hb.branch (fun _ => 0) η).w021219 (s.w640541 η) hxy

theorem w776169.w702224 : aeval (aeval x (b.w393044 η)) (b.denom η) ≠ 0 := fun h0 =>
  hb.v137001 (transcendental_iff.1 (hb.w021219 hxy) _ h0)

theorem w776169.w765667 {t : w130153 (w852238 s.σ.g) s.w252263 k}
    (ht : t.w009652 (b.v761929 sc η) s.σ.w095456 (s.w044206 η)) :
    t.w165908 (aeval x (b.w393044 η)) ((b.v761929 sc η).v080867 x y) :=
  ((w130153.w960162 (w322866 hb.branch sc η) (by have := v088177.w234588 s.σ; omega)
    (s.w640541 η) hxy (hb.v137001)).1 ht).2

private theorem w776169.w782361 :
    aevalAeval x y (b.w810337 η) * (aevalAeval x y (derivative (b.w399135 (s.w702092 η))) ^ s.σ.w095456 *
      aeval x (derivative (b.w418377 η))) = algebraMap k K (b.v200100 η) * aevalAeval x y (b.w611455 η) *
        aeval (aeval x (b.w393044 η)) (b.denom η) := by
  have h := map_dvd (aevalAeval x y) (hb.w810337 η)
  rw [hxy.aeval_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa only [map_mul, map_pow, aevalAeval_C, aeval_C, aeval_comp] using h

include hG

theorem w776169.w313070 : aevalAeval x y (b.w611455 η) ≠ 0 := by
  rcases η with c | v
  · show aevalAeval x y (derivative (b.w399135 c) ^ s.σ.w095456) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hG
  · rw [w453918]
    refine fun h0 => ?_
    have hp := transcendental_iff.1 (hb.w021219 hxy) _ h0
    simp only [w473284, v370472.w617463, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hp
    obtain ⟨l, hl⟩ := hp
    unfold v370472.w379305 at hl
    split_ifs at hl
    · exact X_sub_C_ne_zero _ hl
    · have := congrArg (coeff · 0) hl
      simp at this

theorem w776169.w043227 {D : Derivation k K K} (hD : D x ≠ 0) :
    D (aeval x (b.w393044 η)) ≠ 0 := by
  have hunit : b.v200100 η * b.w774887 η = 1 := (w322866 hb.branch (fun _ => 0) η).unit
  have hρ : b.v200100 η ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  have w550054 : b.w774887 η ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  have hr : aevalAeval x y (b.w810337 η) * (aevalAeval x y (derivative (b.w399135 (s.w702092 η))) ^
      s.σ.w095456 * aeval x (derivative (b.w418377 η))) ≠ 0 := by
    rw [hb.w782361 hxy]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hρ) (hb.w313070 hxy hG))
      (hb.w702224 hxy)
  rw [w701941]
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 w550054) (right_ne_zero_of_mul (right_ne_zero_of_mul hr))) hD

theorem w776169.w615707 (D : Derivation k K K) (i : w962455 s.σ.g) {h : K}
    (hh : aevalAeval x y (b.w136368 (s.w702092 η) (s.basis i)) * D x ^ i.1.1 =
      h * aevalAeval x y (derivative (b.w399135 (s.w702092 η))) ^ (i.1.1 * s.σ.w095456)) :
    (b.v761929 sc η).v080867 x y (.inl i) * D (aeval x (b.w393044 η)) ^ i.1.1 =
      algebraMap k K (sc (.inl i)) * h * aevalAeval x y (b.w611455 η) ^ i.1.1 := by
  have hunit : b.v200100 η * b.w774887 η = 1 := (w322866 hb.branch (fun _ => 0) η).unit
  have w296089 := hb.w702224 hxy (η := η)
  have he := hb.w782361 hxy
  set w387423 := aeval (aeval x (b.w393044 η)) (b.denom η)
  set w207723 := aevalAeval x y (derivative (b.w399135 (s.w702092 η)))
  set cof := aevalAeval x y (b.w810337 η)
  set P := aeval x (derivative (b.w418377 η))
  set μ := aevalAeval x y (b.w611455 η)
  have key : w207723 ^ s.σ.w095456 * (cof * algebraMap k K (b.w774887 η) * P / w387423) = μ := by
    rw [← mul_div_assoc, div_eq_iff w296089]
    calc w207723 ^ s.σ.w095456 * (cof * algebraMap k K (b.w774887 η) * P)
        = algebraMap k K (b.w774887 η) * (cof * (w207723 ^ s.σ.w095456 * P)) := by ring
      _ = algebraMap k K (b.v200100 η * b.w774887 η) * μ * w387423 := by rw [he, map_mul]; ring
      _ = μ * w387423 := by rw [hunit, map_one, one_mul]
  have w573381 : (b.v761929 sc η).v080867 x y (.inl i) =
      algebraMap k K (sc (.inl i)) * aevalAeval x y (b.w136368 (s.w702092 η) (s.basis i)) * cof ^ i.1.1 /
        w387423 ^ i.1.1 := by
    rw [w390194.v080867, w466675]
    simp [v761929, w119141.w382562, w387423, cof, mul_assoc]
  rw [w573381, w701941, ← key]
  calc algebraMap k K (sc (.inl i)) * aevalAeval x y (b.w136368 (s.w702092 η) (s.basis i)) * cof ^ i.1.1 /
        w387423 ^ i.1.1 * (algebraMap k K (b.w774887 η) * P * D x) ^ i.1.1
      = algebraMap k K (sc (.inl i)) * (aevalAeval x y (b.w136368 (s.w702092 η) (s.basis i)) * D x ^ i.1.1) *
          (cof * algebraMap k K (b.w774887 η) * P / w387423) ^ i.1.1 := by ring
    _ = _ := by rw [hh, mul_comm (i.1.1 : ℕ), pow_mul]; ring

end w201712

end w439130.w250134
