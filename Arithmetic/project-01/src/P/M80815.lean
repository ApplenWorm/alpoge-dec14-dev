import P.M45289
import P.M44991
import P.M79828
set_option autoImplicit false

namespace w675311.E
open MvPolynomial

attribute [local irreducible] w141595 w547636 w770926

theorem w978166 : v119115 → w990209 → w491795 := by
  intro o e
  have w144888 : Computable fun σ : ℕ => (σ + 1) * (σ + 1) := ((e.w382273 _ _).2 Computable.succ Computable.succ).2.1
  have w929975 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * (σ + 1)) := ((e.w382273 _ _).2 Computable.succ w144888).2.2.1
  refine ⟨fun σ => (σ + 1) ^ ((σ + 1) * (σ + 1)) * (σ + 1) ^ ((σ + 1) * (σ + 1)) + 1, Computable.succ.comp ((e.w382273 _ _).2 w929975 w929975).2.1, ?_⟩
  intro σ s N n d a b K _ _ F le _ hF H H1
  have d0 := hF.pos
  have H0 := zero_le_one.trans H1
  have w456038 : (s + 1) * d ≤ (σ + 1) * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
  have w475049 : (d + 1) ^ ((s + 1) * N) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos (Nat.mul_le_mul (by omega) (by omega)))
  have w303567 : N ^ ((s + 1) * d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos w456038)
  have w824431 : (s + 1) * d ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := w456038.trans (Nat.lt_pow_self (by omega)).le
  have w353047 : Fintype.card (w141595 s N d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Fintype.card_coe _).le.trans ((w387398.card s N d).trans w475049)
  beta_reduce
  generalize (σ + 1) ^ ((σ + 1) * (σ + 1)) = A at w475049 w303567 w824431 w353047
  have c1 : (1 : ℝ) ≤ (A * A + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos _)
  refine ⟨fun g h1 h2 α => ⟨(o.w547636 s N K F).2.2.2.2.2.2.2.2.1 (integralClosure ℤ K).toSubring g (fun α => (h1 α).1) (fun i j => (h2 i j).1) α, fun ι => ?_⟩, fun h => ?_⟩
  · obtain ⟨m1, -, -, -, w066881⟩ := (o.w547636 s N K F).2.2.2.2.2.1 ℂ ι
    rw [← coeff_map, m1]
    exact (w387398.v121055 (w066881 d hF.w248965) H0 (fun α => by rw [coeff_map]; exact (h1 α).2 ι) (fun i j => (h2 i j).2 ι) α).trans
      (w116837.up H1 (Nat.cast_le.2 ((Nat.mul_le_mul w475049 w303567).trans (Nat.le_succ _))) (Nat.succ_le_succ (w824431.trans (Nat.le_mul_self A))))
  choose u u0 u1 w780697 using fun α : w141595 s N d => (h α.1).1
  have t1 := w116837.w512971 u1
  refine ⟨∏ α, u α, Finset.prod_pos fun α _ => u0 α, t1.trans ((one_mul _).ge.trans (w116837.up H1 c1 (w353047.trans ((Nat.le_mul_self A).trans (Nat.le_succ _))))), fun α => ?_⟩
  rw [coeff_C_mul]
  refine ⟨?_, fun ι => ?_⟩
  · by_cases m : α ∈ w141595 s N d
    · obtain ⟨w, hw⟩ := (Finset.dvd_prod_of_mem u (Finset.mem_univ ⟨α, m⟩)).trans (dvd_pow_self _ (Nat.mul_pos s.succ_pos d0).ne')
      have q := (w780697 ⟨α, m⟩).nsmul w
      rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm w, ← hw, Nat.cast_pow] at q
    · rw [notMem_support_iff.1 fun z => m (hF.w248965 z), mul_zero]
      exact isIntegral_zero
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _) ((h α).2 ι) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_succ]
    exact (one_mul _).ge.trans (w116837.up H1 c1 (Nat.succ_le_succ (Nat.mul_le_mul w353047 w824431)))

end w675311.E
