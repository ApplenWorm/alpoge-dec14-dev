module
public import P.M09210

public section

namespace w439130.v262029.v131027

open w387988 PowerSeries Function.Periodic Real

namespace w856642

def w011663 (P : PowerSeries ℤ) (q x : ℂ) : Prop :=
  Summable (fun m => ‖((coeff m P : ℤ) : ℂ) * q ^ m‖) ∧ HasSum (fun m => ((coeff m P : ℤ) : ℂ) * q ^ m) x

theorem w131442 (r : ℕ) (q : ℂ) : w011663 (X ^ r) q (q ^ r) := by
  have h : HasSum (fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) (q ^ r) := by
    convert hasSum_single (f := fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) r
      (fun m hm => by simp [coeff_X_pow, hm]) using 1
    simp [coeff_X_pow]
  refine ⟨?_, h⟩
  exact (hasSum_single (f := fun m => ‖((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m‖) r
    (fun m hm => by simp [coeff_X_pow, hm])).summable

theorem w011663.mul {P Q : PowerSeries ℤ} {q x y : ℂ} (hP : w011663 P q x) (hQ : w011663 Q q y) :
    w011663 (P * Q) q (x * y) := by
  have key : (fun m => ((coeff m (P * Q) : ℤ) : ℂ) * q ^ m) = fun m =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, (((coeff kl.1 P : ℤ) : ℂ) * q ^ kl.1) * (((coeff kl.2 Q : ℤ) : ℂ) * q ^ kl.2) := by
    funext m
    rw [coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl w794563 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at w794563
    rw [← w794563, pow_add]
    push_cast
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.1 hQ.1
  refine ⟨(summable_congr fun m => congrArg norm (congrFun key m)).mpr hs, ?_⟩
  rw [key]
  convert hs.of_norm.hasSum using 1
  rw [← hP.2.tsum_eq, ← hQ.2.tsum_eq]
  exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.1 hQ.1

theorem w011663.pow {P : PowerSeries ℤ} {q x : ℂ} (hP : w011663 P q x) (s : ℕ) :
    w011663 (P ^ s) q (x ^ s) := by
  induction s with
  | zero => simpa using w131442 0 q
  | succ s ih => simpa [pow_succ] using ih.mul hP

noncomputable def w714743 (p : ℕ) (P : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun m => if p ∣ m then coeff (m / p) P else 0

theorem w011663.w029689 {P : PowerSeries ℤ} {p : ℕ} (hp : 0 < p) {q x : ℂ}
    (hP : w011663 P (q ^ p) x) : w011663 (w714743 p P) q x := by
  have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b h => by
    simpa [hp.ne'] using h
  have hcomp : (fun m => ((coeff m (w714743 p P) : ℤ) : ℂ) * q ^ m) ∘ (fun k : ℕ => p * k) =
      fun k => ((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k := by
    funext k
    simp [w856642.w714743, coeff_mk, hp.ne', pow_mul]
  have w579418 : ∀ m ∉ Set.range (fun k : ℕ => p * k),
      ((coeff m (w714743 p P) : ℤ) : ℂ) * q ^ m = 0 := by
    intro m hm
    have : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [w856642.w714743, coeff_mk, this]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun m hm => by simp [w579418 m hm])]
    have : (fun m => ‖((coeff m (w714743 p P) : ℤ) : ℂ) * q ^ m‖) ∘ (fun k : ℕ => p * k) =
        fun k => ‖((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k‖ := by
      funext k
      exact congrArg norm (congrFun hcomp k)
    rw [this]
    exact hP.1
  · rw [← hinj.hasSum_iff w579418, hcomp]
    exact hP.2

theorem w651967 {p n s k : ℕ} (h : w629690 p n s k) : 24 ∣ n + s * p := by
  rcases h with ⟨hn, w376869, ⟨h3, rfl, -⟩ | ⟨h3, rfl, -⟩⟩ <;> omega

end w856642

open w856642 in
theorem w974752 (w573381 : w871788) (he : w478369) :
    w342660 := by
  intro p n s k _ κ hp ht hκ x
  obtain ⟨b, hb, w055743⟩ := w573381 p n κ hp ht.1 hκ x
  obtain ⟨c, -, hc⟩ := he
  obtain ⟨r, hr⟩ := w651967 ht
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun m => coeff m (X ^ r * PowerSeries.mk b * w714743 p (PowerSeries.mk c ^ s)), b, fun τ => ⟨?_, (hb τ).2⟩, w055743⟩
  have w357838 : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have h1 : qParam 1 (τ : ℂ) = qParam p (τ : ℂ) ^ p := by
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hE : w011663 (PowerSeries.mk c) (qParam p (τ : ℂ) ^ p) (∏' m : ℕ, (1 - qParam 1 (τ : ℂ) ^ (m + 1))) := by
    rw [← h1]
    simpa [w011663, coeff_mk] using hc _ (norm_qParam_lt_one one_pos τ.im_pos)
  have hB : w011663 (PowerSeries.mk b) (qParam p (τ : ℂ)) (w453003 κ τ x / qParam (24 * p) τ ^ n) := by
    simpa [w011663, coeff_mk] using hb τ
  have w264725 := ((w131442 r _).mul hB).mul ((hE.pow s).w029689 hp0)
  convert w264725.2 using 1
  have hq : qParam p (τ : ℂ) ^ r = qParam (24 * p) (τ : ℂ) ^ n * qParam 24 (τ : ℂ) ^ s := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have : ((n : ℂ) + s * p) = 24 * r := by exact_mod_cast hr
    push_cast
    field_simp
    linear_combination (-(τ : ℂ)) * this
  have hQ : qParam (24 * p) (τ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
  rw [w349535, ModularForm.eta, hq]
  field_simp
  ring

end w439130.v262029.v131027
