import P.M31988
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w119390
open NumberField Finset
open Module (finrank)
open E (w870640)
open w209888.w119390 (w800825)
variable {K : Type} [Field K]
variable [NumberField K]
theorem w753636 [w399838.T.Sc] : w581521.w608183.T.w815190 := fun d => ⟨3 ^ d + 2 * d, fun F _ N hd h => by
  refine (Set.encard_le_encard fun χ c => ?_).trans ((Set.encard_image_le (fun α : 𝓞 F => algebraMap F ℂ α / N) _).trans
    ((w670094 h).trans (Nat.cast_le.2 ?_)))
  · exact (w104446 (algebraMap F ℂ) (x := ⟨χ, c.1⟩) c.2.1 c.2.2).imp fun α e =>
      ⟨e.1, (congrArg (· / (N : ℂ)) e.2).trans (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.ne'))⟩
  rw [mul_comm, ← pow_add]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right three_pos hd).trans (Nat.le_add_right _ _))
    (Nat.pow_le_pow_right (card_pos.2 ⟨1, Nat.one_mem_divisors.2 h.ne'⟩)
      (le_trans (by omega) (Nat.le_add_left (2 * d) _)))⟩
theorem w467639 [w399838.T.Sc] : w581521.w608183.T.w164138 := fun d => ⟨(d.factorial + d * d) * 2, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, w456038, w475049⟩ := w050415 m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => w475049 (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := w800825 (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (w044710 (T := T d) (fun z _ => m (w456038.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩
end w581521.w608183.w119390
