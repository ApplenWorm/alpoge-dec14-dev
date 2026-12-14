import Mathlib
import P.M33870
import P.M00242

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w670003 {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (w513829 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i)) :
    ∃ σ : Equiv.Perm ι, ∀ i, ∃ α : K, α ≠ 0 ∧
      FractionalIdeal.dual ℤ ℚ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
          ((J (σ i) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  let e : ι ≃ ClassGroup (𝓞 K) := Equiv.ofBijective _ w513829
  have hd : ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → FractionalIdeal.dual ℤ ℚ I ≠ 0 :=
    fun I hI => FractionalIdeal.dual_ne_zero ℤ ℚ hI
  let d : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ (hd 1 one_ne_zero)
  let f : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
    (Equiv.inv _).trans (Equiv.mulLeft (ClassGroup.mk K d))
  refine ⟨(e.trans f).trans e.symm, fun i => ?_⟩
  set j := ((e.trans f).trans e.symm) i with hj
  have w977828 : ClassGroup.mk0 (J j) = ClassGroup.mk K d * (ClassGroup.mk0 (J i))⁻¹ := by
    have h : e j = f (e i) := by
      simp only [hj, Equiv.trans_apply, Equiv.apply_symm_apply]
    simpa only [e, f, Equiv.ofBijective_apply, Equiv.trans_apply, Equiv.inv_apply,
      Equiv.coe_mulLeft] using h
  have hJi : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    (FractionalIdeal.mk0 K (J i)).ne_zero
  let u : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ (hd _ hJi)
  have hu : u = d * (FractionalIdeal.mk0 K (J i))⁻¹ := by
    apply Units.ext
    simp only [u, d, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val,
      FractionalIdeal.coe_mk0]
    exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ (L := K) (B := 𝓞 K) _
  have w062960 : ClassGroup.mk K (u * (FractionalIdeal.mk0 K (J j))⁻¹) = 1 := by
    rw [map_mul, map_inv, ClassGroup.mk_mk0, w977828, hu, map_mul, map_inv, ClassGroup.mk_mk0,
      mul_inv_cancel]
  obtain ⟨α, hα⟩ := (FractionalIdeal.isPrincipal_iff _).1 (ClassGroup.mk_eq_one_iff.1 w062960)
  refine ⟨α, ?_, ?_⟩
  · rintro rfl
    rw [FractionalIdeal.spanSingleton_zero] at hα
    exact Units.ne_zero _ hα
  · calc FractionalIdeal.dual ℤ ℚ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          = (u : FractionalIdeal (𝓞 K)⁰ K) := rfl
      _ = ((u * (FractionalIdeal.mk0 K (J j))⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) * (FractionalIdeal.mk0 K (J j) : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [← Units.val_mul, inv_mul_cancel_right]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
            ((J j : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [hα, FractionalIdeal.coe_mk0]

end w838313

end v648205
