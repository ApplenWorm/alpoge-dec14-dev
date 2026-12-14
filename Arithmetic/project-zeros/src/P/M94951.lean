import Mathlib
import P.M33870
import P.M00242
import P.M97887

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w204560 (c : w043154 K) (J : (Ideal (𝓞 K))⁰)
    (w513829 : IsCoprime (J : Ideal (𝓞 K)) c.modulus) :
    w195822 (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup
        (((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K).toAddSubgroup (w652678 c J) 0 =
      (c.toFun J)⁻¹ * w753007 c := by
  classical
  set Λ : AddSubgroup K := (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K).toAddSubgroup with hΛ
  set M : AddSubgroup K := (((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K).toAddSubgroup with hM
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have w172353 : ∀ (I : Ideal (𝓞 K)) (x : K), x ∈ (((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K).toAddSubgroup) ↔ ∃ a ∈ I, algebraMap (𝓞 K) K a = x := by
    intro I x
    rw [Submodule.mem_toAddSubgroup, FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal]
  have hex : ∀ x : Λ, ∃ a ∈ (J : Ideal (𝓞 K)), algebraMap (𝓞 K) K a = x := fun x =>
    (w172353 _ _).1 x.2
  let pre : Λ → 𝓞 K := fun x => (hex x).choose
  have w460445 : ∀ x : Λ, pre x ∈ (J : Ideal (𝓞 K)) := fun x => (hex x).choose_spec.1
  have w669653 : ∀ x : Λ, algebraMap (𝓞 K) K (pre x) = x := fun x => (hex x).choose_spec.2
  have pre_eq : ∀ (x : Λ) (a : 𝓞 K), algebraMap (𝓞 K) K a = x → pre x = a := fun x a h =>
    hinj (by rw [w669653, h])
  have w433247 : ∀ x y : Λ, pre (x + y) = pre x + pre y := fun x y =>
    pre_eq _ _ (by rw [map_add, w669653, w669653]; rfl)
  let ψ : Λ →+ 𝓞 K ⧸ c.modulus :=
    AddMonoidHom.mk' (fun x => Ideal.Quotient.mk c.modulus (pre x))
      (fun x y => by simp only [w433247, map_add])
  have hψ : ∀ x : Λ, ψ x = Ideal.Quotient.mk c.modulus (pre x) := fun _ => rfl
  have hinf : c.modulus ⊓ (J : Ideal (𝓞 K)) = c.modulus * J :=
    (Ideal.mul_eq_inf_of_isCoprime w513829.symm).symm
  have w441061 : M.addSubgroupOf Λ = ψ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem,
      w172353]
    constructor
    · rintro ⟨a, ha, hax⟩
      rw [pre_eq x a hax]
      exact (Ideal.mul_le_inf.trans inf_le_left) ha
    · intro h
      refine ⟨pre x, ?_, w669653 x⟩
      rw [← hinf]
      exact ⟨h, w460445 x⟩
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : (1 : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ⊔ c.modulus := by
      rw [(Ideal.isCoprime_iff_sup_eq).1 w513829]; exact Submodule.mem_top
    obtain ⟨j, hj, m, hm, hjm⟩ := Submodule.mem_sup.1 h1
    have w004750 : z * j ∈ (J : Ideal (𝓞 K)) := Ideal.mul_mem_left _ z hj
    refine ⟨⟨algebraMap (𝓞 K) K (z * j), (w172353 _ _).2 ⟨z * j, w004750, rfl⟩⟩, ?_⟩
    rw [hψ, pre_eq _ (z * j) rfl, Ideal.Quotient.eq]
    have : z * j - z = -(z * m) := by
      have : z = z * j + z * m := by rw [← mul_add, hjm, mul_one]
      nth_rewrite 2 [this]; ring
    rw [this]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ z hm)
  let e : (Λ ⧸ M.addSubgroupOf Λ) ≃+ (𝓞 K ⧸ c.modulus) :=
    (QuotientAddGroup.quotientAddEquivOfEq w441061).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  have he : ∀ x : Λ, e (x : Λ ⧸ M.addSubgroupOf Λ) = ψ x := fun _ => rfl
  have hcard : Nat.card (Λ ⧸ M.addSubgroupOf Λ) = Nat.card (𝓞 K ⧸ c.modulus) :=
    Nat.card_congr e.toEquiv
  have w167635 : ∀ r : Λ ⧸ M.addSubgroupOf Λ,
      w652678 c J ((Quotient.out r : Λ) : K) *
          exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * 0) : ℚ) : ℂ)) =
        (fun y : 𝓞 K ⧸ c.modulus => (c.toFun J)⁻¹ * w563351 c (Quotient.out y)) (e.toEquiv r) := by
    intro r
    simp only [mul_zero, map_zero, Rat.cast_zero, Complex.exp_zero, mul_one]
    have hr : e r = Ideal.Quotient.mk c.modulus (pre (Quotient.out r)) := by
      rw [← hψ, ← he, QuotientAddGroup.out_eq']
    have hx : ((Quotient.out r : Λ) : K) = ((pre (Quotient.out r) : 𝓞 K) : K) :=
      (w669653 _).symm
    rw [hx, w592078, div_eq_inv_mul]
    congr 1
    apply w823856
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    exact hr.symm
  unfold w195822 w753007
  rw [finsum_congr w167635, finsum_comp_equiv e.toEquiv (f := fun y : 𝓞 K ⧸ c.modulus =>
      (c.toFun J)⁻¹ * w563351 c (Quotient.out y)), ← mul_finsum, hcard]
  ring

end w838313

end v648205
