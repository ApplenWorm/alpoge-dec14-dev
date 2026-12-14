import Mathlib
import P.M33870
import P.M00242
import P.M32659

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
noncomputable def w652678 (c : w043154 K) (J : Ideal (𝓞 K)) (x : K) : ℂ :=
  if h : ∃ a : 𝓞 K, (a : K) = x then w563351 c h.choose / c.toFun J else 0

theorem w592078 (c : w043154 K) (J : Ideal (𝓞 K)) (a : 𝓞 K) :
    w652678 c J (a : K) = w563351 c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb : h.choose = a := RingOfIntegers.ext h.choose_spec
  unfold w652678
  rw [dite_eq_left h, hb]

theorem w170870 (c : w043154 K) (J : Ideal (𝓞 K)) (ε : (𝓞 K)ˣ) (x : K) :
    w652678 c J ((ε : 𝓞 K) * x) * w194233 c.w340140 ((ε : 𝓞 K) : K) = w652678 c J x := by
  have hε : ((ε : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  by_cases hx : ∃ a : 𝓞 K, (a : K) = x
  · obtain ⟨a, rfl⟩ := hx
    have e : ((ε : 𝓞 K) : K) * (a : K) = (((ε : 𝓞 K) * a : 𝓞 K) : K) := by push_cast; rfl
    rw [e, w592078, w592078, w288902]
    have hs := w332677 c.w340140 hε
    calc w194233 c.w340140 ((ε : 𝓞 K) : K) * w563351 c a / c.toFun J * w194233 c.w340140 ((ε : 𝓞 K) : K)
        = (w194233 c.w340140 ((ε : 𝓞 K) : K) * w194233 c.w340140 ((ε : 𝓞 K) : K)) * w563351 c a
            / c.toFun J := by ring
      _ = w563351 c a / c.toFun J := by rw [hs, one_mul]
  · have hx' : ¬ ∃ a : 𝓞 K, (a : K) = (ε : 𝓞 K) * x := by
      rintro ⟨b, hb⟩
      apply hx
      refine ⟨((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b, ?_⟩
      have h1 : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 := by
        rw [← map_mul (algebraMap (𝓞 K) K), Units.inv_mul, map_one]
      calc ((((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b : 𝓞 K) : K)
          = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (b : K) := map_mul (algebraMap (𝓞 K) K) _ _
        _ = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) * x := by rw [hb, mul_assoc]
        _ = x := by rw [h1, one_mul]
    unfold w652678
    rw [dite_eq_right hx', dite_eq_right hx, zero_mul]

theorem w660033 (c : w043154 K) (J : Ideal (𝓞 K)) {x m : K}
    (hx : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K))
    (hm : m ∈ ((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    w652678 c J (x + m) = w652678 c J x := by
  obtain ⟨x', w179130, hxe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx
  obtain ⟨m', hm', w049095⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hm
  have hle : c.modulus * J ≤ c.modulus := Ideal.mul_le_left
  have hm1 : m' ∈ c.modulus := hle hm'
  have ex : ((x' : 𝓞 K) : K) = x := hxe
  have e : (((x' + m' : 𝓞 K)) : K) = x + m := by
    rw [← hxe, ← w049095]
    exact map_add (algebraMap (𝓞 K) K) x' m'
  have hs : (x' + m') - x' ∈ c.modulus := by
    rw [add_sub_cancel_left]
    exact hm1
  rw [← e, ← ex, w592078, w592078, w823856 c hs]

theorem w741864 (c : w043154 K) (J : Ideal (𝓞 K)) (x : K) :
    ‖w652678 c J x‖ ≤ ‖c.toFun J‖⁻¹ := by
  unfold w652678
  split_ifs with h
  · rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) (w223954 c _)
  · rw [norm_zero]
    exact inv_nonneg.2 (norm_nonneg _)

end w838313

end v648205
