import Mathlib
import P.M33870
import P.M00242
import P.M79702

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
open Ideal in
private theorem w779520 (I : Ideal (𝓞 K)) (a : 𝓞 K) :
    IsCoprime (span {a}) I ↔ ∃ u : 𝓞 K, u * a - 1 ∈ I := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hi
    refine ⟨u, ?_⟩
    have : u * a - 1 = -j := by rw [← hij]; ring
    rw [this]
    exact I.neg_mem hj
  · rintro ⟨u, hu⟩
    refine ⟨u * a, Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩, 1 - u * a, ?_, by ring⟩
    have : 1 - u * a = -(u * a - 1) := by ring
    rw [this]
    exact I.neg_mem hu

open Ideal in
private theorem w469321 (c : w043154 K) (htop : c.modulus = ⊤) (a : 𝓞 K) :
    w563351 c a = 1 := by
  by_cases ha : a = 0
  · simp [w563351, ha, htop]
  · have h1 : c.toFun (span {a}) = w194233 c.w340140 (a : K) := by
      rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top)]
      rfl
    have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
    simp only [w563351, ha, ite_false]
    rw [h1, w332677 _ ha']

open Ideal in
private theorem w384497 (c : w043154 K) (htop : c.modulus ≠ ⊤) {a : 𝓞 K}
    (ha : a ∈ c.modulus) : w563351 c a = 0 := by
  by_cases h0 : a = 0
  · simp [w563351, h0, htop]
  · have w713276 : span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact h0
    have hnc : ¬ IsCoprime (span {a}) c.modulus := by
      rw [w779520]
      rintro ⟨u, hu⟩
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = u * a - (u * a - 1) := by ring
      rw [this]
      exact c.modulus.sub_mem (c.modulus.mul_mem_left u ha) hu
    have hz : c.toFun (span {a}) = 0 := ((c.eq_zero_iff _ w713276).mpr hnc)
    simp only [w563351, h0, ite_false]
    rw [hz, zero_mul]

open Ideal in
private theorem w747494 (c : w043154 K) {x : 𝓞 K} (hx : x ≠ 0)
    (h : x - 1 ∈ c.modulus) : w563351 c x = 1 := by
  have h1 : c.toFun (span {x}) = w194233 c.w340140 (x : K) := by
    rw [c.map_span x hx h]
    rfl
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  simp only [w563351, hx, ite_false]
  rw [h1, w332677 _ hx']

open Ideal in
theorem w823856 (c : w043154 K) {a b : 𝓞 K} (h : a - b ∈ c.modulus) :
    w563351 c a = w563351 c b := by
  by_cases htop : c.modulus = ⊤
  · rw [w469321 c htop, w469321 c htop]
  by_cases haM : a ∈ c.modulus
  · have w774095 : b ∈ c.modulus := by
      have : b = a - (a - b) := by ring
      rw [this]; exact c.modulus.sub_mem haM h
    rw [w384497 c htop haM, w384497 c htop w774095]
  have w774095 : b ∉ c.modulus := by
    intro hb
    apply haM
    have : a = (a - b) + b := by ring
    rw [this]; exact c.modulus.add_mem h hb
  have ha0 : a ≠ 0 := fun h0 => haM (h0 ▸ c.modulus.zero_mem)
  have w055743 : b ≠ 0 := fun h0 => w774095 (h0 ▸ c.modulus.zero_mem)
  by_cases w734129 : IsCoprime (span {a}) c.modulus
  · obtain ⟨u, hu⟩ := (w779520 _ a).mp w734129
    have w108786 : u * b - 1 ∈ c.modulus := by
      have : u * b - 1 = (u * a - 1) - u * (a - b) := by ring
      rw [this]
      exact c.modulus.sub_mem hu (c.modulus.mul_mem_left u h)
    have w713276 : ∀ {x : 𝓞 K}, x - 1 ∈ c.modulus → x ≠ 0 := by
      intro x hx hx0
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = -(x - 1) := by rw [hx0]; ring
      rw [this]; exact c.modulus.neg_mem hx
    have w986238 := w747494 c (w713276 hu) hu
    have w779527 := w747494 c (w713276 w108786) w108786
    rw [w577049] at w986238 w779527
    have hu0 : w563351 c u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at w986238; exact zero_ne_one w986238
    exact mul_left_cancel₀ hu0 (w986238.trans w779527.symm)
  · have hcb : ¬ IsCoprime (span {b}) c.modulus := by
      intro hcb
      apply w734129
      obtain ⟨u, hu⟩ := (w779520 _ b).mp hcb
      refine (w779520 _ a).mpr ⟨u, ?_⟩
      have : u * a - 1 = (u * b - 1) + u * (a - b) := by ring
      rw [this]
      exact c.modulus.add_mem hu (c.modulus.mul_mem_left u h)
    have hna : span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha0
    have hnb : span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact w055743
    have w276667 : c.toFun (span {a}) = 0 := (c.eq_zero_iff _ hna).mpr w734129
    have w965372 : c.toFun (span {b}) = 0 := (c.eq_zero_iff _ hnb).mpr hcb
    simp only [w563351, ha0, w055743, ite_false]
    rw [w276667, w965372, zero_mul, zero_mul]

end w838313

end v648205
