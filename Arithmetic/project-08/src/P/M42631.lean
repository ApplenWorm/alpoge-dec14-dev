module
public import P.M54281

@[expose] public section

namespace w439130.v262029.v131027

open Finset

private theorem w065468 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) : (p : K) ≠ 0 := by
  intro hp
  have hchar : ringChar K = p := by
    have hdvd : ringChar K ∣ p := (CharP.cast_eq_zero_iff K (ringChar K) p).mp hp
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h | h
    · exact absurd h CharP.ringChar_ne_one
    · exact h
  have : CharP K p := ringChar.of_eq hchar
  apply hψ
  ext x
  have w462571 : ψ x ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have w579418 : (ψ x - 1) ^ p = 0 := by rw [sub_pow_char, w462571, one_pow, sub_self]
  rw [AddChar.one_apply]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp w579418)

private theorem w011696 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) (k : ZMod p) :
    ∑ s : ZMod p, ψ (s * k) = if k = 0 then (p : K) else 0 := by
  rw [AddChar.sum_mulShift k (AddChar.IsPrimitive.of_ne_one hψ)]
  split_ifs <;> simp [ZMod.card]

private theorem w727259 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) {ι : Type} (S : Finset ι) (f a b : ι → ZMod p)
    (c : ι → K) (hsum : ∀ s t : ZMod p, ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) = 0)
    (z t : ZMod p) :
    (p : K) * ∑ i ∈ S with f i = z, c i * ψ (a i * t ^ 2 + b i * t) = 0 := by
  classical
  have hshift : ∀ i s, ψ (-z * s) * ψ (f i * s + a i * t ^ 2 + b i * t) =
      ψ (s * (f i - z)) * ψ (a i * t ^ 2 + b i * t) := by
    intro i s
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc (p : K) * ∑ i ∈ S with f i = z, c i * ψ (a i * t ^ 2 + b i * t)
      = ∑ i ∈ S, c i * ψ (a i * t ^ 2 + b i * t) * ∑ s : ZMod p, ψ (s * (f i - z)) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [w011696 hψ]
        simp only [sub_eq_zero]
        split_ifs <;> ring
    _ = ∑ s : ZMod p, ψ (-z * s) * ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
        linear_combination (c i) * (hshift i s).symm
    _ = 0 := by simp [hsum]

theorem w448305 : w201438 := by
  intro w994320 p _ K _ ψ ι S f a b c R hψ hR w402548 hcard hsum i hi
  classical
  set T := S.filter fun j => f j = f i
  have w941877 : i ∈ T := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hinj : Set.InjOn (fun j => (a j, b j)) T := by
    intro j hj k hk hjk
    rw [Finset.mem_coe, Finset.mem_filter] at hj hk
    simp only [Prod.mk.injEq] at hjk
    exact w402548 j hj.1 k hk.1 (hj.2.trans hk.2.symm) hjk.1 hjk.2
  let coeff : ZMod p × ZMod p → K := fun w => ∑ j ∈ T with (a j, b j) = w, c j
  have hcoeff : ∀ j ∈ T, coeff (a j, b j) = c j := by
    intro j hj
    have w240005 : T.filter (fun k => (a k, b k) = (a j, b j)) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hkj⟩
        exact hinj hk hj hkj
      · rintro rfl
        exact ⟨hj, rfl⟩
    simp only [coeff, w240005, Finset.sum_singleton]
  set W := T.image fun j => (a j, b j) with hW
  have w614280 : W.card ≤ R := Finset.card_image_le.trans (hcard (f i))
  have hbound : (W.card + 1) ^ 2 ^ W.card < p :=
    lt_of_le_of_lt ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) w614280))) hR
  have w706694 : ∀ t : ZMod p, ∑ w ∈ W, coeff w * ψ (w.1 * t ^ 2 + w.2 * t) = 0 := by
    intro t
    rw [hW, Finset.sum_image hinj]
    rw [Finset.sum_congr rfl fun j hj => by rw [hcoeff j hj]]
    exact (mul_eq_zero.mp (w727259 hψ S f a b c hsum (f i) t)).resolve_left
      (w065468 hψ)
  have w579418 := w994320 p K ψ W coeff hψ hbound w706694 (a i, b i) (Finset.mem_image_of_mem _ w941877)
  rwa [hcoeff i w941877] at w579418

end w439130.v262029.v131027
