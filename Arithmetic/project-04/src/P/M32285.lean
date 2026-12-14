module
public import P.M31420

@[expose] public section

noncomputable section

namespace w387988

open Matrix
open scoped MatrixGroups

namespace w884543

variable {p : ℕ} [Fact p.Prime]

def w072895 (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹

theorem w366755 (t : ZMod p) : w072895 p t = w341795 t := by
  simp [w072895, w341795, AddChar.mulShift_apply]

theorem w020658 (u v : ZMod p) : w341795 (u + v) = w341795 u * w341795 v := by
  simp only [← w366755, AddChar.map_add_eq_mul]

theorem w994862 (hp : 5 ≤ p) : (48 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 48 := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
  have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
  have hpr := (Fact.out : p.Prime)
  interval_cases p <;> simp_all (config := {decide := true})

theorem w614748 (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  apply w994862 hp
  have : (48 : ZMod p) = 2 * 24 := by norm_num
  rw [this, h, zero_mul]

theorem w498040 (hp : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem w132317 (hp : 5 ≤ p) : (w072895 p).IsPrimitive := by
  intro a ha
  rw [w072895, AddChar.mulShift_mulShift]
  exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (inv_ne_zero (w994862 hp)) ha)

def w204834 (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem w668194 (a : ZMod p) : w204834 p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [w204834, MulChar.ringHomComp_apply]

theorem w116171 : (w204834 p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem w201539 (hp : 5 ≤ p) : w204834 p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (w498040 hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h
  simp [w668194, ha, MulChar.one_apply a.isUnit] at this
  norm_num at this

theorem w244707 {a : ZMod p} (ha : a ≠ 0) : w204834 p a * w204834 p a = 1 := by
  rw [w668194, ← Int.cast_mul, ← sq, quadraticChar_sq_one ha, Int.cast_one]

theorem w629925 {a : ZMod p} (ha : a ≠ 0) : w204834 p a⁻¹ = w204834 p a := by
  have h1 : w204834 p a * w204834 p a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc w204834 p a⁻¹ = w204834 p a * w204834 p a * w204834 p a⁻¹ := by
        rw [w244707 ha, one_mul]
    _ = w204834 p a := by rw [mul_assoc, h1, mul_one]

def w290733 (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (w204834 p) (w072895 p)

theorem w960250 (hp : 5 ≤ p) : w290733 p ^ 2 = w204834 p (-1) * p := by
  have h := gaussSum_sq (w201539 hp) w116171 (w132317 hp)
  rw [ZMod.card] at h
  exact h

theorem w413800 (hp : 5 ≤ p) : w290733 p ≠ 0 := by
  intro h
  have h2 := w960250 hp
  rw [h, zero_pow two_ne_zero] at h2
  have hm1 : w204834 p (-1) ≠ 0 := by
    intro h0
    have := w244707 (p := p) (neg_ne_zero.mpr one_ne_zero)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hm1 hp0 h2.symm

theorem w541270 (hp : 5 ≤ p) (β : ZMod p) :
    ∑ z : ZMod p, w341795 (z * β) = if β = 0 then (p : ℂ) else 0 := by
  simp_rw [← w366755]
  rw [AddChar.sum_mulShift β (w132317 hp), ZMod.card]
  split_ifs <;> simp

theorem w261107 (hp : 5 ≤ p) (f : ZMod p → ℂ) :
    ∑ z : ZMod p, f (z ^ 2) = ∑ t : ZMod p, (w204834 p t + 1) * f t := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : ZMod p => z ^ 2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := quadraticChar_card_sqrts (w498040 hp) t
  rw [Finset.sum_congr rfl (g := fun _ => f t) (fun z hz => by rw [(Finset.mem_filter.1 hz).2]),
    Finset.sum_const, nsmul_eq_mul, w668194]
  congr 1
  have : ((Finset.univ.filter fun z : ZMod p => z ^ 2 = t).card : ℤ) = quadraticChar (ZMod p) t + 1 := by
    rw [← hc, Set.toFinset_ofPred]
  exact_mod_cast this

theorem w267101 (hp : 5 ≤ p) {α : ZMod p} (hα : α ≠ 0) :
    ∑ z : ZMod p, w341795 (α * z ^ 2) = w204834 p α * w290733 p := by
  rw [w261107 hp (fun t => w341795 (α * t))]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ t : ZMod p, w341795 (α * t) = 0 := by
    simp_rw [mul_comm α]
    rw [w541270 hp, ite_eq_right_iff.2 fun h => absurd h hα]
  have h1 : ∑ t : ZMod p, w204834 p t * w341795 (α * t) =
      gaussSum (w204834 p) ((w072895 p).mulShift (Units.mk0 α hα)) := by
    simp [gaussSum, AddChar.mulShift_apply, w366755]
  rw [h0, add_zero, h1, gaussSum_mulShift_eq, w116171.inv, w290733]
  rfl

theorem w529194 (hp : 5 ≤ p) : ∑ z : ZMod p, w341795 (z ^ 2) = w290733 p := by
  simpa using w267101 hp (α := 1) one_ne_zero

theorem w065269 (hp : 5 ≤ p) : star (w290733 p) = w204834 p (-1) * w290733 p := by
  rw [← w267101 hp (neg_ne_zero.mpr one_ne_zero), ← w529194 hp, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← w366755, ← w366755, neg_one_mul, AddChar.map_neg_eq_conj]
  rfl


theorem mul_apply' (s g : SL(2, ZMod p)) (i j : Fin 2) : (s * g) i j = s i 0 * g 0 j + s i 1 * g 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem v232785 (g : SL(2, ZMod p)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem w269438 (hp : 5 ≤ p) : (w290733 p)⁻¹ ^ 2 * p = w204834 p (-1) := by
  have hm := w244707 (p := p) (neg_ne_zero.mpr one_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [inv_pow, w960250 hp, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  calc (w204834 p (-1))⁻¹ = (w204834 p (-1))⁻¹ * (w204834 p (-1) * w204834 p (-1)) := by
        rw [hm, mul_one]
    _ = w204834 p (-1) := by
        rw [← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hm), one_mul]

def w603725 (g : SL(2, ZMod p)) : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun x y =>
  if g 1 0 = 0 then
    (if y = g 0 0 * x then w204834 p (g 0 0) * w341795 (g 0 0 * g 0 1 * x ^ 2) else 0)
  else (w290733 p)⁻¹ * w204834 p (g 1 0) * w341795 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)

theorem w926874 {g : SL(2, ZMod p)} (hg : g 1 0 = 0) (x y : ZMod p) :
    w603725 g x y =
      if y = g 0 0 * x then w204834 p (g 0 0) * w341795 (g 0 0 * g 0 1 * x ^ 2) else 0 := by
  simp [w603725, hg]

theorem w269809 {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) (x y : ZMod p) :
    w603725 g x y = (w290733 p)⁻¹ * w204834 p (g 1 0) *
      w341795 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0) := by
  simp [w603725, hg]

theorem w758652 {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : ZMod p) : (w603725 s * K) x y =
      w204834 p (s 0 0) * w341795 (s 0 0 * s 0 1 * x ^ 2) * K (s 0 0 * x) y := by
  simp [Matrix.mul_apply, w926874 hs, ite_mul, zero_mul, Finset.sum_ite_eq']

theorem w745970 {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (g : SL(2, ZMod p)) :
    w603725 (s * g) = w603725 s * w603725 g := by
  have hds := v232785 s
  rw [hs, mul_zero, sub_zero] at hds
  have ha : s 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hds
  have hd : s 1 1 = (s 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hds
  have w614099 : (s * g) 0 0 = s 0 0 * g 0 0 + s 0 1 * g 1 0 := mul_apply' s g 0 0
  have w704676 : (s * g) 0 1 = s 0 0 * g 0 1 + s 0 1 * g 1 1 := mul_apply' s g 0 1
  have w931234 : (s * g) 1 0 = (s 0 0)⁻¹ * g 1 0 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  have w341140 : (s * g) 1 1 = (s 0 0)⁻¹ * g 1 1 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  ext x y
  rw [w758652 hs]
  by_cases hg : g 1 0 = 0
  · have w375690 := v232785 g
    rw [hg, mul_zero, sub_zero] at w375690
    have hsg : (s * g) 1 0 = 0 := by rw [w931234, hg, mul_zero]
    rw [w926874 hsg, w926874 hg, w614099, w704676, hg, mul_zero, add_zero]
    by_cases hy : y = s 0 0 * g 0 0 * x
    · have hy' : y = g 0 0 * (s 0 0 * x) := by rw [hy]; ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hy'), map_mul]
      have : w341795 (s 0 0 * g 0 0 * (s 0 0 *  g 0 1 + s 0 1 * g 1 1) * x ^ 2) =
          w341795 (s 0 0 * s 0 1 * x ^ 2) * w341795 (g 0 0 * g 0 1 * (s 0 0 * x) ^ 2) := by
        rw [← w020658]
        congr 1
        linear_combination s 0 0 * s 0 1 * x ^ 2 * w375690
      rw [this]
      ring
    · have hy' : ¬ y = g 0 0 * (s 0 0 * x) := fun h => hy (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy'), mul_zero]
  · have w713276 : (s * g) 1 0 ≠ 0 := by rw [w931234]; exact mul_ne_zero (inv_ne_zero ha) hg
    rw [w269809 w713276, w269809          hg, w614099, w931234, w341140, map_mul, w629925 ha]
    have : w341795 (((s 0 0 * g 0 0 +     s 0 1 * g 1 0) * x ^ 2 - 2 * x * y + (s 0 0)⁻¹ * g 1 1 * y ^ 2) /
        ((s 0 0)⁻¹ * g 1 0)) = w341795    (s 0 0 * s 0 1 * x ^ 2) *
          w341795 ((g 0 0 * (s 0 0 *      x) ^ 2 - 2 * (s 0 0 * x) * y + g 1 1 * y ^ 2) / g 1 0) := by
      rw [← w020658]
      congr 1
      field_simp
      ring
    rw [this]
    ring

def w630089 (p : ℕ) [Fact p.Prime] : SL(2, ZMod p) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem w802347 : (w630089 p) 0 0 = 0 ∧ (w630089 p) 0 1 = -1 ∧ (w630089 p) 1 0 = 1 ∧
    (w630089 p) 1 1 = 0 := by
  simp [w630089]

theorem w276973 (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    w603725 (w630089 p * g) = w603725 (w630089 p) * w603725 g := by
  obtain ⟨w659096, w111874, w903798, w577983⟩ := w802347 (p := p)
  have hw : ∀ x z : ZMod p, w603725 (w630089 p) x z = (w290733 p)⁻¹ * w341795 (-2 * x * z) := by
    intro x z
    rw [w269809 (by rw [w903798]; exact one_ne_zero), w659096, w903798, w577983, map_one, mul_one]
    congr 2
    ring
  have w614099 : (w630089 p * g) 0 0 = - g 1 0 := by rw [mul_apply', w659096, w111874]; ring
  have w704676 : (w630089 p * g) 0 1 = - g 1 1 := by rw [mul_apply', w659096, w111874]; ring
  have w931234 : (w630089 p * g) 1 0 = g 0 0 := by rw [mul_apply', w903798, w577983]; ring
  have w341140 : (w630089 p * g) 1 1 = g 0 1 := by rw [mul_apply', w903798, w577983]; ring
  have hG := w413800 hp
  have w375690 := v232785 g
  ext x y
  simp only [Matrix.mul_apply, hw]
  by_cases hc : g 1 0 = 0
  ·
    rw [hc, mul_zero, sub_zero] at w375690
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one w375690
    rw [w269809 (by rw [w931234]; exact ha), w614099, w931234, w341140]
    simp only [w926874 hc, mul_ite, mul_zero]
    have hz : ∀ z : ZMod p, (y = g 0 0 * z) ↔ (z = (g 0 0)⁻¹ * y) := by
      intro z
      constructor
      · intro h; rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hc, neg_zero, zero_mul, zero_sub]
    have : w341795 ((-(2 * x * y) + g 0 1 * y ^ 2) / g 0 0) =
        w341795 (-2 * x * ((g 0 0)⁻¹ * y)) * w341795 (g 0 0 * g 0 1 * ((g 0 0)⁻¹ * y) ^ 2) := by
      rw [← w020658]
      congr 1
      field_simp
    rw [this]
    ring
  · by_cases ha : g 0 0 = 0
    ·
      rw [w926874 (by rw [w931234]; exact ha), w614099, w704676]
      simp only [w269809 hc]
      have key : ∀ z : ZMod p, (w290733 p)⁻¹ * w341795 (-2 * x * z) * ((w290733 p)⁻¹ * w204834 p (g 1 0) *
          w341795 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (w290733 p)⁻¹ ^ 2 * w204834 p (g 1 0) * w341795 (g 1 1 * y ^ 2 / g 1 0) *
            w341795 (z * (-2 * x - 2 * y / g 1 0)) := by
        intro z
        have : w341795 (-2 * x * z) * w341795 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            w341795 (g 1 1 * y ^ 2 / g 1 0) * w341795 (z * (-2 * x - 2 * y / g 1 0)) := by
          rw [← w020658, ← w020658]
          congr 1
          rw [ha]
          field_simp
          ring
        linear_combination (w290733 p)⁻¹ ^ 2 * w204834 p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum, w541270 hp]
      have h2 := w614748 hp
      have w500537 : (-2 * x - 2 * y / g 1 0 = 0) ↔ (y = -g 1 0 * x) := by
        have hr : -2 * x - 2 * y / g 1 0 = -(2 * (g 1 0 * x + y)) / g 1 0 := by
          field_simp
          ring
        rw [hr, neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hc, mul_eq_zero, or_iff_right h2]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      by_cases hy : y = -g 1 0 * x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true (w500537.2 hy)), hy]
        have hχ : w204834 p (-g 1 0) = w204834 p (-1) * w204834 p (g 1 0) := by
          rw [← map_mul, neg_one_mul]
        have hψ : g 1 1 * (-g 1 0 * x) ^ 2 / g 1 0 = -g 1 0 * -g 1 1 * x ^ 2 := by
          field_simp
        rw [hχ, hψ, ← w269438 hp]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy (w500537.1 h))),
          mul_zero]
    ·
      rw [w269809 (by rw [w931234]; exact ha), w614099, w931234, w341140]
      simp only [w269809 hc]
      have hb : g 0 1 = (g 0 0 * g 1 1 - 1) / g 1 0 := by
        rw [eq_div_iff hc]
        linear_combination -w375690
      have key : ∀ z : ZMod p, (w290733 p)⁻¹ * w341795 (-2 * x * z) * ((w290733 p)⁻¹ * w204834 p (g 1 0) *
          w341795 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (w290733 p)⁻¹ ^ 2 * w204834 p (g 1 0) *
            w341795 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
            w341795 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
        intro z
        have : w341795 (-2 * x * z) * w341795 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            w341795 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              w341795 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
          rw [← w020658, ← w020658]
          congr 1
          rw [hb]
          field_simp
          ring
        linear_combination (w290733 p)⁻¹ ^ 2 * w204834 p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod p, w341795 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) =
          ∑ z : ZMod p, w341795 (g 0 0 / g 1 0 * z ^ 2) :=
        Fintype.sum_equiv (Equiv.subRight ((g 1 0 * x + y) / g 0 0)) _ _ (fun z => rfl)
      have hχ : w204834 p (g 0 0 / g 1 0) = w204834 p (g 0 0) * w204834 p (g 1 0) := by
        rw [div_eq_mul_inv, map_mul, w629925 hc]
      rw [hshift, w267101 hp (div_ne_zero ha hc), hχ]
      have hcc := w244707 hc
      calc (w290733 p)⁻¹ * w204834 p (g 0 0) *
            w341795 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0)
          = (w290733 p)⁻¹ * w204834 p (g 0 0) *
            w341795 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              ((w204834 p (g 1 0) * w204834 p (g 1 0)) * ((w290733 p)⁻¹ * w290733 p)) := by
            rw [hcc, inv_mul_cancel₀ hG, mul_one, mul_one]
        _ = _ := by ring

def w983274 (t b : ZMod p) (ht : t ≠ 0) : SL(2, ZMod p) :=
  ⟨!![t, b; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

theorem w188078 {g : SL(2, ZMod p)} (hc : g 1 0 ≠ 0) :
    ∃ u v : SL(2, ZMod p), u 1 0 = 0 ∧ v 1 0 = 0 ∧ g = u * (w630089 p * v) := by
  refine ⟨w983274 1 (g 0 0 / g 1 0) one_ne_zero, w983274 (g 1 0) (g 1 1) hc, by simp [w983274],
    by simp [w983274], ?_⟩
  have w375690 := v232785 g
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply'] <;> simp [w983274, w630089]
  · field_simp
  · field_simp
    linear_combination -w375690

theorem w058791 (hp : 5 ≤ p) (g h : SL(2, ZMod p)) :
    w603725 (g * h) = w603725 g * w603725 h := by
  by_cases hc : g 1 0 = 0
  · exact w745970 hc h
  · obtain ⟨u, v, hu, w573381, rfl⟩ := w188078 hc
    simp only [mul_assoc, w745970 hu, w745970 w573381, w276973 hp]

theorem w494699 : w341795 (0 : ZMod p) = 1 := by
  rw [← w366755, AddChar.map_zero_eq_one]

theorem w348366 : w603725 (1 : SL(2, ZMod p)) = 1 := by
  have h : (1 : SL(2, ZMod p)) 1 0 = 0 := by simp
  ext x y
  rw [w926874 h]
  simp [Matrix.one_apply, eq_comm, w494699]

theorem w111538 (g : SL(2, ZMod p)) : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧
    g⁻¹ 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem w691162 (a : ZMod p) : star (w204834 p a) = w204834 p a := by
  rw [w668194]
  simp

theorem w653340 (t : ZMod p) : star (w341795 t) = w341795 (-t) := by
  rw [← w366755, ← w366755, AddChar.map_neg_eq_conj]
  rfl

theorem w436397 (hp : 5 ≤ p) : star (w290733 p)⁻¹ = w204834 p (-1) * (w290733 p)⁻¹ := by
  have hm := w244707 (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [star_inv₀, w065269 hp, mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right hm

theorem w184206 (hp : 5 ≤ p) (g : SL(2, ZMod p)) : (w603725 g)ᴴ = w603725 g⁻¹ := by
  obtain ⟨w503106, w728289, w891766, w189132⟩ := w111538 g
  have w375690 := v232785 g
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hc : g 1 0 = 0
  · have hci : g⁻¹ 1 0 = 0 := by rw [w891766, hc, neg_zero]
    rw [hc, mul_zero, sub_zero] at w375690
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one w375690
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right w375690
    rw [w926874 hc, w926874       hci, w503106, w728289, hd, w629925 ha]
    by_cases hx : x = g 0 0 * y
    · have hy : y = (g 0 0)⁻¹ * x := by rw [hx, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hy), star_mul',
        w691162, w653340,                hx]
      congr 2
      field_simp
    · have hy : ¬ y = (g 0 0)⁻¹ * x := fun h => hx (by rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), star_zero]
  · have hci : g⁻¹ 1 0 ≠ 0 := by rw [w891766]; exact neg_ne_zero.mpr hc
    rw [w269809 hc, w269809       hci, w503106, w891766, w189132, star_mul', star_mul', w436397 hp,
      w691162, w653340]
    have hχ : w204834 p (-g 1     0) = w204834 p (-1) * w204834 p (g 1 0) := by
      rw [← map_mul, neg_one_mul]
    rw [hχ]
    have : -((g 0 0 * y ^ 2 - 2 * y * x + g 1 1 * x ^ 2) / g 1 0) =
        (g 1 1 * x ^ 2 - 2 * x * y + g 0 0 * y ^ 2) / -g 1 0 := by
      rw [div_neg, neg_inj]
      ring
    rw [this]
    ring

theorem w330175 (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    w603725 g * (w603725 g)ᴴ = 1 := by
  rw [w184206 hp, ← w058791 hp, mul_inv_cancel, w348366]

theorem w980348 (t : ZMod p) : w341795 t ∈ w012249 p := by
  have h : ∀ u : ZMod p, (ZMod.stdAddChar u : ℂ) = ZMod.stdAddChar (1 : ZMod p) ^ u.val := by
    intro u
    have e : ((u.val : ℕ) : ZMod p) = u.val • (1 : ZMod p) := (nsmul_one _).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val u, e]
    exact AddChar.map_nsmul_eq_pow _ _ _
  unfold w341795 w012249
  rw [h ((48 : ZMod p)⁻¹ * t)]
  exact pow_mem (Subring.subset_closure (Set.mem_singleton (ZMod.stdAddChar (1 : ZMod p) : ℂ))) _

theorem w695367 (a : ZMod p) : w204834 p a ∈ w012249 p := by
  rw [w668194]
  exact intCast_mem _ _

theorem w105786 : w290733 p ∈ w012249 p := by
  refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ (w695367 a) ?_
  rw [w366755]
  exact w980348 a

theorem w512070 (hp : 5 ≤ p) : (p : ℂ) ^ 2 * (w290733 p)⁻¹ = p * w204834 p (-1) * w290733 p := by
  have w688451 := w960250 hp
  have hm := w244707 (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [mul_comm, inv_mul_eq_iff_eq_mul₀ (w413800 hp)]
  linear_combination (-(p : ℂ) * w204834 p (-1)) * w688451 - (p : ℂ) ^ 2 * hm

theorem w115799 (hp : 5 ≤ p) (g : SL(2, ZMod p)) (x y : ZMod p) :
    (p : ℂ) ^ 2 * w603725 g x y ∈ w012249 p := by
  have w527694 : ((p : ℂ) ^ 2) ∈ w012249 p := Subring.pow_mem _ (natCast_mem _ p) _
  by_cases hc : g 1 0 = 0
  · rw [w926874 hc]
    split_ifs
    · exact Subring.mul_mem _ w527694 (Subring.mul_mem _ (w695367 _) (w980348 _))
    · rw [mul_zero]
      exact Subring.zero_mem _
  · rw [w269809 hc, ← mul_assoc, ← mul_assoc, w512070 hp]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _
      (natCast_mem _ p) (w695367 _)) w105786) (w695367 _)) (w980348 _)

def w767308 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ where
  toFun := w603725
  map_one' := w348366
  map_mul' := w058791 hp

theorem w015378 (hp : 5 ≤ p) : w106290 (w767308 p hp) :=
  ⟨fun g => w330175 hp g, fun g x y => w115799 hp g x y,
    fun g hg => ⟨(w290733 p)⁻¹ * w204834 p (g 1 0), fun x y => w269809 hg x y⟩,
    fun g hg => ⟨w204834 p (g 0 0), fun h => by rw [h, map_one], fun x y => w926874 hg x y⟩⟩

end w884543

theorem w937973 : w884543 := fun p _ hp => ⟨w884543.w767308 p hp, w884543.w015378 hp⟩


end w387988
