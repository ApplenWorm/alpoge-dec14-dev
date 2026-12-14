import P.M10557
import P.M92845

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def w744849 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
theorem v493116 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem w017502 (i : ν) (a b : V ν) :
    sym (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = sym a b := by
  simp only [sym, v493116, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def w703122 (i : ν) : v818345 ν where
  map :=
    { toFun a := (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      invFun a := (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      left_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      right_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h] }
  w755921 := 0
  w127640 l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, w502884]⟩
  w014816 l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, w502884]⟩
  sym_map := w017502 i

omit [Fintype ν] [DecidableEq ν] in
theorem w198538 (h : w421579 W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem w842939 (h : w421579 W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using w198538 h i

theorem w728943 (i : ν) (W : Matrix ν ν ℂ) : (w744849 i W).det = 1 / W i i := by
  rw [w744849, ← cramer_apply, cramer_one]
  simp

theorem w148294 (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (w744849 i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (w744849 i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, v493116, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem w150400 (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    w452761 i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i (((W *ᵥ x) i - s) / W i i) := by
  rw [v493116 x, mulVec_add, hx, sub_zero]
  funext j
  by_cases hj : j = i
  · subst hj
    have : (w452761 j W *ᵥ x) j = (W *ᵥ x) j / W j j := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · simp [hk, hx]
      · simp [w452761, hk]; ring
    rw [Pi.add_apply, this]
    simp [w452761]; ring
  · have : (w452761 i W *ᵥ x) j = (W *ᵥ x) j - W j i * (W *ᵥ x) i / W i i := by
      simp only [mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, hx]
      · simp [w452761, hk, hj]; ring
    rw [Pi.add_apply, this]
    simp [w452761, hj]; ring

theorem w755018 (h : w421579 W) (i : ν) (a : V ν) :
    w443008 (w452761 i W) ((w703122 i).map a) = w744849 i W *ᵥ w443008 W a := by
  have hτ := w842939 h i
  have hx : Function.update (w040329 a.1) i 0 i = 0 := Function.update_self ..
  have e1 : w040329 ((w703122 i).map a).1 = Function.update (Function.update (w040329 a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, w040329, w703122]
  have e2 : w040329 ((w703122 i).map a).2 = Function.update (w040329 a.2) i (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, w040329, w703122]
  have w694113 (j : ν) : (W *ᵥ Function.update (w040329 a.1) i 0) j = (W *ᵥ w040329 a.1) j - W j i * a.1 i := by
    rw [v493116, mulVec_add]
    simp [w040329]; ring
  funext j
  rw [w148294, w443008, e1, e2, w150400 W hx]
  by_cases hj : j = i
  · subst hj
    simp only [w443008, Pi.add_apply, Function.update_self, w694113, ite_true, w040329]
    field_simp; ring
  · simp only [w443008, Pi.add_apply, Function.update_of_ne hj, w694113, hj, ite_false, w040329]
    field_simp; ring

omit [Fintype ν] in
theorem w568392 (h : W.IsSymm) (i : ν) : (w452761 i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [w452761, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem w489548 (h : w421579 W) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ w452761 i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [w150400 W hx, v493116 x, add_dotProduct, single_dotProduct, Function.update_self,
    v493116, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem w711506 (h : w421579 W) (i : ν) : w421579 (w452761 i W) := by
  have hs := w568392 h.1 i
  have hτ := w842939 h i
  have hp := w198538 h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) : star y ⬝ᵥ Ω.map im *ᵥ y = (w040329 y ⬝ᵥ Ω *ᵥ w040329 y).im := by
    rw [w581028, w892125, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : w040329 x' i = 0 := by simp [w040329, hx']
  have e1 : w040329 x = Function.update (w040329 x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, w040329, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ w040329 x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ w040329 x') i) / W i i, by field_simp; ring⟩
  have e2 : w040329 (x' + Pi.single i s.re) = w040329 x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, w040329]
  have w694113 : w040329 x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ w040329 x') i := by
    rw [w860235 h.1, single_dotProduct]
  have w033666 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (w452761 i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 * (W i i).im := by
    rw [form, form, e1, w489548 h hx, e2, mulVec_add, add_dotProduct, dotProduct_add, w694113,
      single_dotProduct, Pi.add_apply, w033666, hs',
      show ((x i : ℂ) - s * W i i - x i) ^ 2 / W i i = s * s * W i i by field_simp; ring]
    simp
    ring
  rw [key]
  by_cases hy : x' + Pi.single i s.re = 0
  · have w795422 : s.re = 0 := by simpa [hx'] using congrFun hy i
    have h0 : x' = 0 := by simpa   [w795422] using hy
    have w588651 : s.im ≠ 0 := fun w588651 => hx0 <| funext fun j => by
      have hs0 : s = 0 := Complex.ext w795422 w588651
      by_cases hj : j = i
      · have : w040329 (0 : ν → ℝ) = 0 := by funext k; simp [w040329]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem w579122 {i : ν} (hτ : W i i ≠ 0) : w452761 i (w452761 i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [w452761, hj, hk] <;> field_simp
  ring

theorem w684166 (h : w421579 W) (i : ν) : ∃ Z, w421579 Z ∧ w452761 i Z = W := by
  have h2 := w711506 (w711506 h i) i
  refine ⟨_, w711506 h2 i, ?_⟩
  rw [w579122 (w842939 h2 i), w579122 (w842939 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end w595962
