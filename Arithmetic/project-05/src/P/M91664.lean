import P.M65588
import P.M38883
import P.M87789

section

open w403962.w732699
namespace w595962

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def w744849 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
private theorem v493116 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem w771700 (i : ν) (a b : w340506 ν) :
    w040172 (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = w040172 a b := by
  simp only [w040172, v493116, add_dotProduct, dotProduct_add,
    single_dotProduct, dotProduct_single,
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
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, w099752]⟩
  w014816 l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, w099752]⟩
  sym_map := w771700 i

omit [Fintype ν] [DecidableEq ν] in
theorem w198538 (h : w021954 W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem w842939 (h : w021954 W) (i : ν) : W i i ≠ 0 := fun h0 => by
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
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i
        (((W *ᵥ x) i - s) / W i i) := by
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

theorem w616801 (h : w021954 W) (i : ν) (a : w340506 ν) :
    w635763 (w452761 i W) ((w703122 i).map a) = w744849 i W *ᵥ w635763 W
      a := by
  have hτ := w842939 h i
  have hx : Function.update (w903786 a.1) i 0 i = 0 := Function.update_self ..
  have e1 : w903786 ((w703122 i).map a).1 = Function.update
    (Function.update (w903786 a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, w903786, w703122]
  have e2 : w903786 ((w703122 i).map a).2 = Function.update (w903786 a.2) i
    (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, w903786, w703122]
  have w694113 (j : ν) :
    (W *ᵥ Function.update (w903786 a.1) i 0) j = (W *ᵥ w903786 a.1) j - W j i * a.1
    i := by
    rw [v493116, mulVec_add]
    simp [w903786]; ring
  funext j
  rw [w148294, w635763, e1, e2, w150400 W hx]
  by_cases hj : j = i
  · subst hj
    simp only [w635763, Pi.add_apply, Function.update_self, w694113, ite_true, w903786]
    field_simp; ring
  · simp only [w635763, Pi.add_apply, Function.update_of_ne hj, w694113, hj, ite_false,
      w903786]
    field_simp; ring

omit [Fintype ν] in
private theorem w568392 (h : W.IsSymm) (i : ν) : (w452761 i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk :
    k = i <;> simp [w452761, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem w489548 (h : w021954 W) {i : ν} {x : ν →
    ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ w452761 i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [w150400 W hx, v493116 x, add_dotProduct, single_dotProduct,
    Function.update_self,
    v493116, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem w711506 (h : w021954 W) (i : ν) :
    w021954 (w452761 i W) := by
  have hs := w568392 h.1 i
  have hτ := w842939 h i
  have hp := w198538 h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) :
    star y ⬝ᵥ Ω.map im *ᵥ y = (w903786 y ⬝ᵥ Ω *ᵥ w903786 y).im := by
    rw [w436402, w436713, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : w903786 x' i = 0 := by simp [w903786, hx']
  have e1 : w903786 x = Function.update (w903786 x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, w903786, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ w903786 x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ w903786 x') i) / W i i, by field_simp; ring⟩
  have e2 : w903786 (x' + Pi.single i s.re) = w903786 x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, w903786]
  have w694113 : w903786 x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ w903786 x') i := by
    rw [w121944 h.1, single_dotProduct]
  have w033666 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (w452761 i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 *
        (W i i).im := by
    rw [form, form, e1, w489548 h hx, e2, mulVec_add, add_dotProduct,
      dotProduct_add, w694113,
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
      · have : w903786 (0          : ν → ℝ) = 0 := by funext k; simp [w903786]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem w579122 {i : ν} (hτ : W i i ≠ 0) :
    w452761 i (w452761 i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [w452761, hj, hk] <;> field_simp
  ring

theorem w684166 (h : w021954 W) (i : ν) :
    ∃ Z, w021954 Z ∧ w452761 i Z = W := by
  have h2 := w711506 (w711506 h i) i
  refine ⟨_, w711506 h2 i, ?_⟩
  rw [w579122 (w842939 h2 i), w579122 (w842939 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def w557835 (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem w895462 (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add,
    w121944 h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem w977717 (h : w021954 W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ w744849 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := w842939 h i
  have e : w744849 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [w148294]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, w121944 h.1,
    single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem w648137 (h : w021954 W) (i : ν) (z : ν → ℂ) : w798998 W z = ∑' m :
    {m : ν → ℤ // m i = 0},
    w244397 ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := w141359 h.2
  have hs : Summable fun l : ν → ℤ =>
    w244397 ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (w685938.mul_left _) fun l =>
      w658486 (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by
        simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [w798998, ← (w557835 i).tsum_eq]
  refine ((w557835 i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((w557835 i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i
    (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [w557835, m.2]
    · simp [w557835, hj]
  simp only [Function.comp_apply, e]
  rw [w895462 h.1, w928827, jacobiTheta₂_term]
  simp only [w244397]
  congr 2
  ring

private theorem w986416 (h : w021954 W) (i : ν) (z : ν → ℂ) :
    w798998 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * w244397 (-(z i ^ 2 / W i i)) * w798998
      (w452761 i W) (w744849 i W *ᵥ z) := by
  have h0 := w842939 h i
  rw [w648137 h i, w648137 (w711506 h i) i,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : w452761 i W *ᵥ x = w744849 i W *ᵥ W *ᵥ x := by
    have e := w150400 W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, w148294]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : w452761 i W i i = -1 / W i i := by simp [w452761]
  have w694113 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = w244397
    (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [w244397]
    congr 1
    ring
  have w033666 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ w744849 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [w977717 h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, w694113, ← mulVec_smul, ← mulVec_add, w148294,
    w148294,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have w574061 := congrArg w244397 w033666
  rw [w928827, w928827] at w574061
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i)
    (-1 / W i i)) * w574061

theorem w432085 (h : w021954 W) (i : ν) :
    (w703122 i).w643928 W (w452761 i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := w842939 h i
  refine ⟨one_div_ne_zero ?_, ⟨w744849 i W, ?_, w616801 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [w728943, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ),
      cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : v422919 2 (w703122 i).w755921 = 0 := by
      rw [show (w703122 i).w755921 = 0 from rfl]
      ext j <;> simp [v422919, w099752]
    have e1 : w903786 ((w703122 i).map a).1 = w903786 a.1 + Pi.single i
      (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((w703122 i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [w903786]
      · simp [w903786, hj]
    have e2 : w903786 a.1 ⬝ᵥ w635763 W a + -(w635763 W a i ^ 2 / W i i) =
        w903786 ((w703122 i).map a).1 ⬝ᵥ w744849 i W *ᵥ w635763 W a := by
      have w694113 : w635763 W a i = (W *ᵥ w903786 a.1) i + a.2 i := rfl
      rw [w977717 h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, w694113, w903786,
        MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, w360844, add_zero, w498431, w498431, w616801 h,
      w986416 h i, ← e2, w928827]
    simp only [w040172, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero,
      mul_zero, w922061]
    ring

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem v154270.v419109 (n : ℕ) (a : w340506 ν) : v154270 n a a :=
  ⟨0, by rw [v422919, w677266, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem v154270.trans {n : ℕ} {a b c : w340506 ν} (h : v154270 n a b)
    (h' : v154270 n b c) :
    v154270 n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by
    rw [← sub_add_sub_cancel a b c, hl, hl', v422919, v422919, v422919, w340534,
      smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem v154270.w955924 {n : ℕ} {a b : w340506 ν} (hn : Even n) (h0 : n ≠ 0)
    (h : v154270 2 a b) :
    v154270 n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have w450000 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, v422919, v422919, w896139, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem w618230.w914778 (γ : w618230 ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (v422919 M l) = v422919 M l' := by
  obtain ⟨l', hl⟩ :=
    ((γ.w819990 M (v422919 M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.w955924 hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem w618230.w280352 : ∃ γ : w618230 ν, ∀ Ω, γ.w891620 Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, v154270.v419109 _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem w618230.w904714 (γ δ : w618230 ν) :
    ∃ ε : w618230 ν, ∀ Ω W Z, γ.w891620 Ω W → δ.w891620 W Z → ε.w891620 Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.w819990 n _ _).trans (γ.w819990 n a a'),
    ((δ.w819990 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.w814037, δ.w814037, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.w914778 hM h0 l
      rw [mul_pow, hl, γ.w033751 M l hM, δ.w033751 M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end w595962

end
