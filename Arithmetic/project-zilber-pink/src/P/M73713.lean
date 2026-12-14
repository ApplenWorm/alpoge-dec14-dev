import P.M52385
import P.M24072
set_option autoImplicit false

noncomputable section
namespace w228282.w080348
open Matrix Complex w810138
open scoped Kronecker ComplexOrder
variable {g G : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {x : V}
theorem w755921 (h : x + x ∈ U) : x ∈ U := (U.smul_mem_iff two_ne_zero).1 ((two_smul ℂ x).symm ▸ h)
theorem w457090 (h : x + x = 0) : x = 0 := w755921 (U := ⊥) h
theorem w005058 [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (hf : ∀ y, f y = 0 → y = 0) (hU : ∀ y ∈ U, f y ∈ U) (h : f x ∈ U) :
    x ∈ U := by
  have i := (injective_iff_map_eq_zero f).2 hf
  obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := f.restrict hU) (fun a b e => Subtype.ext (i (congrArg Subtype.val e))) ⟨_, h⟩
  exact i (congrArg Subtype.val e) ▸ y.2
end
section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem w478200 {u v : Matrix n n ℂ} (h : u * v = 1 + 1) : v * u = 1 + 1 := by
  have := mul_eq_one_comm.1 (show ((2 : ℂ)⁻¹ • u) * v = 1 by rw [smul_mul_assoc, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero])
  rwa [mul_smul_comm, inv_smul_eq_iff₀ two_ne_zero, two_smul] at this
theorem w081900 {a h : Matrix n n ℂ} {b k : Matrix m m ℂ} {ζ : Matrix m n ℂ} (h1 : h.PosDef) (h2 : (a * h).PosDef) (w456038 : k.PosDef)
    (w475049 : (b * k).PosDef) (e : ζ * a + b * ζ = 0) : ζ = 0 := by
  obtain ⟨ζ, rfl⟩ : ∃ y, ζ = k * y := ⟨_, (mul_nonsing_inv_cancel_left _ _ w456038.det_pos.ne'.isUnit).symm⟩
  have := mulVec_injective_iff_isUnit.2 ((h2.transpose.kronecker w456038).add (h1.transpose.kronecker w475049)).isUnit
    (a₁ := ζ.vec) (a₂ := 0) (by
      rw [add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose, transpose_transpose, ← vec_add,
        ← Matrix.mul_assoc, Matrix.mul_assoc b, ← Matrix.add_mul, e, Matrix.zero_mul, mulVec_zero, vec_zero])
  rw [vec_eq_zero_iff.1 this, Matrix.mul_zero]
theorem w709195 {E : Matrix m n ℂ} {X ζ : Matrix m m ℂ} {c h : Matrix n n ℂ} (h1 : h.PosDef)
    (h2 : ((1 - c * (Eᵀ * X * E)) * h).PosDef) (h3 : ((1 - Eᵀ * X * E * c) * h).PosDef)
    (e : ζ * (1 - E * c * Eᵀ * X) + (1 - X * (E * c * Eᵀ)) * ζ = 0) : ζ = 0 := by
  have o : ((1 : Matrix m m ℂ) * 1).PosDef := (mul_one (1 : Matrix m m ℂ)).symm ▸ PosDef.one
  have a : Eᵀ * (ζ * E) = 0 := w081900 h1 h2 h1 h3 (by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * · * E) e)
  have b : ζ * E = 0 := w081900 h1 h2 .one o (by
    simpa [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a] using congrArg (· * E) e)
  rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b] at e
  have d : Eᵀ * ζ = 0 := w081900 .one o h1 h3 (by
    simpa [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * ·) e)
  exact w457090 (by simpa [sub_mul, Matrix.mul_assoc, d] using e)
end

abbrev v019152 : v460876 G ℂ := fromBlocks 1 0 0 (-1)
def lo (G : ℕ) : w300491 G →ₗ[ℂ] v460876 G ℂ := ⟨⟨fun X => fromBlocks 0 0 X 0, by simp [fromBlocks_add]⟩, by simp [fromBlocks_smul]⟩
section
variable {W : Submodule ℂ (v460876 G ℂ)} (w059037 : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) (w962180 : ∀ A ∈ W, v019152 * A - A * v019152 ∈ W)
  {a b c d X C : w300491 G}
include w962180
theorem v975481 (h : fromBlocks a b c d ∈ W) : lo G c ∈ W ∧ fromBlocks 0 b 0 0 ∈ W := by
  have s : ∀ {a b c d : w300491 G}, fromBlocks a b c d ∈ W → fromBlocks 0 b (-c) 0 ∈ W := fun h => w755921 (by
    simpa [fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using w962180 _ h)
  exact ⟨w755921 (by simpa [lo, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using sub_mem (s (s h)) (s h)),
    w755921 (by simpa [fromBlocks_add] using add_mem (s (s h)) (s h))⟩
include w059037
theorem w049163 (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : fromBlocks (b * X) 0 (d * X - X * a) (-(X * b)) ∈ W := by
  simpa [lo, fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using w059037 _ h _ hX
theorem move (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : lo G (c + d * X - X * (a + b * X)) ∈ W := by
  have u := w049163 w059037 w962180 h hX
  have v := add_mem (v975481 w962180 h).1 (v975481 w962180 u).1
  refine w755921 (Eq.subst (motive := (· ∈ W)) ?_ (add_mem (add_mem v v) (v975481 w962180 (w049163 w059037 w962180 u hX)).1))
  simp only [← map_add]
  congr 1; noncomm_ring
theorem w335778 {H : v460876 G ℂ} (e : H * fromBlocks 1 C X 1 = fromBlocks 1 C X 1 * v019152)
    (w419095 : ∀ ζ, ζ * (1 - C * X) + (1 - X * C) * ζ = 0 → ζ = 0) (up : lo G X ∈ W → fromBlocks 0 C 0 0 ∈ W) :
    H - v019152 ∈ W ↔ lo G X ∈ W := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, H = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  have e' := e
  simp only [fromBlocks_multiply, fromBlocks_inj, mul_one, mul_zero, add_zero, zero_add, mul_neg] at e'
  obtain ⟨e1, e2, w694113, w033666⟩ := e'
  have u : (a + 1) * (1 - C * X) = 1 + 1 := by linear_combination (norm := noncomm_ring) e1 - e2 * X
  have v : (1 - d) * (1 - X * C) = 1 + 1 := by linear_combination (norm := noncomm_ring) w694113 * C - w033666
  have u' := w478200 u
  have v' := w478200 v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h : fromBlocks (a - 1) b c (d + 1) ∈ W := by simpa [fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using h
    refine w005058 (U := W.comap (lo G)) (LinearMap.mulLeft ℂ (1 - d) + LinearMap.mulRight ℂ (a + 1)) (fun y z => w419095 y (w457090 ?_))
      (fun y z => ?_) ?_
    · replace z : (1 - d) * y + y * (a + 1) = 0 := z
      linear_combination (norm := noncomm_ring) (1 - X * C) * z * (1 - C * X) - v' * y * (1 - C * X) - (1 - X * C) * y * u
    · have := sub_mem (add_mem (add_mem z z) (add_mem z z)) (show _ ∈ W.comap (lo G) from (v975481 w962180 (w049163 w059037 w962180 h z)).1)
      exact Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * y + y * (a + 1) = _ by noncomm_ring) this
    · have : c ∈ W.comap (lo G) := (v975481 w962180 h).1
      refine Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * X + X * (a + 1) = _ from sub_eq_zero.1 (w457090 ?_))
        (add_mem this this)
      linear_combination (norm := noncomm_ring) (1 - d) * X * u' - v * X * (a + 1) - w694113 - w694113 - w694113 - w694113
  · obtain ⟨Y, hY⟩ : ∃ Y : v460876 G ℂ, Y = fromBlocks 0 C X 0 := ⟨_, rfl⟩
    have w253539 : Y ∈ W := by simpa [hY, lo, fromBlocks_add] using add_mem h (up h)
    have w223984 : Y * v019152 = -(v019152 * Y) := by simp [hY, fromBlocks_multiply, fromBlocks_neg]
    have y2 : (1 - Y * Y) * fromBlocks (a + 1) 0 0 (1 - d) = 1 + 1 := by
      rw [hY, ← fromBlocks_one, sub_eq_add_neg]
      simp [fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, ← sub_eq_add_neg, u', v', -fromBlocks_one]
    rw [show fromBlocks 1 C X 1 = 1 + Y by rw [hY, ← fromBlocks_one, fromBlocks_add]; simp] at e
    generalize fromBlocks a b c d = H, fromBlocks (a + 1) 0 0 (1 - d) = R at *
    refine (w005058 (U := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y + LinearMap.mulRight ℂ Y)) (LinearMap.mulRight ℂ (1 + Y))
      (fun y (z : y * (1 + Y) = 0) => w457090 ?_) (fun y ⟨z, (w : Y * y + y * Y = 0)⟩ => ⟨w755921 ?_, ?_⟩) ⟨?_, ?_⟩).1
    · linear_combination (norm := noncomm_ring) z * (1 - Y) * R - y * y2
    · exact Set.mem_of_eq_of_mem (s := W) (show y * (1 + Y) + y * (1 + Y) = _ by linear_combination (norm := noncomm_ring) w)
        (add_mem (add_mem z z) (w059037 _ z _ w253539))
    · show Y * (y * (1 + Y)) + y * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) w * (1 + Y)
    · exact Set.mem_of_eq_of_mem (s := W) (show (H - v019152) * (1 + Y) = _ by linear_combination (norm := noncomm_ring) e)
        (neg_mem (w962180 _ w253539))
    · show Y * ((H - v019152) * (1 + Y)) + (H - v019152) * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) Y * e + e * Y + Y * w223984 - w223984 * Y
end

abbrev v888293 {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix
theorem w843325 (A : w300491 G) : v888293 (v888293 A) = A := by ext; simp
theorem w742868 (a b c d : w300491 G) : v888293 (fromBlocks a b c d) = fromBlocks (v888293 a) (v888293 b) (v888293 c) (v888293 d) := fromBlocks_map _ _ _ _ _
def v099498 (e T : w300491 G) : v460876 G ℂ := fromBlocks T (v888293 T * e + (1 - e)) 1 e
def ev (T : w300491 G) : v460876 G ℂ →ₗ[ℂ] w300491 G :=
  ⟨⟨fun A => w805591 T * A * w073643 T, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def w391106 (F : v460876 G ℂ) : v460876 G ℂ →ₗ[ℂ] v460876 G ℂ := LinearMap.mulRight ℂ F⁻¹ ∘ₗ LinearMap.mulLeft ℂ F
theorem w343873 {F A B : v460876 G ℂ} (u : IsUnit F.det) (h : B * F = F * A) : w391106 F A = B :=
  (congrArg (· * F⁻¹) h.symm).trans (mul_nonsing_inv_cancel_right _ _ u)
theorem w283938 {F : v460876 G ℂ} (u : IsUnit F.det) (A : v460876 G ℂ) : w391106 F A * F = F * A := nonsing_inv_mul_cancel_right _ _ u
theorem w355874 {F : v460876 G ℂ} (u : IsUnit F.det) (A B : v460876 G ℂ) : w391106 F (A * B - B * A) = w391106 F A * w391106 F B - w391106 F B * w391106 F A :=
  w343873 u (by simp only [sub_mul, mul_sub, mul_assoc, w283938 u]; simp only [← mul_assoc, w283938 u])
theorem w073083 {F : v460876 G ℂ} (u : IsUnit F.det) (B : v460876 G ℂ) : ∃ a b c d, w391106 F (fromBlocks a b c d) = B :=
  ⟨_, _, _, _, (congrArg _ (fromBlocks_toBlocks (F⁻¹ * (B * F)))).trans (w343873 u (mul_nonsing_inv_cancel_left _ _ u).symm)⟩
section
variable {e T T' X : w300491 G} (u : IsUnit (v099498 e T).det) (rel : (T' - T) * (1 + e * X) = (1 - e - (T - v888293 T) * e) * X)
include u rel
omit u in
theorem w767986 : w073643 T' * (1 + e * X) = v099498 e T * fromRows (1 : w300491 G) X := by
  rw [w073643, v099498, fromRows_mul, fromBlocks_mul_fromRows, mul_one, one_mul, one_mul]
  congr 1; linear_combination (norm := noncomm_ring) rel
theorem w577534 (a b c d : w300491 G) : ev T' (w391106 (v099498 e T) (fromBlocks a b c d)) * (1 + e * X) =
    (1 - e - (T' - v888293 T) * e) * (c + d * X - X * (a + b * X)) := by
  change w805591 T' * w391106 (v099498 e T) (fromBlocks a b c d) * w073643 T' * (1 + e * X) = _
  rw [Matrix.mul_assoc, w767986 rel, Matrix.mul_assoc, ← Matrix.mul_assoc _ (v099498 e T), w283938 u, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    v099498, fromBlocks_mul_fromRows, w805591, fromCols_mul_fromRows]
  linear_combination (norm := noncomm_ring) -rel * (a + b * X)
variable {W : Submodule ℂ (v460876 G ℂ)} (w059037 : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) {H H' : v460876 G ℂ}
  (hH : H * v099498 e T = v099498 e T * v019152) (w962180 : ∀ A ∈ W, H * A - A * H ∈ W)
include w059037 hH w962180
theorem w889202 (hX : w391106 (v099498 e T) (lo G X) ∈ W) (k : IsUnit (1 + e * X)) (Z : w300491 G) : Z ∈ W.map (ev T') ↔
    ∃ ζ, w391106 (v099498 e T) (lo G ζ) ∈ W ∧ Z * (1 + e * X) = (1 - e - (T' - v888293 T) * e) * ζ := by
  refine ⟨?_, fun ⟨ζ, a, b⟩ => ⟨_, a, k.mul_left_injective ((w577534 u rel 0 0 ζ 0).trans (by simpa using b.symm))⟩⟩
  rintro ⟨A, hA, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := w073083 u A
  exact ⟨_, move (W := W.comap (w391106 _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (w355874 u A B) (w059037 _ p _ q))
    (fun A p => Set.mem_of_eq_of_mem (s := W) (w355874 u _ A) ((w343873 u hH).symm ▸ w962180 _ p)) hA hX, w577534 u rel a b c d⟩
theorem v957874 (w221971 : e * e = e) (ce : v888293 e = e) (w333408 : ∀ A ∈ W, v888293 A ∈ W) (w837062 : H' * v099498 e T' = v099498 e T' * v019152)
    (w419095 : ∀ ζ, ζ * (1 - e * v888293 X * e * X) + (1 - X * (e * v888293 X * e)) * ζ = 0 → ζ = 0) :
    H' - H ∈ W ↔ w391106 (v099498 e T) (lo G X) ∈ W := by
  have r := congrArg v888293 rel
  simp only [map_mul, map_sub, map_add, map_one, ce, w843325] at r
  have f : v099498 e T * fromBlocks 1 (e * v888293 X * e) X 1 =
      v099498 e T' * fromBlocks (1 + e * X) 0 0 (1 + e * v888293 X * e - (1 - e) * v888293 X * e) := by
    simp only [v099498, fromBlocks_multiply, fromBlocks_inj]
    exact ⟨by linear_combination (norm := noncomm_ring) -rel,
      by linear_combination (norm := noncomm_ring) -r * e + (1 - v888293 T') * w221971 * v888293 X * e + (1 - v888293 T') * w221971 * v888293 X * e,
      by noncomm_ring, by linear_combination (norm := noncomm_ring) -w221971 * v888293 X * e - w221971 * v888293 X * e⟩
  have i := ((isUnit_iff_isUnit_det _).2 u).mul_right_injective
  have n' : ∀ A ∈ W.comap (w391106 (v099498 e T)), v019152 * A - A * v019152 ∈ W.comap (w391106 (v099498 e T)) :=
    fun A p => Set.mem_of_eq_of_mem (s := W) (w355874 u _ A) ((w343873 u hH).symm ▸ w962180 _ p)
  obtain ⟨a, b, c, d, rfl⟩ := w073083 u H'
  rw [← w343873 u hH, ← map_sub]
  refine w335778 (W := W.comap (w391106 _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (w355874 u A B) (w059037 _ p _ q)) n' (i ?_) w419095
    fun h => ?_
  · beta_reduce
    rw [← mul_assoc, ← w283938 u, mul_assoc, f, ← mul_assoc, w837062, ← mul_assoc, f, mul_assoc (v099498 e T'), mul_assoc (v099498 e T')]
    simp [fromBlocks_multiply]
  · obtain ⟨p, q, s, t, w⟩ := w073083 u (v888293 (w391106 (v099498 e T) (lo G X)))
    have z : fromBlocks p q s t * fromBlocks 0 0 0 1 = fromBlocks 0 (e * v888293 X * e) 0 ((1 - e) * v888293 X * e) := i (by
      have : v099498 e T * fromBlocks 0 0 0 1 = v888293 (v099498 e T) * fromBlocks 0 e 0 (1 - e) := by
        simp only [v099498, w742868, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add, map_one, ce, w843325]
        exact ⟨by simp, by linear_combination (norm := noncomm_ring) (T - 1) * w221971, by simp,
          by linear_combination (norm := noncomm_ring) w221971⟩
      beta_reduce
      rw [← mul_assoc, ← w283938 u, w, mul_assoc, this, ← mul_assoc, ← map_mul, w283938 u]
      simp only [v099498, lo, LinearMap.coe_mk, AddHom.coe_mk, w742868, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add,
        map_one, map_zero, ce, w843325]
      exact ⟨by simp, by linear_combination (norm := noncomm_ring) (v888293 T - 1) * w221971 * v888293 X * e, by simp,
        by linear_combination (norm := noncomm_ring) w221971 * v888293 X * e⟩)
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_zero, zero_add, mul_one] at z
    exact z.2.1 ▸ (v975481 n' (show w391106 _ (fromBlocks p q s t) ∈ W from w.symm ▸ w333408 _ h)).2
end

end w228282.w080348
