import P.M55083

set_option autoImplicit false
noncomputable section
namespace v805736.w305071
open Matrix Complex w810138
open v805736.w693728 (w747341 v439092 v481252 w290682 w787870 v501848 w924622)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace D
section
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
def w785338 (u : V) : V →ₗ[ℚ] V := LinearMap.id - (B u).smulRight ((2 / B u u) • u)
theorem w981999 (u v : V) : w785338 B u v = v - (2 * B u v / B u u) • u := by
  rw [w785338, LinearMap.sub_apply, LinearMap.smulRight_apply, smul_smul, LinearMap.id_apply]
  congr 2
  ring

theorem w521383 [Fintype ι] (hB : ∀ v w, B v w = B w v) (e : ι → V) (hs : Submodule.span ℚ (Set.range e) = ⊤)
    (ho : ∀ i j, i ≠ j → B (e i) (e j) = 0) (hd : ∀ i, B (e i) (e i) ≠ 0) (G : (V →ₗ[ℚ] V) → Prop)
    (w979360 : G LinearMap.id) (w413139 : ∀ u f, B u u ≠ 0 → G f → G (w785338 B u ∘ₗ f)) (f : V →ₗ[ℚ] V)
    (hf : ∀ v w, B (f v) (f w) = B v w) : G f := by
  classical
  have r1 : ∀ u, B u u ≠ 0 → ∀ v w, B (w785338 B u v) (w785338 B u w) = B v w := fun u hu v w => by
    simp only [w981999, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hB v u]
    field_simp
    ring
  have r2 : ∀ u f, B u u ≠ 0 → G (w785338 B u ∘ₗ f) → G f := fun u f hu h => by
    have h1 : w785338 B u ∘ₗ (w785338 B u ∘ₗ f) = f := LinearMap.ext fun v => by
      have h2 : 2 * B u (f v) / B u u + 2 * (B u (f v) - 2 * B u (f v) / B u u * B u u) / B u u = 0 := by
        field_simp
        ring
      rw [LinearMap.comp_apply, LinearMap.comp_apply, w981999, w981999, map_sub, map_smul, smul_eq_mul, sub_sub,
        ← add_smul, h2, zero_smul, sub_zero]
    exact h1 ▸ w413139 u _ hu h
  have w080042 : ∀ u v, B u v = 0 → w785338 B u v = v := fun u v h => by simp [w981999, h]
  have w773159 : ∀ v w, B v v = B w w → B (v - w) (v - w) ≠ 0 → w785338 B (v - w) v = w := fun v w h h0 => by
    have h1 : 2 * B (v - w) v = B (v - w) (v - w) := by
      simp only [map_sub, LinearMap.sub_apply, h, hB w v]
      ring
    rw [w981999, h1, div_self h0, one_smul, sub_sub_cancel]
  suffices H : ∀ (s : Finset ι) (f : V →ₗ[ℚ] V), (∀ v w, B (f v) (f w) = B v w) → (∀ i ∉ s, f (e i) = e i) → G f from
    H Finset.univ f hf fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f _ h
    have : f = LinearMap.id := LinearMap.ext_on_range hs fun i => h i (Finset.notMem_empty i)
    exact this ▸ w979360
  | insert a s ha ih =>
    have key : ∀ f : V →ₗ[ℚ] V, (∀ v w, B (f v) (f w) = B v w) → (∀ i ∉ insert a s, f (e i) = e i) →
        B (f (e a) - e a) (f (e a) - e a) ≠ 0 → G f := fun f hf h h0 => by
      refine r2 _ f h0 (ih _ (fun v w => (r1 _ h0 _ _).trans (hf v w)) fun i hi => ?_)
      by_cases hia : i = a
      · rw [hia]; exact w773159 _ _ (hf _ _) h0
      · have h1 := h i (by simp [hia, hi])
        rw [LinearMap.comp_apply, h1]
        refine w080042 _ _ ?_
        have h2 := hf (e a) (e i)
        rw [h1] at h2
        rw [map_sub, LinearMap.sub_apply, h2, sub_self]
    intro f hf h
    by_cases h0 : B (f (e a) - e a) (f (e a) - e a) = 0
    · refine r2 _ f (hd a) (key _ (fun v w => (r1 _ (hd a) _ _).trans (hf v w)) (fun i hi => ?_) ?_)
      · rw [LinearMap.comp_apply, h i hi]
        exact w080042 _ _ (ho _ _ fun h1 => hi (h1 ▸ Finset.mem_insert_self a s))
      · have h1 := hf (e a) (e a)
        have h2 := hd a
        simp only [map_sub, LinearMap.sub_apply, h1, hB (f (e a)) (e a)] at h0
        have h3 : B (e a) (f (e a)) = B (e a) (e a) := by linarith
        simp only [LinearMap.comp_apply, w981999, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, h1, hB (f (e a)) (e a), h3, mul_div_assoc, div_self h2]
        intro h4
        exact h2 (by linarith)
    · exact key f hf h h0

theorem v791119 {g : ℕ} (c : V →ₗ[ℚ] v460876 g ℚ) (h1 : ∀ v, w238469 (c v))
    (h2 : ∀ v w, c v * c w + c w * c v = (-2 * B v w) • 1) (u : V) (f : V →ₗ[ℚ] V) (hu : B u u ≠ 0)
    (h : ∃ (x : v460876 g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * c v = ε • c (f v) * x) :
    ∃ (x : v460876 g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * c v = ε • c ((w785338 B u ∘ₗ f) v) * x := by
  obtain ⟨x, ε, ν, a1, a2, a3, w560602⟩ := h
  have w747348 : c u * c u = (-B u u) • 1 := by
    have := h2 u u
    linear_combination (norm := module) (2 : ℚ)⁻¹ • this
  refine ⟨c u * x, -ε, _, mul_ne_zero hu a1, ?_, by rcases a3 with rfl | rfl <;> simp, fun v => ?_⟩
  · have w583709 : (c u)ᵀ * J (Fin g) ℚ * c u = B u u • J (Fin g) ℚ := by
      rw [eq_neg_of_add_eq_zero_left (h1 u), neg_mul, mul_assoc, w747348, mul_smul_comm, mul_one, neg_smul, neg_neg]
    calc (c u * x)ᵀ * J (Fin g) ℚ * (c u * x) = xᵀ * ((c u)ᵀ * J (Fin g) ℚ * c u) * x := by
          simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [w583709, mul_smul_comm, smul_mul_assoc, a2, smul_smul]
  · have w462446 : c u * (ε • c (f v)) = (-ε) • c ((w785338 B u ∘ₗ f) v) * c u := by
      rw [LinearMap.comp_apply, w981999, map_sub, map_smul, smul_mul_assoc, sub_mul, smul_mul_assoc, w747348, smul_smul,
        mul_neg, div_mul_cancel₀ _ hu, mul_smul_comm, eq_sub_of_add_eq (h2 u (f v))]
      module
    rw [mul_assoc, w560602, ← mul_assoc, w462446, mul_assoc]
end

theorem v037707 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem w040872 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

variable {m g : ℕ} {Q : w599178 m ℤ} {K : w704127 Q g}
theorem w932971 (R : Type) [Field R] (h k : w599178 m ℤ) : v385319 R (h * k) = v385319 R h * v385319 R k :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem w003092 (R : Type) [Field R] : v385319 R (1 : w599178 m ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem v438869 {x y : v460876 g ℚ} {h k : w599178 m ℤ} {ε η : ℚ} (a : K.Lift x h ε) (b : K.Lift y k η) :
    K.Lift (x * y) (h * k) (ε * η) := fun v => by
  rw [mul_assoc, b, ← mul_assoc, mul_smul_comm, a, w932971, ← mulVec_mulVec, ← smul_mul_assoc, smul_smul, mul_comm η,
    mul_assoc]
theorem w890894 {x y : v460876 g ℚ} {h k : w599178 m ℤ} {ε : ℚ} (a : K.Lift x h ε) (he : ε * ε = 1) (w037897 : x * y = 1)
    (yx : y * x = 1) (hk : h * k = 1) : K.Lift y k ε := fun v => by
  have h1 := congrArg (fun Z => ε • (y * Z * y)) (a (v385319 ℚ k *ᵥ v))
  simp only [mulVec_mulVec, ← w932971, hk, w003092, one_mulVec, smul_mul_assoc, mul_smul_comm, smul_smul, he,
    one_smul] at h1
  rw [← mul_assoc, yx, one_mul, ← mul_assoc, mul_assoc _ x, w037897, mul_one] at h1
  rw [smul_mul_assoc, h1]
theorem w841299 {x : v460876 g ℚ} {ν : ℚ} (hν : ν ≠ 0) (h : xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ) :
    x * x⁻¹ = 1 ∧ x⁻¹ * x = 1 := by
  have h1 : (-ν⁻¹ • (J (Fin g) ℚ * (xᵀ * J (Fin g) ℚ))) * x = 1 := by
    rw [smul_mul_assoc, mul_assoc, h, mul_smul_comm, J_squared, smul_smul, neg_mul, inv_mul_cancel₀ hν]
    simp
  have h2 := isUnit_det_of_left_inverse h1
  exact ⟨mul_nonsing_inv _ h2, nonsing_inv_mul _ h2⟩

theorem w619287 {x : v460876 g ℚ} {h : w599178 m ℤ} {ε : ℚ} (a : K.Lift x h ε) (v : Fin m → ℝ) :
    toR x * K.w321856 ℝ v = (ε : ℝ) • K.w321856 ℝ (v385319 ℝ h *ᵥ v) * toR x := by
  have c : ∀ u : Fin m → ℚ, toR (K.w321856 ℚ u) = K.w321856 ℝ fun i => (u i : ℝ) := fun u => by
    ext p q
    simp [toR, w704127.w321856, Fintype.linearCombination_apply, Matrix.sum_apply]
  have tm : ∀ A B : v460876 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have b : ∀ j, toR x * K.w321856 ℝ (Pi.single j 1) = (ε : ℝ) • K.w321856 ℝ (v385319 ℝ h *ᵥ Pi.single j 1) * toR x := fun j => by
    have h1 := congrArg toR (a (Pi.single j 1))
    rw [tm, tm, ← map_smul, c, c] at h1
    rw [← map_smul]
    convert h1 using 3
    · ext i
      simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    · ext i
      simp [v385319]
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    mul_smul_comm, b, smul_mul_assoc, smul_comm (ε : ℝ)]

theorem w766713 {h : GL (Fin m) ℤ} (hh : h.1ᵀ * Q * h.1 = Q) (z : Fin m → ℂ) :
    w747341 Q (v481252 h z) (star (v481252 h z)) = w747341 Q z (star z) := by
  have h1 : star (v481252 h z) = v481252 h (star z) := by
    ext i
    simp [v481252, mulVec, dotProduct]
  have h2 : (v385319 ℂ h.1)ᵀ * (v385319 ℂ Q * v385319 ℂ h.1) = v385319 ℂ Q := by
    have := congrArg (v385319 ℂ) hh
    rwa [w932971, w932971, mul_assoc] at this
  rw [h1]
  show (v385319 ℂ h.1 *ᵥ z) ⬝ᵥ v385319 ℂ Q *ᵥ (v385319 ℂ h.1 *ᵥ star z) = z ⬝ᵥ v385319 ℂ Q *ᵥ star z
  rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h2]
end D

open D in
theorem v811181 (alg : w655437) : w359147 := by
  intro m g Q K h hh
  obtain ⟨hs, -, hR, hH, -⟩ := alg m g Q K
  obtain ⟨-, h1, -, h2⟩ := hR ℚ
  replace h2 := fun A hA => (h2 A hA).2.2.1
  have h3 := fun v w => ((h1 v).2 w).1
  have h4 : ∀ v w, K.w321856 ℚ v * K.w321856 ℚ w - K.w321856 ℚ w * K.w321856 ℚ v ∈ K.v674267 := fun v w => by
    rw [((h1 v).2 w).2.2.2]
    exact K.v674267.smul_mem _ ((hH _).2 ⟨_, ((h1 v).2 w).2.2.1, rfl⟩)
  replace h1 := fun v => (h1 v).1
  clear hR
  obtain ⟨P, d, p1, p2, w042049⟩ := K.sig
  have w283160 : ∀ (A : w599178 m ℚ) v w, toLinearMap₂' ℚ (v385319 ℚ Q) (A *ᵥ v) (A *ᵥ w) = v ⬝ᵥ (Aᵀ * v385319 ℚ Q * A) *ᵥ w :=
    fun A v w => by
      rw [toLinearMap₂'_apply', mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mul_assoc]
  have be : ∀ i j, toLinearMap₂' ℚ (v385319 ℚ Q) (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1) = diagonal d i j := fun i j => by
    rw [w283160, show Pᵀ * v385319 ℚ Q * P = diagonal d from p2, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  obtain ⟨x, ε, ν, a1, a2, a3, w560602⟩ := w521383 (toLinearMap₂' ℚ (v385319 ℚ Q)) (fun v w => by
      rw [toLinearMap₂'_apply', toLinearMap₂'_apply', dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
        show (v385319 ℚ Q)ᵀ = v385319 ℚ Q from hs.map _])
    (fun i => P *ᵥ Pi.single i 1) (eq_top_iff.2 fun v _ => by
      rw [← one_mulVec v, ← mul_nonsing_inv _ p1.isUnit, ← mulVec_mulVec, pi_eq_sum_univ' (P⁻¹ *ᵥ v), mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (fun i j hij => by rw [be, diagonal_apply_ne _ hij])
    (fun i => by
      rw [be, diagonal_apply_eq]
      have := w042049 i
      split_ifs at this
      · exact this.ne
      · exact this.ne')
    (fun f => ∃ (x : v460876 g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * K.w321856 ℚ v = ε • K.w321856 ℚ (f v) * x)
    ⟨1, 1, 1, one_ne_zero, by simp, Or.inl rfl, fun v => by simp⟩ 
    (v791119 _ (K.w321856 ℚ) h1 fun v w => by rw [toLinearMap₂'_apply']; exact h3 v w)
    (v385319 ℚ h.1).mulVecLin (fun v w => by
      have := congrArg (v385319 ℚ) hh
      rw [w932971, w932971] at this
      rw [mulVecLin_apply, mulVecLin_apply, w283160, show (v385319 ℚ h.1)ᵀ * v385319 ℚ Q * v385319 ℚ h.1 = v385319 ℚ Q from this,
        toLinearMap₂'_apply'])
  have w531508 : K.Lift x h.1 ε := w560602
  have he : ε * ε = 1 := by rcases a3 with rfl | rfl <;> simp
  obtain ⟨w037897, yx⟩ := w841299 a1 a2
  have w391106 : ∀ {a b : v460876 g ℚ} {k : w599178 m ℤ}, K.Lift a k ε → a * b = 1 → b * a = 1 → ∀ Y ∈ K.v674267, a * Y * b ∈ K.v674267 := by
    intro a b k l w085426 w925231 Y hY
    obtain ⟨A, hA, rfl⟩ := (hH Y).1 hY
    refine (Submodule.span_le (p := K.v674267.toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)))).2 ?_ (h2 A hA)
    rintro _ ⟨v, w, rfl⟩
    show a * _ * b ∈ K.v674267
    have l' : ∀ v, a * K.w321856 ℚ v * b = K.w321856 ℚ (ε • v385319 ℚ k *ᵥ v) := fun v => by
      rw [l, mul_assoc, w085426, mul_one, map_smul]
    rw [mul_sub, sub_mul, ← w040872 w925231, ← w040872 w925231, l', l']
    exact h4 _ _
  refine ⟨x, ε, ν, a1, a2, a3, w531508, fun z => ?_,
    { toFun := fun A => ⟨x * A.1 * x⁻¹, w391106 w531508 w037897 yx _ A.2⟩
      map_add' := fun A B => Subtype.ext (show x * (A.1 + B.1) * x⁻¹ = _ + _ by rw [mul_add, add_mul])
      map_smul' := fun c A => Subtype.ext (show x * (c • A.1) * x⁻¹ = c • _ by rw [mul_smul_comm, smul_mul_assoc])
      map_lie' := fun {A B} => Subtype.ext (show x * (A.1 * B.1 - B.1 * A.1) * x⁻¹ =
          x * A.1 * x⁻¹ * (x * B.1 * x⁻¹) - x * B.1 * x⁻¹ * (x * A.1 * x⁻¹) by rw [w040872 yx, w040872 yx, mul_sub, sub_mul])
      invFun := fun A => ⟨x⁻¹ * A.1 * x, w391106 (w890894 w531508 he w037897 yx h.mul_inv) yx w037897 _ A.2⟩
      left_inv := fun A => Subtype.ext (v037707 yx A.1)
      right_inv := fun A => Subtype.ext (v037707 w037897 A.1) }, fun _ => rfl⟩
  have u1 : toR x * toR x⁻¹ = 1 :=
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by rw [w037897]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have e1 : (fun i => (v481252 h z i).re) = v385319 ℝ h.1 *ᵥ fun i => (z i).re := by
    ext i
    simp [v481252, v385319, mulVec, dotProduct]
  have e2 : (fun i => (v481252 h z i).im) = v385319 ℝ h.1 *ᵥ fun i => (z i).im := by
    ext i
    simp [v481252, v385319, mulVec, dotProduct]
  have w681963 : (ε : ℝ) * ε = 1 := by exact_mod_cast he
  rw [w704127.w399938, w704127.w399938, w766713 hh, e1, e2, inv_eq_right_inv u1, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    w619287 w531508, mul_assoc _ (toR x), w619287 w531508, mul_assoc, mul_assoc, u1, mul_one, smul_mul_smul_comm, w681963, one_smul]

end v805736.w305071
