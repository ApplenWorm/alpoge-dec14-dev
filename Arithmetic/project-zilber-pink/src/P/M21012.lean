import Mathlib
import P.M81238

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex NumberField w581521.w209888
open w692049 (w793557 w277309)
open E (w870640 w265173 v734540)

section w295548
variable {n : ℕ} (L : w148367 n)

theorem w519798 {R : Type} [CommRing R] (x : w295602 n R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem w362646 {R : Type} [CommRing R] (x y : w295602 n R) (k : Fin n) :
    (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * (L.c i k j : R) * y j := by
  simp only [Matrix.mulVec, dotProduct, w519798, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem w042496 {R : Type} [CommRing R] (x y : w295602 n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  rw [Pi.neg_apply, w362646, w362646]
  have h : ∀ i j, x i * (L.c i k j : R) * y j = -(y j * (L.c j k i : R) * x i) := by
    intro i j; rw [L.alt j i k]; push_cast; ring
  simp_rw [h, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem w218069 {R : Type} [CommRing R] (a b u v : Fin n) :
    ∑ w, ((L.c a u w : R) * L.c b w v - L.c b u w * L.c a w v) = ∑ k, (L.c a k b : R) * L.c k u v := by
  have h := congrFun (congrFun (L.jac a b) u) v
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [Finset.sum_sub_distrib]
  exact h'

theorem w516278 {R : Type} [CommRing R] (f g : Fin n → Fin n → R) :
    ∑ w, (∑ a, f a w) * (∑ b, g b w) = ∑ a, ∑ b, ∑ w, f a w * g b w := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem w232848 {R : Type} [CommRing R] (f g : Fin n → Fin n → R) :
    ∑ w, (∑ b, g b w) * (∑ a, f a w) = ∑ a, ∑ b, ∑ w, g b w * f a w := by
  rw [w516278 g f, Finset.sum_comm]

theorem w993122 {R : Type} [CommRing R] (F : Fin n → Fin n → Fin n → R) (G : Fin n → R) :
    ∑ k, (∑ a, ∑ b, F a k b) * G k = ∑ a, ∑ b, ∑ k, F a k b * G k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem w422749 {R : Type} [CommRing R] (x y : w295602 n R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  ext u v
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, w519798]
  simp only [w519798, w362646]
  rw [w993122 (fun a k b => x a * (L.c a k b : R) * y b) (fun k => (L.c k u v : R)),
    w516278 (fun a w => x a * (L.c a u w : R)) (fun b w => y b * (L.c b w v : R)),
    w232848 (fun a w => x a * (L.c a w v : R)) (fun b w => y b * (L.c b u w : R)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  have h1 : ∑ k, x a * (L.c a k b : R) * y b * (L.c k u v : R) =
      x a * y b * ∑ k, (L.c a k b : R) * L.c k u v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, ← w218069, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem w485757 {R : Type} [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem w049044 {R : Type} [CommRing R] (i j : Fin n) :
    w825663 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
  simp [w825663, Matrix.trace, Matrix.mul_apply]

theorem w569292 {R : Type} [CommRing R] (u v : w295602 n R) :
    u ⬝ᵥ (w825663 L R *ᵥ v) = (ad L R u * ad L R v).trace := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, w049044]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w378465 {R : Type} [CommRing R] (u v : w295602 n R) :
    u ⬝ᵥ (w825663 L R *ᵥ v) = v ⬝ᵥ (w825663 L R *ᵥ u) := by
  rw [w569292, w569292, Matrix.trace_mul_comm]

theorem w311037 {R : Type} [CommRing R] (v x y : w295602 n R) :
    (ad L R (ad L R v *ᵥ x) * ad L R y).trace = (ad L R v * ad L R (ad L R x *ᵥ y)).trace := by
  rw [w422749, w422749, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem w868367 (y : w295602 n ℝ) (hy : y ∈ w715738 L) : (w825663 L ℚ).det ≠ 0 := by
  have hP : (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))).PosDef := hy.2
  have h1 := hP.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul] at h1
  have h2 : (w825663 L ℝ).det ≠ 0 := by intro h; apply h1; rw [h]; ring
  have h3 : w825663 L ℝ = (Rat.castHom ℝ).mapMatrix (w825663 L ℚ) := by ext i j; simp [w825663]
  rw [h3, ← RingHom.map_det] at h2
  intro h; apply h2; rw [h]; simp

theorem w619141 (hK : (w825663 L ℚ).det ≠ 0) (f : w295602 n ℚ)
    (h : ∀ x y, f ⬝ᵥ (ad L ℚ x *ᵥ y) = 0) : f = 0 := by
  have hKu : IsUnit (w825663 L ℚ).det := isUnit_iff_ne_zero.mpr hK
  set v := (w825663 L ℚ)⁻¹ *ᵥ f with w826706
  have w573381 : w825663 L ℚ *ᵥ v = f := by
    rw [w826706, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKu, Matrix.one_mulVec]
  have hf : ∀ w, f ⬝ᵥ w = (ad L ℚ v * ad L ℚ w).trace := by
    intro w; rw [← w573381, dotProduct_comm, w569292, Matrix.trace_mul_comm]
  have hinj : ∀ z, w825663 L ℚ *ᵥ z = 0 → z = 0 := fun z hz => by
    have h5 := congrArg (fun t => (w825663 L ℚ)⁻¹ *ᵥ t) hz
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKu] using h5
  have h2 : ∀ x, ad L ℚ v *ᵥ x = 0 := by
    intro x
    apply hinj
    ext j
    have w911673 : Pi.single j 1 ⬝ᵥ (w825663 L ℚ *ᵥ (ad L ℚ v *ᵥ x)) = 0 := by
      rw [w569292, Matrix.trace_mul_comm, w311037, ← hf]
      exact h x _
    simpa using w911673
  have h3 : ad L ℚ v = 0 := by
    rw [Matrix.ext_iff_mulVec]
    intro x; rw [h2, Matrix.zero_mulVec]
  ext j
  have h7 := hf (Pi.single j 1)
  rw [h3, Matrix.zero_mul, Matrix.trace_zero] at h7
  simpa using h7

theorem w960017 (hK : (w825663 L ℚ).det ≠ 0) (X : w427199 n ℚ) (h : ∀ x, X * ad L ℚ x = 0) : X = 0 := by
  ext i j
  have w376869 := w619141 L hK (fun k => X i k) (fun x y => by
    have h1 : X *ᵥ (ad L ℚ x *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, h x, Matrix.zero_mulVec]
    exact congrFun h1 i)
  exact congrFun w376869 j

theorem w243584 {w : w427199 n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) (x : w295602 n ℚ) :
    ad L ℚ (w *ᵥ x) = w * ad L ℚ x := by
  rw [Matrix.ext_iff_mulVec]
  intro y
  rw [w042496 L (w *ᵥ x) y, Matrix.mulVec_mulVec, ← hw y, ← Matrix.mulVec_mulVec, w042496 L y x,
    Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem w788899 (hK : (w825663 L ℚ).det ≠ 0) {w₁ w₂ : w427199 n ℚ}
    (h₁ : ∀ z, w₁ * ad L ℚ z = ad L ℚ z * w₁) (h₂ : ∀ z, w₂ * ad L ℚ z = ad L ℚ z * w₂) :
    w₁ * w₂ = w₂ * w₁ := by
  have w004267 := w960017 L hK (w₁ * w₂ - w₂ * w₁) (fun x => by
    have e1 : w₁ * w₂ * ad L ℚ x = w₂ * (w₁ * ad L ℚ x) := by
      rw [Matrix.mul_assoc, ← w243584 L h₂ x, h₁, w243584 L h₂ x, Matrix.mul_assoc, ← h₁ x]
    rw [Matrix.sub_mul, e1, Matrix.mul_assoc, sub_self])
  exact sub_eq_zero.mp w004267

theorem w329758 {α αi w : w427199 n ℚ} (h1 : α * αi = 1) (h2 : αi * α = 1)
    (hα : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) :
    ∀ z, (α * w * αi) * ad L ℚ z = ad L ℚ z * (α * w * αi) := by
  intro z
  have e1 : α * ad L ℚ (αi *ᵥ z) = ad L ℚ z * α := by
    rw [hα, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have e2 : αi * ad L ℚ z = ad L ℚ (αi *ᵥ z) * αi := by
    calc αi * ad L ℚ z = αi * (ad L ℚ z * α) * αi := by simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = αi * (α * ad L ℚ (αi *ᵥ z)) * αi := by rw [e1]
      _ = ad L ℚ (αi *ᵥ z) * αi := by rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
  calc α * w * αi * ad L ℚ z = α * (w * (αi * ad L ℚ z)) := by simp only [Matrix.mul_assoc]
    _ = α * (w * ad L ℚ (αi *ᵥ z)) * αi := by rw [e2]; simp only [Matrix.mul_assoc]
    _ = α * ad L ℚ (αi *ᵥ z) * w * αi := by rw [hw]; simp only [Matrix.mul_assoc]
    _ = ad L ℚ z * (α * w * αi) := by rw [e1]; simp only [Matrix.mul_assoc]

theorem w170574 {N : ℕ} {P W : w427199 N ℝ} (hP : P.PosDef) (hW : Wᵀ * P = P * W) :
    0 ≤ (W * W).trace ∧ ((W * W).trace = 0 → W = 0) := by
  set G := LDL.lowerInv hP with hG
  set w452882 := ⅟G with w899331
  have w498175 : w452882 * G = 1 := invOf_mul_self G
  have w221977 : G * w452882 = 1 := mul_invOf_self G
  have hT : Gᵀ * w452882ᵀ = 1 := by rw [← Matrix.transpose_mul, w498175, Matrix.transpose_one]
  have hD : LDL.diag hP = G * P * Gᵀ := by
    rw [LDL.diag_eq_lowerInv_conj, Matrix.conjTranspose_eq_transpose_of_trivial]
  set d := LDL.diagEntries hP with w257869
  have hd : ∀ j, 0 < d j := by
    intro j
    have h1 : d j = (G * P * Gᵀ) j j := by rw [← hD]; simp [LDL.diag, d]
    rw [h1, Matrix.mul_mul_apply, Matrix.transpose_transpose]
    have w713276 : G j ≠ 0 := by
      intro h0
      have h2 : (G * w452882) j j = 1 := by rw [w221977]; simp
      rw [Matrix.mul_apply] at h2
      simp [h0] at h2
    simpa using hP.dotProduct_mulVec_pos w713276
  set u := w452882ᵀ * W * Gᵀ with w657862
  have hut : uᵀ = G * Wᵀ * w452882 := by
    rw [w657862]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsym : uᵀ * LDL.diag hP = LDL.diag hP * u := by
    rw [hut, hD, w657862]
    calc G * Wᵀ * w452882 * (G * P * Gᵀ) = G * (Wᵀ * P) * Gᵀ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc w452882 G, w498175, Matrix.one_mul]
      _ = G * (P * W) * Gᵀ := by rw [hW]
      _ = G * P * Gᵀ * (w452882ᵀ * W * Gᵀ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ w452882ᵀ, hT, Matrix.one_mul]
  have hrel : ∀ i j, u j i * d j = d i * u i j := by
    intro i j
    have h4 := congrFun (congrFun hsym i) j
    simpa [LDL.diag, Matrix.mul_diagonal, Matrix.diagonal_mul, d] using h4
  have w592256 : (W * W).trace = (u * u).trace := by
    have h5 : u * u = w452882ᵀ * (W * W) * Gᵀ := by
      rw [w657862]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ w452882ᵀ, hT, Matrix.one_mul]
    rw [h5, Matrix.trace_mul_cycle, hT, Matrix.one_mul]
  have w491884 : (u * u).trace = ∑ i, ∑ j, u i j * u j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have w220495 : ∀ i j, u i j * u j i = (u i j) ^ 2 * (d i / d j) := by
    intro i j
    have h' : u j i = d i * u i j / d j := (eq_div_iff (hd j).ne').mpr (hrel i j)
    rw [h']
    field_simp
  have hnn : ∀ i j, 0 ≤ u i j * u j i := fun i j => by
    rw [w220495]; exact mul_nonneg (sq_nonneg _) (div_pos (hd i) (hd j)).le
  constructor
  · rw [w592256, w491884]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
  · intro h0
    rw [w592256, w491884] at h0
    have hu : u = 0 := by
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).mp h0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp h1 j (Finset.mem_univ j)
      rw [w220495] at h2
      have h3 : (u i j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h (div_pos (hd i) (hd j)).ne'
      simpa using h3
    have w911673 : W = Gᵀ * u * w452882ᵀ := by
      rw [w657862]; simp only [Matrix.mul_assoc]
      rw [hT, Matrix.mul_one, ← Matrix.mul_assoc, hT, Matrix.one_mul]
    rw [w911673, hu, Matrix.mul_zero, Matrix.zero_mul]

theorem w777867 (y : w295602 n ℝ) (hy : y ∈ w715738 L) {w : w427199 n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w)
    (hs : wᵀ * w825663 L ℚ = w825663 L ℚ * w) : 0 ≤ (w * w).trace ∧ ((w * w).trace = 0 → w = 0) := by
  set W := (Rat.castHom ℝ).mapMatrix w with w591657
  have hP : (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))).PosDef := hy.2
  have hK : w825663 L ℝ = (Rat.castHom ℝ).mapMatrix (w825663 L ℚ) := by ext i j; simp [w825663]
  have hC : ∀ i, W * (L.c i).map (Int.cast : ℤ → ℝ) = (L.c i).map (Int.cast : ℤ → ℝ) * W := by
    intro i
    have h1 := congrArg (Rat.castHom ℝ).mapMatrix (hw (Pi.single i 1))
    rw [map_mul, map_mul, w485757] at h1
    have h2 : (Rat.castHom ℝ).mapMatrix ((L.c i).map (Int.cast : ℤ → ℚ)) =
        (L.c i).map (Int.cast : ℤ → ℝ) := by ext a b; simp
    rwa [h2] at h1
  have hA : Commute W (ad L ℝ y) := by
    show W * ad L ℝ y = ad L ℝ y * W
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hC]
  have w048101 : Wᵀ * w825663 L ℝ = w825663 L ℝ * W := by
    have h3 := congrArg (Rat.castHom ℝ).mapMatrix hs
    rw [map_mul, map_mul] at h3
    rw [hK, ← h3]
    congr 1
  have hX : Commute W (1 + (2 : ℝ) • ad L ℝ y ^ 2) :=
    (Commute.one_right W).add_right ((hA.pow_right 2).smul_right (2 : ℝ))
  have w325611 : Wᵀ * (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))) =
      (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))) * W := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, w048101, Matrix.mul_assoc, hX.eq,
      Matrix.mul_assoc]
  obtain ⟨h7, w376869⟩ := w170574 hP w325611
  have w592256 : (W * W).trace = (((w * w).trace : ℚ) : ℝ) := by
    rw [w591657, ← map_mul]
    simp [Matrix.trace]
  rw [w592256] at h7 w376869
  refine ⟨by exact_mod_cast h7, fun h0 => ?_⟩
  have w004267 := w376869 (by rw [h0]; simp)
  ext i j
  have w754179 := congrFun (congrFun w004267 i) j
  simpa [w591657] using w754179

theorem w118503 {w : w427199 n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) :
    wᵀ * w825663 L ℚ = w825663 L ℚ * w := by
  ext i j
  have e1 : (w825663 L ℚ * w) i j = (ad L ℚ (Pi.single i 1) * ad L ℚ (w *ᵥ Pi.single j 1)).trace := by
    rw [← w569292, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e2 : (wᵀ * w825663 L ℚ) i j = (ad L ℚ (w *ᵥ Pi.single i 1) * ad L ℚ (Pi.single j 1)).trace := by
    rw [← w569292]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
  rw [e1, e2, w243584 L hw, w243584 L hw, hw (Pi.single i 1), Matrix.mul_assoc]

end w295548

section w793114
variable {n : ℕ}

theorem w804880 {a b : w427199 n ℚ} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hab : Commute a b) :
    IsIntegral ℤ (a + b) ∧ IsIntegral ℤ (a * b) ∧ IsIntegral ℤ (a - b) := by
  have hc : ({a, b} : Set (w427199 n ℚ)).Pairwise Commute := by
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  let S := Algebra.adjoin ℤ ({a, b} : Set (w427199 n ℚ))
  letI : CommRing S := Algebra.adjoinCommRingOfComm ℤ hc
  have hai : (a : w427199 n ℚ) ∈ S := Algebra.subset_adjoin (by simp)
  have w521748 : (b : w427199 n ℚ) ∈ S := Algebra.subset_adjoin (by simp)
  have ha' : IsIntegral ℤ (⟨a, hai⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).mp ha
  have hb' : IsIntegral ℤ (⟨b, w521748⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).mp hb
  exact ⟨(ha'.add hb').map S.val, (ha'.mul hb').map S.val, (ha'.sub hb').map S.val⟩

theorem w116174 (z : ℤ) {x : w427199 n ℚ} (hx : IsIntegral ℤ x) : IsIntegral ℤ ((z : ℚ) • x) := by
  have h1 : (z : ℚ) • x = algebraMap ℤ (w427199 n ℚ) z * x := by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast (algebraMap ℤ (w427199 n ℚ))]
  rw [h1]
  exact (w804880 isIntegral_algebraMap hx (Algebra.commutes z x)).2.1

theorem w640413 (A : w427199 n ℤ) : IsIntegral ℤ (w277309 A) :=
  (Matrix.isIntegral A).map_of_comp_eq (RingHom.id ℤ) (Int.castRingHom ℚ).mapMatrix (RingHom.ext_int _ _)

theorem w434426 {α αi w : w427199 n ℚ} (h1 : α * αi = 1) (h2 : αi * α = 1) (hw : IsIntegral ℤ w) :
    IsIntegral ℤ (α * w * αi) := by
  let f : w427199 n ℚ →ₐ[ℤ] w427199 n ℚ :=
    { toFun := fun x => α * x * αi
      map_one' := by simp [h1]
      map_mul' := fun x y => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun z => by
        show α * (algebraMap ℤ (w427199 n ℚ) z) * αi = algebraMap ℤ (w427199 n ℚ) z
        rw [← Algebra.commutes, Matrix.mul_assoc, h1, Matrix.mul_one] }
  exact hw.map f

theorem w684134 {w : w427199 n ℚ} (hw : IsIntegral ℤ w) : ∃ z : ℤ, w.trace = z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [Matrix.trace]⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let K := AlgebraicClosure ℚ
  set W := (algebraMap ℚ K).mapMatrix w with w591657
  have hW : IsIntegral ℤ W := hw.map_of_comp_eq (RingHom.id ℤ) (algebraMap ℚ K).mapMatrix (RingHom.ext_int _ _)
  obtain ⟨p, w527694, hp⟩ := hW
  have w432456 : ∀ μ ∈ W.charpoly.roots, IsIntegral ℤ μ := by
    intro μ hμ
    have hμ' : μ ∈ spectrum K W :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
    have h1 := spectrum.subset_polynomial_aeval W (p.map (algebraMap ℤ K)) ⟨μ, hμ', rfl⟩
    have h2 : Polynomial.aeval W (p.map (algebraMap ℤ K)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hp
    rw [h2, spectrum.zero_eq, Set.mem_singleton_iff] at h1
    refine ⟨p, w527694, ?_⟩
    rw [← Polynomial.eval_map]
    exact h1
  have hsum : IsIntegral ℤ W.trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    exact multiset_sum_mem (S := integralClosure ℤ K) _ (fun μ hμ => w432456 μ hμ)
  have w592256 : W.trace = algebraMap ℚ K w.trace := by
    simp [w591657, Matrix.trace]
  rw [w592256] at hsum
  have h3 : IsIntegral ℤ w.trace :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K) (algebraMap ℚ K).injective).mp hsum
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨z, by rw [← hz]; simp⟩

end w793114


def w103159 (D : w063846) (l : ℕ) (w : w427199 D.n ℚ) : Prop :=
  (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) ∧ IsIntegral ℤ w ∧
    ∃ (s : ℕ) (B : w427199 D.n ℤ), (l : ℚ) ^ s • w = w277309 B

theorem w456987 : w835103 := by
  intro D l M hl hM w138088 α hα ω hω
  obtain ⟨w725063, ⟨w271445, w547519⟩, ⟨w630743, A, hA⟩⟩ := hα
  obtain ⟨-, w557112, -, w962288, -, hBi⟩ := w547519
  have w399353 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  have hK := w868367 D.L D.y₀ D.mem
  have hu : IsUnit α.det := isUnit_iff_ne_zero.mpr w557112
  set αi := α⁻¹ with w229893
  have h1 : α * αi = 1 := Matrix.mul_nonsing_inv α hu
  have h2 : αi * α = 1 := Matrix.nonsing_inv_mul α hu
  have w131884 : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := w725063.1
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have w535141 : ∀ a b : w427199 D.n ℚ, (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      (∀ z, b * ad D.L ℚ z = ad D.L ℚ z * b) → ∀ z, (a - b) * ad D.L ℚ z = ad D.L ℚ z * (a - b) :=
    fun a b ha hb z => by rw [Matrix.sub_mul, Matrix.mul_sub, ha z, hb z]
  have w778374 : ∀ a b : w427199 D.n ℚ, (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      (∀ z, b * ad D.L ℚ z = ad D.L ℚ z * b) → ∀ z, (a + b) * ad D.L ℚ z = ad D.L ℚ z * (a + b) :=
    fun a b ha hb z => by rw [Matrix.add_mul, Matrix.mul_add, ha z, hb z]
  have w760654 : ∀ (q : ℚ) (a : w427199 D.n ℚ), (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      ∀ z, (q • a) * ad D.L ℚ z = ad D.L ℚ z * (q • a) :=
    fun q a ha z => by rw [Matrix.smul_mul, Matrix.mul_smul, ha z]
  have w190810 : ∀ w : w427199 D.n ℚ, (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) →
      ∀ z, (α * w * αi) * ad D.L ℚ z = ad D.L ℚ z * (α * w * αi) :=
    fun w hw => w329758 D.L h1 h2 w131884 hw
  have hpos : ∀ w : w427199 D.n ℚ, (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) →
      0 ≤ (w * w).trace ∧ ((w * w).trace = 0 → w = 0) :=
    fun w hw => w777867 D.L D.y₀ D.mem hw (w118503 D.L hw)
  have w490386 : ∀ a b : w427199 D.n ℚ, ((α * a * αi) * (α * b * αi)).trace = (a * b).trace := by
    intro a b
    have h3 : (α * a * αi) * (α * b * αi) = α * (a * b) * αi := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
    rw [h3, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  have w172296 : ∀ X Y : w427199 D.n ℤ, w277309 (X * Y) = w277309 X * w277309 Y := fun X Y =>
    map_mul (Int.castRingHom ℚ).mapMatrix X Y
  have hzs : ∀ X Y : w427199 D.n ℤ, w277309 (X - Y) = w277309 X - w277309 Y := fun X Y =>
    map_sub (Int.castRingHom ℚ).mapMatrix X Y
  have w351557 : ∀ w : w427199 D.n ℚ, α * w * αi - w = (α - 1) * w * αi - w * (α - 1) * αi := by
    intro w
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h1]
    abel
  have w338755 : w277309 A = (M : ℚ)⁻¹ • ((l : ℚ) ^ w630743 • (α - 1)) := by
    rw [hA, smul_smul, inv_mul_cancel₀ hMq, one_smul]
  have w552476 : w277309 w962288 = (l : ℚ) ^ w271445 • αi := by rw [hBi]; push_cast; rfl
  have w424931 : ∀ w, w103159 D l w → w103159 D l ((M : ℚ)⁻¹ • (α * w * αi - w)) ∧
      (M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w)) = α * w * αi - w := by
    rintro w ⟨w524708, w852892, s, w700898, w573568⟩
    have w262441 : (M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w)) = α * w * αi - w := by
      rw [smul_smul, mul_inv_cancel₀ hMq, one_smul]
    have hE : (l : ℚ) ^ (w630743 + s + w271445) • ((M : ℚ)⁻¹ • (α * w * αi - w)) =
        w277309 (A * w700898 * w962288 - w700898 * A * w962288) := by
      rw [hzs, w172296, w172296, w172296, w172296, w338755, w552476, ← w573568, w351557 w, pow_add, pow_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    refine ⟨⟨w760654 _ _ (w535141 _ _ (w190810 w w524708) w524708), ?_, w630743 + s + w271445, A * w700898 * w962288 - w700898 * A * w962288, ?_⟩, w262441⟩
    · have hcomm : Commute (α * w * αi) w := w788899 D.L hK (w190810 w w524708) w524708
      have w570499 : IsIntegral ℤ ((M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w))) := by
        rw [w262441]; exact (w804880 (w434426 h1 h2 w852892) w852892 hcomm).2.2
      have hle : IsIntegral ℤ ((l : ℚ) ^ (w630743 + s + w271445) • ((M : ℚ)⁻¹ • (α * w * αi - w))) := by
        rw [hE]; exact w640413 _
      have hcop : IsCoprime (M : ℤ) ((l ^ (w630743 + s + w271445) : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right _ w138088)
      obtain ⟨a, b, hab⟩ := hcop
      have hX := w116174 a w570499
      have hY := w116174 b hle
      have hXY := ((((Commute.refl ((M : ℚ)⁻¹ • (α * w * αi - w))).smul_left (M : ℚ)).smul_left
        (a : ℚ)).smul_right ((l : ℚ) ^ (w630743 + s + w271445))).smul_right (b : ℚ)
      have hsum := (w804880 hX hY hXY).1
      have hab' : (a : ℚ) * M + b * (l : ℚ) ^ (w630743 + s + w271445) = 1 := by exact_mod_cast hab
      have hee : ∀ E : w427199 D.n ℚ, (a : ℚ) • ((M : ℚ) • E) + (b : ℚ) • ((l : ℚ) ^ (w630743 + s + w271445) • E) = E :=
        fun E => by rw [smul_smul, smul_smul, ← add_smul, hab', one_smul]
      rw [hee] at hsum
      exact hsum
    · exact hE
  have hind : ∀ N : ℕ, ∀ w, w103159 D l w → (w * w).trace = N → α * w * αi = w := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro w hw w592256
    by_cases hN : N = 0
    · have h0 : w = 0 := (hpos w hw.1).2 (by rw [w592256, hN]; simp)
      rw [h0]; simp
    obtain ⟨w924505, w262441⟩ := w424931 w hw
    set e := (M : ℚ)⁻¹ • (α * w * αi - w) with w768611
    have hCe := w924505.1
    obtain ⟨z, hz⟩ := w684134 (w804880 w924505.2.1 w924505.2.1 (Commute.refl e)).2.1
    have w404670 : 0 ≤ (e * e).trace := (hpos e hCe).1
    have hcc : ((α * w * αi) * (α * w * αi)).trace = (w * w).trace := w490386 w w
    set w364621 := α * w * αi with w801438
    have hsq : (w364621 - w) * (w364621 - w) = w364621 * w364621 - w364621 * w - w * w364621 + w * w := by noncomm_ring
    have w886000 : (w364621 + w) * (w364621 + w) = w364621 * w364621 + w364621 * w + w * w364621 + w * w := by noncomm_ring
    have w056908 := (hpos (w364621 + w) (w778374 _ _ (w190810 w hw.1) hw.1)).1
    rw [w886000, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm w w364621,
      hcc, w592256] at w056908
    have w432643 : ((w364621 - w) * (w364621 - w)).trace = (M : ℚ) ^ 2 * (e * e).trace := by
      rw [← w262441, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_smul,
        smul_eq_mul]
      ring
    rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm w w364621, hcc,
      w592256] at w432643
    have hM3 : (3 : ℚ) ≤ M := by exact_mod_cast hM
    have w854262 : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have w004267 : (9 : ℚ) * (e * e).trace ≤ (M : ℚ) ^ 2 * (e * e).trace :=
      mul_le_mul_of_nonneg_right (by nlinarith) w404670
    have hbound : (e * e).trace < N := by nlinarith
    have w815141 : (0 : ℤ) ≤ z := by
      have w754179 : (0 : ℚ) ≤ z := hz ▸ w404670
      exact_mod_cast w754179
    have hlt : z.toNat < N := by
      have w206190 : (z : ℚ) < N := hz ▸ hbound
      have h12 : z < N := by exact_mod_cast w206190
      omega
    have hce : α * e * αi = e := ih z.toNat hlt e w924505 (by
      rw [hz]; exact_mod_cast (Int.toNat_of_nonneg w815141).symm)
    have w579418 : ((w364621 - w) * e).trace = 0 := by
      rw [Matrix.sub_mul, Matrix.trace_sub]
      have h13 : (w364621 * e).trace = (w * e).trace := by
        conv_lhs => rw [← hce]
        exact w490386 w e
      rw [h13, sub_self]
    rw [← w262441, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at w579418
    have hT : (e * e).trace = 0 := by
      rcases mul_eq_zero.mp w579418 with h | h
      · exact absurd h hMq
      · exact h
    have he0 : e = 0 := (hpos e hCe).2 hT
    have w428469 : w364621 - w = 0 := by rw [← w262441, he0, smul_zero]
    exact sub_eq_zero.mp w428469
  set d : ℕ := ∏ i, ∏ j, (ω i j).den with hd
  have w579870 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => (ω i j).den_nz
  have hint : ∀ i j, ∃ z : ℤ, (d : ℚ) * ω i j = z := by
    intro i j
    have w672845 : (ω i j).den ∣ d :=
      (Finset.dvd_prod_of_mem (fun j => (ω i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (ω i j).den) (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := w672845
    refine ⟨(ω i j).num * k, ?_⟩
    rw [hk]
    push_cast
    rw [show ((ω i j).den : ℚ) * (k : ℚ) * ω i j = (k : ℚ) * (ω i j * (ω i j).den) by ring,
      Rat.mul_den_eq_num]
    ring
  choose Z w512847 using hint
  set w₀ := (d : ℚ) • ω with hw₀
  have w477705 : w₀ = w277309 (Matrix.of Z) := by
    ext i j
    simp [hw₀, w277309, w512847]
  have w479919 : w103159 D l w₀ :=
    ⟨w760654 _ _ w399353, by rw [w477705]; exact w640413 _, 0, Matrix.of Z, by rw [pow_zero, one_smul, w477705]⟩
  obtain ⟨z, hz⟩ := w684134 (w804880 w479919.2.1 w479919.2.1 (Commute.refl w₀)).2.1
  have w815141 : (0 : ℤ) ≤ z := by
    have w754179 : (0 : ℚ) ≤ z := hz ▸ (hpos w₀ w479919.1).1
    exact_mod_cast w754179
  have hfix := hind z.toNat w₀ w479919 (by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg w815141).symm)
  have w900903 : α * w₀ = w₀ * α := by
    calc α * w₀ = α * w₀ * αi * α := by rw [Matrix.mul_assoc _ αi α, h2, Matrix.mul_one]
      _ = w₀ * α := by rw [hfix]
  rw [hw₀, Matrix.mul_smul, Matrix.smul_mul] at w900903
  exact smul_right_injective (w427199 D.n ℚ) (by exact_mod_cast w579870 : (d : ℚ) ≠ 0) w900903

end w581521.E7
