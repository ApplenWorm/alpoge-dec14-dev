import P.M45598
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
open Lie (v298013)
variable {n l p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : w427199 n A} {x y Z Z' : w295602 n A} {S T U : Set (Fin l → ℤ)}

variable (H) in
def w467740 (S : Set (Fin l → ℤ)) (g : w427199 n A) : Prop := ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ S
variable (H) in
def w734571 (S : Set (Fin l → ℤ)) (x : w295602 n A) : Prop := ∀ i, x i ≠ 0 → H.wt i ∈ S
theorem w467740.mul (a : w467740 H S g) (b : w467740 H T g') (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : w467740 H U (g * g') := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * g' c j ≠ 0 from e)
  exact sub_add_sub_cancel (H.wt i) (H.wt c) (H.wt j) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ _ (right_ne_zero_of_mul e))
theorem w467740.v481252 (a : w467740 H S g) (b : w734571 H T x) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : w734571 H U (g *ᵥ x) := fun i e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * x c ≠ 0 from e)
  exact sub_add_cancel (H.wt i) (H.wt c) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ (right_ne_zero_of_mul e))
theorem w467740.add (a : w467740 H S g) (b : w467740 H S g') : w467740 H S (g + g') := fun i j e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i j z)) (by_contra fun z => c (b i j z))).trans (add_zero 0))
theorem w467740.smul (a : w467740 H S g) (c : A) : w467740 H S (c • g) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem w467740.map (a : w467740 H S g) (τ : A →+* B) : w467740 H S (g.map τ) := fun i j e => a i j fun z => e ((congrArg τ z).trans (map_zero τ))
theorem w734571.add (a : w734571 H S x) (b : w734571 H S y) : w734571 H S (x + y) := fun i e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i z)) (by_contra fun z => c (b i z))).trans (add_zero 0))
theorem w734571.smul (a : w734571 H S x) (c : A) : w734571 H S (c • x) := fun i e => a i (right_ne_zero_of_mul e)
theorem w734571.v480196 (a : w734571 H S x) : w734571 H S (-x) := fun i e => a i (neg_ne_zero.1 e)
theorem w734571.map (a : w734571 H S x) (τ : A →+* B) : w734571 H S (τ ∘ x) := fun i e => a i fun z => e ((congrArg τ z).trans (map_zero τ))
theorem w752984 (h : 0 ∈ S) (d : Fin n → A) : w467740 H S (diagonal d) := fun i j e => by
  obtain rfl : i = j := by_contra fun c => e (diagonal_apply_ne d c)
  rwa [sub_self]
theorem w158843 (x : w295602 n A) (i j : Fin n) : ad H.L A x i j = ∑ c, x c * H.L.c c i j := by simp [ad, Matrix.sum_apply]
theorem w734571.ad (a : w734571 H S x) : w467740 H S (ad H.L A x) := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (w158843 x i j ▸ e)
  rw [H.w779923 c j i fun z => e (by rw [z, Int.cast_zero, mul_zero]), add_sub_cancel_right]
  exact a c (left_ne_zero_of_mul e)
theorem w467740.v193183 (M : AddSubmonoid (Fin l → ℤ)) (a : w467740 H M g) (r : IsRegular g.det) (b : w467740 H S (k * g))
    (h : ∀ s ∈ S, ∀ t ∈ M, s + t ∈ S) : w467740 H S k := by
  have m : ∀ q : Polynomial A, w467740 H M (Polynomial.aeval g q) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact w752984 M.zero_mem _
    | add _ _ u v => rw [map_add]; exact u.add v
    | monomial j c u => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact u.mul a fun _ s _ t => M.add_mem s t
  have e := congrArg (Polynomial.aeval g) (Polynomial.X_mul_divX_add g.charpoly)
  rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have s := b.mul (m g.charpoly.divX) h
  rw [mul_assoc, eq_neg_of_add_eq_zero_left e, Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one] at s
  refine fun i j z => s i j (neg_ne_zero.2 fun c => z (r.left.mul_left_eq_zero_iff.1 ?_))
  rw [det_eq_sign_charpoly_coeff, mul_assoc]
  exact (congrArg _ c).trans (mul_zero _)
theorem w467740.v308409 (M : AddSubmonoid (Fin l → ℤ)) (a : w467740 H M g) (u : IsUnit g.det) : w467740 H M g⁻¹ :=
  a.v193183 M u.isRegular (by rw [nonsing_inv_mul _ u]; exact w752984 M.zero_mem _) fun _ s _ t => M.add_mem s t
variable (μ) in
def v585129 : AddSubmonoid (Fin l → ℤ) where
  carrier := {s | 0 ≤ s ⬝ᵥ μ}
  zero_mem' := (zero_dotProduct μ).ge
  add_mem' {a b} s t := (add_nonneg (show 0 ≤ a ⬝ᵥ μ from s) (show 0 ≤ b ⬝ᵥ μ from t)).trans_eq (add_dotProduct _ _ _).symm
theorem w801746 : w925180 H μ g ↔ w467740 H (v585129 μ) g := forall₂_congr fun i j => by
  show _ ↔ (_ → 0 ≤ _ ⬝ᵥ μ)
  rw [sub_dotProduct, sub_nonneg, ← not_lt, not_imp_not]
theorem w318516 (a : w925180 H μ g) (b : w925180 H μ g') : w925180 H μ (g * g') :=
  w801746.2 ((w801746.1 a).mul (w801746.1 b) fun _ s _ t => (v585129 μ).add_mem s t)
theorem v165967 (a : w925180 H μ g) (u : IsUnit g.det) : w925180 H μ g⁻¹ := w801746.2 ((w801746.1 a).v308409 _ u)
theorem w304167 (a : w925180 H μ g) (r : IsRegular g.det) (b : w925180 H μ (k * g)) : w925180 H μ k :=
  w801746.2 ((w801746.1 a).v193183 _ r (w801746.1 b) fun _ s _ t => (v585129 μ).add_mem s t)
theorem w384863 (a : w925180 H μ g) (τ : A →+* B) : w925180 H μ (g.map τ) := fun i j h => (congrArg τ (a i j h)).trans (map_zero τ)
theorem w600122 (τ : A →+* B) (v : w295602 n A) : ad H.L B (τ ∘ v) = (ad H.L A v).map τ := by
  ext i j; simp [w158843]
theorem w045393 (τ : A →+* B) (G : w427199 n A) (v : w295602 n A) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem w030529 (τ : A →+* B) {c : A} (h : ∀ x, c • (g * ad H.L A x) = ad H.L A (g *ᵥ x) * g) (v : w295602 n B) :
    τ c • (g.map τ * ad H.L B v) = ad H.L B (g.map τ *ᵥ v) * g.map τ := by
  have q : ∀ i, τ c • (g.map τ * ad H.L B (Pi.single i 1)) = ad H.L B (g.map τ *ᵥ Pi.single i 1) * g.map τ := fun i => by
    rw [show (Pi.single i 1 : w295602 n B) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      w045393, w600122, w600122, ← Matrix.map_mul, ← Matrix.map_mul, ← h]
    exact Matrix.ext fun _ _ => (map_mul τ _ _).symm
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, L.w963047, L.w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_comm (τ c), q]
theorem w433939 (a : w231902 H Λ g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 a.1.1
theorem w835229 : w231902 H Λ (1 : w427199 n A) := ⟨⟨isUnit_one, fun x => by simp⟩, w752984 (H := H) (S := Λ) Λ.zero_mem _⟩
theorem w939312 (a : w231902 H Λ g) (b : w231902 H Λ g') : w231902 H Λ (g * g') :=
  ⟨⟨a.1.1.mul b.1.1, L.w954675.mul a.1.2 b.1.2⟩, w467740.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 b.2 fun _ s _ t => Λ.add_mem s t⟩
theorem w860305 (a : w231902 H Λ g) : w231902 H Λ g⁻¹ := ⟨⟨isUnit_nonsing_inv_iff.2 a.1.1, L.w954675.v308409 a.1.2 (mul_nonsing_inv _ (w433939 a))⟩,
  w467740.v308409 Λ.toAddSubmonoid a.2 (w433939 a)⟩
theorem w179757 (a : w231902 H Λ g) (τ : A →+* B) : w231902 H Λ (g.map τ) := ⟨⟨a.1.1.map τ.mapMatrix, fun v => by
  simpa using w030529 τ (c := 1) (fun x => (one_smul _ _).trans (a.1.2 x)) v⟩, w467740.map (H := H) (S := Λ) a.2 τ⟩
theorem w769529 (u : IsUnit g.det) (τ : A →+* B) : g⁻¹.map τ = (g.map τ)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ (map_zero τ) (map_one τ)])).symm
theorem w449680 (τ : A →+* B) : (w237790 p H μ A).map τ = w237790 p H μ B := by
  rw [w237790, diagonal_map (map_zero τ)]; simp only [map_pow, map_natCast]; rfl
theorem w771491 (r : IsRegular (p : A)) (e : w237790 p H μ A * g = w237790 p H μ A * g') : g = g' := Matrix.ext fun i j =>
  (r.pow _).left ((diagonal_mul _ g i j).symm.trans ((congrFun₂ e i j).trans (diagonal_mul _ g' i j)))
theorem w766342 {c : A} (r : IsRegular c) (e : c • g = c • g') : g = g' := Matrix.ext fun i j => r.left (congrFun₂ e i j)

variable (H μ A) in
structure w161820 : Prop where
  k : IsUnit (w825663 H.L A).det
  w042391 : IsUnit (6 : A)
  w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1
theorem w367697 (τ : A →+* B) : (w825663 H.L A).map τ = w825663 H.L B := Matrix.ext fun _ _ => map_intCast τ _
theorem v392561 (s : w476069.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → w161820 H μ A := by
  refine ⟨(w825663 H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (w825663 H.L A).det = (w825663 H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (w367697 _))).symm
  exact ⟨d A ▸ u _ (fun z => s.w825663 (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
variable (H μ) in
def w601201 (A : Type) [CommRing A] : w427199 n A := diagonal fun i => ((H.wt i ⬝ᵥ μ : ℤ) : A)
variable (H μ) in
def v139598 (A : Type) [CommRing A] : w427199 n A := diagonal fun i => if H.wt i ⬝ᵥ μ = -1 then 1 else 0
variable (H μ) in
def v879687 (g : w427199 n A) : w427199 n A := v139598 H μ A * g * v139598 H μ A + (1 - v139598 H μ A)
theorem v747052 : v139598 H μ A * v139598 H μ A = v139598 H μ A := by
  rw [v139598, diagonal_mul_diagonal]; congr; ext i; split_ifs <;> simp
theorem w454723 (a b c : Fin n → A) (h : ∀ q i j, H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ → a i = b q * c j) (x : w295602 n A) :
    diagonal a * ad H.L A x = ad H.L A (diagonal b *ᵥ x) * diagonal c := Matrix.ext fun i j => by
  rw [diagonal_mul, mul_diagonal, w158843, w158843, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  · rw [mulVec_diagonal, h q i j (by rw [H.w779923 q j i z, add_dotProduct])]; ring
theorem w058631 : (v139598 H (-μ) A)ᵀ * w825663 H.L A = w825663 H.L A * v139598 H μ A := Matrix.ext fun i j => by
  rw [v139598, v139598, diagonal_transpose, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : (H.L.c i * H.L.c j).trace = 0
  · simp [w825663, z]
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a, ∑ b, H.L.c i a b * H.L.c j b a ≠ 0 from z)
  obtain ⟨b, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have e := congrArg (· ⬝ᵥ μ) ((H.w779923 i b a (left_ne_zero_of_mul z)).trans (congrArg _ (H.w779923 j a b (right_ne_zero_of_mul z))))
  simp only [add_dotProduct] at e
  rw [dotProduct_neg, show -(H.wt i ⬝ᵥ μ) = H.wt j ⬝ᵥ μ by omega]

namespace w161820
variable (G : w161820 H μ A)
include G
theorem map (τ : A →+* B) : w161820 H μ B := ⟨(τ.map_det (w825663 H.L A)).trans (congrArg det (w367697 τ)) ▸ G.k.map τ, map_ofNat τ 6 ▸ G.w042391.map τ, G.w⟩
theorem v480196 : w161820 H (-μ) A := ⟨G.k, G.w042391, fun i => by rw [dotProduct_neg, abs_neg]; exact G.w i⟩
theorem v224196 : Ring.inverse (2 : A) * 2 = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.w042391))
theorem w065835 (h : ∀ y, y ⬝ᵥ w825663 H.L A *ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← nonsing_inv_mul _ G.k, ← mulVec_mulVec, show w825663 H.L A *ᵥ x = 0 from
    funext fun i => (single_one_dotProduct i _).symm.trans (h _), mulVec_zero]
theorem inj (e : ad H.L A x = ad H.L A y) : x = y := sub_eq_zero.1 (G.w065835 fun z => by
  rw [L.w891079, L.w550753, e, sub_self, mul_zero, trace_zero])
theorem w743629 (a : w467740 H S (ad H.L A x)) : w734571 H S x := by
  classical
  have : (fun c => if H.wt c ∈ S then x c else 0) = x := G.inj (Matrix.ext fun i j => by
    by_cases m : H.wt i - H.wt j ∈ S
    · rw [w158843, w158843]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases z : H.L.c c i j = 0
      · simp [z]
      · rw [H.w779923 c j i z, add_sub_cancel_right] at m
        simp [m]
    · exact (by_contra fun z => m (w734571.ad (fun c e => by_contra fun q => e (by simp [q])) i j z)).trans
        (by_contra fun z => m (a i j (Ne.symm z))))
  exact fun i e => by_contra fun q => e (by rw [← this]; simp [q])
theorem w720762 : ∃ h, ad H.L A h = w601201 H μ A := by
  obtain ⟨h, e⟩ : ∃ h, w825663 H.L A *ᵥ h = fun i => (ad H.L A (Pi.single i 1) * w601201 H μ A).trace :=
    ⟨(w825663 H.L A)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ G.k, one_mulVec]⟩
  have t : ∀ x, (ad H.L A x * (ad H.L A h - w601201 H μ A)).trace = 0 := fun x => by
    rw [mul_sub, trace_sub, ← L.w891079, e, sub_eq_zero]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [L.w963047, L.w758509, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, dotProduct]
  have d : ∀ x, ad H.L A (w601201 H μ A *ᵥ x) = w601201 H μ A * ad H.L A x - ad H.L A x * w601201 H μ A := fun x => Matrix.ext fun i j => by
    rw [w601201, Matrix.sub_apply, diagonal_mul, mul_diagonal, w158843, w158843, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : H.L.c q i j = 0
    · simp [z]
    · rw [mulVec_diagonal, H.w779923 q j i z, add_dotProduct]; push_cast; ring
  refine ⟨h, sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun j => (G.w065835 fun y => ?_).trans (zero_mulVec _).symm)⟩
  rw [← t (ad H.L A (Pi.single j 1) *ᵥ y), L.w891079, sub_mulVec, L.w550753, d, L.w343292, L.w343292]
  simp only [mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm (ad H.L A (Pi.single j 1))]
def h : w295602 n A := G.w720762.choose
theorem w371642 : ad H.L A G.h = w601201 H μ A := G.w720762.choose_spec
theorem w337343 : w734571 H {0} G.h := G.w743629 (G.w371642 ▸ w752984 (Set.mem_singleton 0) _)
theorem w487169 (τ : A →+* B) (G' : w161820 H μ B) : τ ∘ G.h = G'.h := G'.inj (by
  rw [w600122, w371642, w371642, w601201, diagonal_map (map_zero τ)]; simp only [map_intCast]; rfl)
theorem w728920 (a : w467740 H {s | s ⬝ᵥ μ < -2} g) : g = 0 := Matrix.ext fun i j => by_contra fun z => by
  have := a i j z; have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct] at *; omega
omit G in
theorem lo (a : w135607 H μ Λ Z) : w467740 H {s | s ⬝ᵥ μ = -1} (ad H.L A Z) := w734571.ad fun i e => (a i e).1
theorem w085426 (a : w135607 H μ Λ Z) (b : w135607 H μ Λ Z') : ad H.L A Z *ᵥ Z' = 0 := funext fun i => by_contra fun z => by
  have := (lo a).v481252 (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ = -2}) (fun i e => (b i e).1)
    (fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) i z
  have := abs_le.1 (G.w i)
  simp only [Set.mem_setOf] at *; omega
theorem w881442 {Z'' : w295602 n A} (a : w135607 H μ Λ Z) (b : w135607 H μ Λ Z') (c : w135607 H μ Λ Z'') :
    ad H.L A Z * (ad H.L A Z' * ad H.L A Z'') = 0 := G.w728920 ((lo a).mul ((lo b).mul (U := {s | s ⬝ᵥ μ = -2}) (lo c)
  fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) fun _ s _ t =>
    ((add_dotProduct _ _ _).trans (congrArg₂ _ s t)).trans_lt (by norm_num))
theorem w958366 (a : w135607 H μ Λ Z) (b : w135607 H μ Λ Z') : ex H (Z + Z') = ex H Z * ex H Z' := by
  have c : ad H.L A Z' * ad H.L A Z = ad H.L A Z * ad H.L A Z' := by rw [← sub_eq_zero, ← L.w343292, G.w085426 b a, L.w611040]
  simp only [ex, L.w512220, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, c, G.w881442 a a b,
    G.w881442 a b b, mul_zero, smul_zero, add_zero]
  linear_combination (norm := module) G.v224196 • (ad H.L A Z * ad H.L A Z')
omit G in
theorem w287139 : ex H (0 : w295602 n A) = 1 := by simp [ex, L.w611040]
theorem w881410 (a : w135607 H μ Λ Z) : ex H (-Z) * ex H Z = 1 := by
  rw [← G.w958366 (w734571.v480196 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) a) a, neg_add_cancel, w287139]
theorem w477719 (τ : A →+* B) (Z : w295602 n A) : (ex H Z).map τ = ex H (τ ∘ Z) := by
  have : τ (Ring.inverse 2) = Ring.inverse 2 := by
    linear_combination Ring.inverse 2 * ((congrArg (τ _ * ·) (map_ofNat τ 2)).symm.trans ((map_mul τ _ _).symm.trans
      ((congrArg τ G.v224196).trans (map_one τ)))) - τ (Ring.inverse 2) * (G.map τ).v224196
  rw [ex, ex, w600122, ← this, sq, sq, ← Matrix.map_mul]
  generalize ad H.L A Z * ad H.L A Z = M
  ext i j
  simp [one_apply, apply_ite τ]
theorem w107602 (a : w135607 H μ Λ Z) : w231902 H Λ (ex H Z) := by
  have s : w467740 H Λ (ad H.L A Z) := w734571.ad fun i e => (a i e).2
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (G.w881410 a)), fun x => ?_⟩, ((w752984 (H := H) (S := Λ) Λ.zero_mem _).add s).add
    (w467740.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  have t := G.w881442 a a a
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.w343292, zero_mulVec, L.w611040] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.w512220, L.w758509, L.w343292]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := w766342 G.w042391.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.v224196 • (a * (b * a) - b * (a * a))
theorem w018129 (a : w135607 H μ Λ Z) (b : w135607 H μ Λ Z') : ex H Z *ᵥ Z' = Z' := by
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, G.w085426 a b, mulVec_zero, smul_zero, add_zero]
theorem w587601 (a : w135607 H μ Λ Z) : ex H Z *ᵥ G.h = G.h + Z := by
  have : ad H.L A Z *ᵥ G.h = Z := by
    rw [L.w605519, w371642]
    ext i
    by_cases z : Z i = 0
    · simp [w601201, mulVec_diagonal, z]
    · simp [w601201, mulVec_diagonal, (a i z).1]
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, this, G.w085426 a a, smul_zero, add_zero]
end w161820

end w581521.w380013.w559729
