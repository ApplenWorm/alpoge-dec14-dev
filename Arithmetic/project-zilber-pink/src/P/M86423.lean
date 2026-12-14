import P.M57893
import P.M62028
import P.M43593

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Top.U
open Matrix Module w581521.L NormedSpace
variable {n m k : ℕ} {L : w148367 n} {L' : w148367 m} {L'' : w148367 k}

theorem w882072 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V)
    (a : ∀ x y, B x y = -B y x) (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) :
    ∃ (L : w148367 (finrank ℚ V)) (e : V ≃ₗ[ℚ] w295602 (finrank ℚ V) ℚ), ∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y := by
  let b₀ := finBasis ℚ V
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin (finrank ℚ V) × Fin (finrank ℚ V) × Fin (finrank ℚ V) => b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1)
  have d0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd)
  choose c hc using h
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] w427199 (finrank ℚ V) ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have w573381 : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => (hc (i, k, j)).trans (zsmul_eq_mul _ _)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin (finrank ℚ V))
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w573381, w573381, w573381, w573381, w573381, ← map_sub, j]
  · rw [← w573381, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]

theorem w502884 : w836032 := fun 𝔤 _ _ _ =>
  ⟨_, w882072 (LinearMap.mk₂ ℚ (fun x y : 𝔤 => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul) (fun x y => (lie_skew x y).symm)
    fun x y z => (lie_lie x y z).symm⟩

section
variable (R : Type) [Field R] [CharZero R]
def w246276 {a b : Type} (α : Matrix a b ℚ) : Matrix a b R := α.map (Rat.cast : ℚ → R)
def w972854 (x : w295602 n ℚ) : w295602 n R := fun i => x i
variable {R}
theorem w675402 (α : Matrix (Fin k) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) : w246276 R (α * β) = w246276 R α * w246276 R β :=
  Matrix.map_mul (f := Rat.castHom R)
theorem w568596 : w246276 R (1 : w427199 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w757076 : w246276 R (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem w442127 {ι : Type} [Fintype ι] (f : ι → Matrix (Fin m) (Fin n) ℚ) : w246276 R (∑ i, f i) = ∑ i, w246276 R (f i) :=
  Matrix.ext fun a b => by simp [w246276, Matrix.sum_apply]
theorem w172034 (α : Matrix (Fin m) (Fin n) ℚ) (x : w295602 n ℚ) : w246276 R α *ᵥ w972854 R x = w972854 R (α *ᵥ x) :=
  funext fun i => by simp [w246276, w972854, mulVec, dotProduct]
theorem w824640 (x : w295602 n ℚ) : ad L R (w972854 R x) = w246276 R (ad L ℚ x) := Matrix.ext fun i j => by simp [ad, w246276, w972854, Matrix.sum_apply]
theorem gen {a b c : ℕ} {A : Matrix (Fin a) (Fin n) ℚ} {B : Matrix (Fin n) (Fin b) ℚ} {S : Matrix (Fin n) (Fin c) ℚ}
    {A' : Matrix (Fin a) (Fin m) ℚ} {B' : Matrix (Fin m) (Fin b) ℚ} {S' : Matrix (Fin m) (Fin c) ℚ}
    (h : ∀ x, A * ad L ℚ (S *ᵥ x) * B = A' * ad L' ℚ (S' *ᵥ x) * B') (y : w295602 c R) :
    w246276 R A * ad L R (w246276 R S *ᵥ y) * w246276 R B = w246276 R A' * ad L' R (w246276 R S' *ᵥ y) * w246276 R B' := by
  induction ((w395428 (U := ⊤)).2 fun _ => trivial : y ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    have := congrArg (w246276 R) (h x)
    simp only [w675402, ← w824640, ← w172034] at this
    exact this
  | zero => simp [w611040]
  | add x z _ _ a b => simp only [mulVec_add, w512220, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => simp only [mulVec_smul, w758509, Matrix.mul_smul, Matrix.smul_mul, a]

variable (L L') in
def w949582 {R : Type} [CommRing R] (α : Matrix (Fin m) (Fin n) R) : Prop := ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α
variable (R) in
theorem w949582.v508012 {α : Matrix (Fin m) (Fin n) ℚ} (h : w949582 L L' α) : w949582 L L' (w246276 R α) := fun y => by
  simpa only [w568596, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
    gen (R := R) (L := L) (L' := L') (A := α) (S := 1) (B := 1) (A' := 1) (S' := α) (B' := α) (fun x => by simpa using h x) y
omit [CharZero R] in
theorem w949582.w059037 {α : Matrix (Fin m) (Fin n) R} (h : w949582 L L' α) (x y) : α *ᵥ ad L R x *ᵥ y = ad L' R (α *ᵥ x) *ᵥ α *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
omit [CharZero R] in
theorem w949582.mul {α : Matrix (Fin m) (Fin n) R} {β : Matrix (Fin k) (Fin m) R} (h : w949582 L L' α) (h' : w949582 L' L'' β) :
    w949582 L L'' (β * α) := fun x => by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc, mulVec_mulVec]

variable (L L') in
structure w943200 {R : Type} [CommRing R] (ι : Matrix (Fin n) (Fin m) R) (π : Matrix (Fin m) (Fin n) R) : Prop where
  one : π * ι = 1
  inc : ∀ a, ad L R (ι *ᵥ a) = ι * ad L' R a * π
  w314679 : w949582 L L' π
variable (R) in
theorem w943200.v508012 {ι : Matrix (Fin n) (Fin m) ℚ} {π} (h : w943200 L L' ι π) : w943200 L L' (w246276 R ι) (w246276 R π) :=
  ⟨by rw [← w675402, h.one, w568596], fun y => by
    simpa only [w568596, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
      gen (R := R) (L := L) (L' := L') (A := 1) (S := ι) (B := 1) (A' := ι) (S' := 1) (B' := π) (fun x => by simpa using h.inc x) y,
    h.w314679.v508012 R⟩
end

namespace w943200
variable {R : Type} [Field R] {ι : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R} (h : w943200 L L' ι π)
include h
theorem v361912 (a) : π *ᵥ ι *ᵥ a = a := by rw [mulVec_mulVec, h.one, one_mulVec]
theorem w168457 : w949582 L' L ι := fun a => by rw [h.inc, Matrix.mul_assoc, h.one, Matrix.mul_one]
theorem w465623 (x) : ad L R x * ι = ι * ad L' R (π *ᵥ x) := ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, w605519, h.inc, ← mulVec_mulVec, ← mulVec_mulVec, w605519, mulVec_neg, neg_neg, mulVec_mulVec]
theorem v324100 : ιᵀ * w825663 L R = w825663 L' R * π := by
  have : ∀ u v, u ⬝ᵥ (ιᵀ * w825663 L R) *ᵥ v = u ⬝ᵥ (w825663 L' R * π) *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w891079, ← mulVec_mulVec, w891079, h.inc, Matrix.mul_assoc,
      h.w314679, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.one, Matrix.one_mul]
  exact Matrix.ext fun i j => by simpa using this (Pi.single i 1) (Pi.single j 1)
theorem w857491 (x) (s : ℕ) : π * ad L R x ^ s = ad L' R (π *ᵥ x) ^ s * π := by
  induction s with
  | zero => simp
  | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h.w314679, pow_succ, Matrix.mul_assoc]
theorem w814766 (x) : ιᵀ * -(w825663 L R * w178655 L x) = -(w825663 L' R * w178655 L' (π *ᵥ x)) * π := by
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h.v324100, Matrix.mul_assoc, Matrix.mul_assoc, w178655, w178655, Matrix.mul_add π,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h.w857491, Matrix.mul_one, Matrix.one_mul]
end w943200

theorem w943200.v749107 {ι : Matrix (Fin n) (Fin m) ℝ} {π} (h : w943200 L L' ι π) {y : w295602 n ℝ} (a : y ∈ w715738 L) : π *ᵥ y ∈ w715738 L' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (· * ι) (h.w857491 y 3)
    simp only [a.1, Matrix.mul_neg, h.w314679 y, Matrix.neg_mul, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
    exact this.symm
  · have := a.2.conjTranspose_mul_mul_same (B := ι) (Function.LeftInverse.injective h.v361912)
    change (ιᵀ * -(w825663 L ℝ * w178655 L y) * ι).PosDef at this
    rwa [h.w814766, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
theorem w112785 {κ : Type} [Fintype κ] {m : κ → ℕ} {L' : ∀ j, w148367 (m j)} {ι : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ}
    {π : ∀ j, Matrix (Fin (m j)) (Fin n) ℝ} (h : ∀ j, w943200 L (L' j) (ι j) (π j)) (e : ∑ j, ι j * π j = 1) {y : w295602 n ℝ}
    (a : ∀ j, π j *ᵥ y ∈ w715738 (L' j)) : y ∈ w715738 L := by
  refine ⟨?_, ?_⟩
  · rw [← one_mul (_ ^ 3), ← one_mul (-ad L ℝ y), ← e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, (h j).w857491, (a j).1, Matrix.mul_assoc, Matrix.mul_neg (π j), (h j).w314679, Matrix.neg_mul]
  · have q : -(w825663 L ℝ * w178655 L y) = ∑ j, (π j)ᴴ * -(w825663 (L' j) ℝ * w178655 (L' j) (π j *ᵥ y)) * π j := by
      rw [← one_mul (-(w825663 L ℝ * _)), ← transpose_one, ← e, transpose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_mul, Matrix.mul_assoc, (h j).w814766, Matrix.mul_assoc]; rfl
    change (-(w825663 L ℝ * w178655 L y)).PosDef
    have s := fun j => (a j).2.posSemidef.conjTranspose_mul_mul_same (π j)
    rw [q, posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_sum _ fun j _ => s j).1, fun v v0 => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, π j *ᵥ v ≠ 0 := not_forall.1 fun z => v0 (by
      rw [← one_mulVec v, ← e, sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, z, mulVec_zero])
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s i).dotProduct_mulVec_nonneg v) ⟨j, Finset.mem_univ j, ?_⟩
    have := (a j).2.dotProduct_mulVec_pos hj
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this

theorem w066167 {α : Matrix (Fin m) (Fin n) ℝ} (h : ∀ y ∈ w715738 L, α *ᵥ y ∈ w715738 L') {J y : w295602 n ℝ} (b : y ∈ v202846 L J) :
    α *ᵥ y ∈ v202846 L' (α *ᵥ J) :=
  (isPreconnected_connectedComponentIn.image α.mulVec (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
    ⟨J, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩), rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact h u (connectedComponentIn_subset _ _ hu)) ⟨y, b, rfl⟩

open scoped Matrix.Norms.Operator in
theorem w812465 {φ : Matrix (Fin m) (Fin n) ℝ} {A : w427199 n ℝ} {B : w427199 m ℝ} (h : φ * A = B * φ) : φ * exp A = exp B * φ := by
  have p : ∀ s : ℕ, φ * A ^ s = B ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (Matrix.addMonoidHomMulLeft φ) (continuous_const.matrix_mul continuous_id)
  have b := (exp_series_hasSum_exp' (𝕂 := ℝ) B).map (Matrix.addMonoidHomMulRight φ) (continuous_id.matrix_mul continuous_const)
  refine a.unique (b.congr_fun ?_)
  intro s
  simp [p]
theorem w949582.w293545 (hc : Lie.w725101) {α : Matrix (Fin m) (Fin n) ℝ} (h : w949582 L L' α) {J y : w295602 n ℝ} (a : α *ᵥ J ∈ w715738 L') (b : y ∈ v202846 L J) :
    α *ᵥ y ∈ v202846 L' (α *ᵥ J) := by
  obtain ⟨Y, -, -, rfl⟩ := (hc n L J (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩)).2.2.2.2.2.1 y b
  rw [mulVec_mulVec, w812465 (h Y), ← mulVec_mulVec]
  exact w421469 _ (mem_connectedComponentIn a)
end w581521.Top.U
