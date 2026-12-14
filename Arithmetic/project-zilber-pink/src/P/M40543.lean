import P.M77739
import P.M56149
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

section
variable {G : ℕ} {m n k : Type}
def Hom (e : ℕ) (F : v460876 G ℂ → ℂ) : Prop :=
  ∃ Φ : MvPolynomial (w768082 G × w768082 G) ℂ, Φ.IsHomogeneous e ∧ ∀ c : v460876 G ℂ, eval (fun x => c x.1 x.2) Φ = F c
theorem w973606 (a : ℂ) : Hom 0 fun _ : v460876 G ℂ => a :=
  ⟨_, MvPolynomial.isHomogeneous_C _ a, fun _ => MvPolynomial.eval_C _⟩
theorem w962294 (i j : w768082 G) : Hom 1 fun c : v460876 G ℂ => c i j :=
  ⟨_, MvPolynomial.isHomogeneous_X _ (i, j), fun _ => MvPolynomial.eval_X _⟩
theorem Hom.mul {e e' : ℕ} {F F' : v460876 G ℂ → ℂ} (h : Hom e F) (h' : Hom e' F') : Hom (e + e') fun c => F c * F' c :=
  let ⟨_, a, b⟩ := h
  let ⟨_, a', b'⟩ := h'
  ⟨_, a.mul a', fun c => by rw [map_mul, b, b']⟩
theorem w246949 [Fintype m] {e : ℕ} {F : m → v460876 G ℂ → ℂ} (h : ∀ i, Hom e (F i)) : Hom e fun c => ∑ i, F i c := by
  choose Φ a b using h
  exact ⟨_, MvPolynomial.IsHomogeneous.sum Finset.univ Φ e fun i _ => a i, fun c => by simp only [map_sum, b]⟩
def w815707 (e : ℕ) (F : v460876 G ℂ → Matrix m n ℂ) : Prop := ∀ i j, Hom e fun c => F c i j
theorem w002391 (a : Matrix m n ℂ) : w815707 0 fun _ : v460876 G ℂ => a := fun _ _ => w973606 _
theorem w815707.mul [Fintype n] {e e' : ℕ} {F : v460876 G ℂ → Matrix m n ℂ} {F' : v460876 G ℂ → Matrix n k ℂ} (h : w815707 e F)
    (h' : w815707 e' F') : w815707 (e + e') fun c => F c * F' c := fun i j => w246949 fun l => (h i l).mul (h' l j)
theorem w815707.v957874 {e : ℕ} {F : v460876 G ℂ → v460876 g ℂ} (h : w815707 e F) (p : v460876 g ℂ →ₗ[ℂ] v460876 g ℂ) :
    w815707 e fun c => p (F c) := fun i j => by
  have h1 := w246949 fun a : w613553 g × w613553 g => (h a.1 a.2).mul (w973606 (p (single a.1 a.2 1) i j))
  convert h1 using 2 with c
  beta_reduce
  rw [w994687 p, Matrix.sum_apply]
  rfl
variable {Γ : Subgroup (w467740 G)} {𝒵 : Set (v460876 G ℂ × ℂ)}
theorem w291510 (C : w016332 Γ 𝒵) (e : ℕ) {F : v460876 G ℂ → ℂ} (h : Hom (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * w154094 ℂ γ) = F z.1) :
    ∀ z ∈ 𝒵, F z.1 = z.2 ^ (2 * e) * F 1 ∧ (z.2 ≠ 0 → F (z.2⁻¹ • z.1) = F 1) := by
  obtain ⟨Φ, a, b⟩ := h
  intro z hz
  have h1 := C e Φ a (fun z hz γ hγ => by rw [b, b, hi z hz γ hγ]) z hz
  rw [b, b] at h1
  refine ⟨h1, fun h0 => ?_⟩
  rw [← b, show eval (fun x => (z.2⁻¹ • z.1) x.1 x.2) Φ = _ from w145791 a z.2⁻¹ fun x => z.1 x.1 x.2, b, h1,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
theorem w247464 (C : w016332 Γ 𝒵) (e : ℕ) {F : v460876 G ℂ → Matrix m n ℂ} (h : w815707 (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * w154094 ℂ γ) = F z.1) {z : v460876 G ℂ × ℂ} (hz : z ∈ 𝒵) (h0 : z.2 ≠ 0) :
    F (z.2⁻¹ • z.1) = F 1 :=
  Matrix.ext fun i j => (w291510 C e (h i j) (fun z hz γ hγ => by rw [hi z hz γ hγ]) z hz).2 h0
end

theorem w307995 {R : Type} (A : v460876 (g + r) R) (x y : w613553 g) : w769232 A x y = A (w694113 g r (.inl x)) (w694113 g r (.inl y)) := by
  rcases x with x | x <;> rcases y with y | y <;> rfl
theorem w350752 {c γ : v460876 (g + r) ℂ} (h : ∀ x j, c (w694113 g r (.inl x)) (.inl (Fin.natAdd g j)) = 0)
    (h' : ∀ j y, γ (w694113 g r (.inr (.inr j))) (w694113 g r (.inl y)) = 0) : w769232 (c * γ) = w769232 c * w769232 γ := by
  ext x y
  have h1 : ∀ j, c (w694113 g r (.inl x)) (w694113 g r (.inr (.inl j))) = 0 := h x
  rw [w307995, Matrix.mul_apply, Matrix.mul_apply, ← (w694113 g r).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type (α₁ := Fin r)]
  simp only [h1, h', zero_mul, mul_zero, Finset.sum_const_zero, add_zero, w307995]
def w480433 (x : v460876 g ℂ) : v460876 g ℂ := -J (Fin g) ℂ * xᵀ * J (Fin g) ℂ
theorem w211806 (x y : v460876 g ℂ) : w480433 (x * y) = w480433 y * w480433 x := by
  simp only [w480433, transpose_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (J (Fin g) ℂ) (J (Fin g) ℂ), J_squared, Matrix.one_mul, neg_neg]
theorem w729647 : w480433 (1 : v460876 g ℂ) = 1 := by
  rw [w480433, transpose_one, Matrix.mul_one, Matrix.neg_mul, J_squared, neg_neg]

theorem w446149 : w180593 := by
  intro _ w924829 w066881 g r Γ 𝒵 𝔫 τ C hn hΓ z hz h0
  obtain ⟨nd, p, hp⟩ := w082439 w924829 hn
  have ne : ∀ (x : w613553 g) (j : Fin r), w694113 g r (.inl x) ≠ .inl (Fin.natAdd g j) := fun x j h =>
    Sum.inl_ne_inr ((w694113 g r).injective (a₂ := .inr (.inl j)) h)
  have col : ∀ γ ∈ Γ, ∀ j i, w154094 ℂ γ i (.inl (Fin.natAdd g j)) = (1 : v460876 (g + r) ℂ) i (.inl (Fin.natAdd g j)) := by
    intro γ hγ j i
    have h1 := congrFun ((hΓ γ hγ).1 j) i
    rw [low, mulVec_single_one, col_apply, Pi.single_apply] at h1
    rw [w154094, map_apply, h1, one_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  have row : ∀ γ ∈ Γ, (∀ j y, w154094 ℂ γ (w694113 g r (.inr (.inr j))) (w694113 g r (.inl y)) = 0) ∧
      w480433 (w769232 (w154094 ℂ γ)) * w769232 (w154094 ℂ γ) = 1 := by
    intro γ hγ
    obtain ⟨-, γ₀, b, c, w087246, w105579⟩ := (w066881 g r).2.2.1 γ (hΓ γ hγ).1
    refine ⟨fun j y => ?_, ?_⟩
    · rw [← w526850, w105579]
      simp [w228282.toC, v453658, w683382]
    · rw [show w769232 (w154094 ℂ γ) = w154094 ℂ γ₀ by rw [w154094, w154094, w087246]; rfl, w480433, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (w154094 ℂ γ₀)ᵀ, SymplecticGroup.mem_iff'.1 (w232605 ℂ γ₀), Matrix.neg_mul, J_squared, neg_neg]
  have sq := fun j i => w291510 C 1 ((w962294 i (.inl (Fin.natAdd g j))).mul (w962294 i (.inl (Fin.natAdd g j))))
    fun z _ γ hγ => by
      have h1 : (z.1 * w154094 ℂ γ) i (.inl (Fin.natAdd g j)) = z.1 i (.inl (Fin.natAdd g j)) := by
        conv_rhs => rw [← Matrix.mul_one z.1]
        simp only [Matrix.mul_apply, col γ hγ]
      rw [h1]
  have pm : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, w769232 (z.1 * w154094 ℂ γ) = w769232 z.1 * w769232 (w154094 ℂ γ) := fun z hz γ hγ =>
    w350752 (fun x j => by
      have h1 := (sq j (w694113 g r (.inl x)) z hz).1
      rw [one_apply_ne (ne x j), mul_zero, mul_zero] at h1
      exact mul_self_eq_zero.1 h1) (row γ hγ).1
  have hp1 : w815707 1 fun c : v460876 (g + r) ℂ => w769232 c := fun i j => w962294 _ _
  have w110546 : w815707 1 fun c : v460876 (g + r) ℂ => w480433 (w769232 c) :=
    ((w002391 _).mul (e' := 1) fun i j => hp1 j i).mul (w002391 _)
  have w303567 : ∀ y : v460876 g ℚ, (∀ a ∈ 𝔫, y * a = a * y) →
      w769232 (z.2⁻¹ • z.1) * w228282.toC y * w480433 (w769232 (z.2⁻¹ • z.1)) = w228282.toC y := fun y hy => by
    have h1 := w247464 C 1 ((hp1.mul (w002391 (w228282.toC y))).mul w110546) (fun z hz γ hγ => by
      rw [pm z hz γ hγ, w211806, Matrix.mul_assoc (w769232 z.1), (hΓ γ hγ).2.1 y hy, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (w769232 (w154094 ℂ γ)), mul_eq_one_comm.1 (row γ hγ).2, Matrix.mul_one]) hz h0
    rwa [w594174, w729647, Matrix.one_mul, Matrix.mul_one] at h1
  have w824431 : ∀ y : v460876 g ℂ, w769232 (z.2⁻¹ • z.1) * p (w480433 (w769232 (z.2⁻¹ • z.1)) * y * w769232 (z.2⁻¹ • z.1)) *
      w480433 (w769232 (z.2⁻¹ • z.1)) = p y := fun y => by
    have h1 := w247464 C 2 ((hp1.mul (((w110546.mul (w002391 y)).mul hp1).v957874 p)).mul w110546) (fun z hz γ hγ => by
      have w674330 := (row γ hγ).2
      have w399631 := mul_eq_one_comm.1 w674330
      have w514551 : w769232 (w154094 ℂ γ⁻¹) = w480433 (w769232 (w154094 ℂ γ)) := (left_inv_eq_right_inv w674330 (by
        rw [← w350752 (fun x j => by rw [col γ hγ, one_apply_ne (ne x j)]) (row _ (Γ.inv_mem hγ)).1, ← w192163,
          mul_inv_cancel, w081574, w594174])).symm
      have f1 := (hΓ γ hγ).2.2
      have f2 := (hΓ _ (Γ.inv_mem hγ)).2.2
      rw [w514551, Matrix.inv_eq_right_inv w674330] at f2
      rw [Matrix.inv_eq_right_inv w399631] at f1
      rw [pm z hz γ hγ, w211806]
      generalize w480433 (w769232 (w154094 ℂ γ)) = x' at *
      generalize w769232 (w154094 ℂ γ) = x at *
      have e : ∀ Y, p (x' * Y * x) = x' * p Y * x := fun Y =>
        sub_eq_zero.1 (nd _ (sub_mem (hp _).1 (f2 _ (hp Y).1)) fun Z w512847 => by
          have t1 := (hp (x' * Y * x)).2 Z w512847
          have t2 := (hp Y).2 _ (f1 Z w512847)
          rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm] at t2
          simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at t1 t2 ⊢
          linear_combination t2 - t1)
      rw [show x' * w480433 (w769232 z.1) * y * (w769232 z.1 * x) = x' * (w480433 (w769232 z.1) * y * w769232 z.1) * x by
        simp only [Matrix.mul_assoc], e]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x x', w399631, Matrix.one_mul]) hz h0
    rwa [w594174, w729647, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h1
  have w456038 := w303567 1 fun a _ => by rw [Matrix.one_mul, Matrix.mul_one]
  rw [w220188, Matrix.mul_one] at w456038
  have w475049 := mul_eq_one_comm.1 w456038
  refine ⟨SymplecticGroup.mem_iff.2 ?_, fun j => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · have h1 : w815707 1 fun c : v460876 (g + r) ℂ => c := w962294
    have h2 := w247464 C 1 (F := fun c => c * J (Fin (g + r)) ℂ * cᵀ)
      ((h1.mul (w002391 _)).mul (e' := 1) fun i j => h1 j i) (fun z _ γ _ => by
        conv_rhs => rw [← SymplecticGroup.mem_iff.1 (w232605 ℂ γ)]
        simp only [transpose_mul, Matrix.mul_assoc]) hz h0
    rwa [transpose_one, Matrix.mul_one, Matrix.one_mul] at h2
  · have h1 := fun i => (sq j i z hz).2 h0
    have h2 := h1 (.inl (Fin.natAdd g j))
    rw [one_apply_eq, mul_self_eq_mul_self_iff] at h2
    generalize z.2⁻¹ • z.1 = c at h1 h2
    have h3 : ∀ i, i ≠ .inl (Fin.natAdd g j) → c i (.inl (Fin.natAdd g j)) = 0 := fun i hi => by
      have h4 := h1 i
      rw [one_apply_ne hi, mul_zero] at h4
      exact mul_self_eq_zero.1 h4
    refine h2.imp (fun h => funext fun i => ?_) fun h => funext fun i => ?_ <;>
    · by_cases hi : i = .inl (Fin.natAdd g j)
      · simp [low, hi, h]
      · simp [low, hi, h3 i hi]
  · conv_rhs => rw [← w303567 y hy, Matrix.mul_assoc, w475049, Matrix.mul_one]
  · have h1 := w824431 (w769232 (z.2⁻¹ • z.1) * a * w480433 (w769232 (z.2⁻¹ • z.1)))
    have h2 : p a = a := (sub_eq_zero.1 (nd _ (sub_mem ha (hp a).1) (hp a).2)).symm
    rw [Matrix.inv_eq_right_inv w456038]
    generalize w480433 (w769232 (z.2⁻¹ • z.1)) = x' at *
    generalize w769232 (z.2⁻¹ • z.1) = x at *
    rw [show x' * (x * a * x') * x = a by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x' x, w475049, Matrix.one_mul, Matrix.mul_one], h2] at h1
    rw [h1]
    exact (hp _).1

end w228282.w468798.w799655
