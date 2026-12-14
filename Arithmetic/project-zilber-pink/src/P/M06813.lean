import Mathlib
import P.M54188

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888
open Matrix
open W (w039537 w748115 v699051)
open w692049 (w277309)

section
variable {R : Type} [CommRing R]

theorem w205878 {m : ℕ} (L : w148367 m) {S : Type} [CommRing S] (φ : R →+* S) (x : w295602 m R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext a b
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, map_intCast]

theorem w058646 {m : ℕ} (L : w148367 m) (v : w295602 m R) :
    ad L R v = ∑ i, v i • ad L R (Pi.single i 1) := by
  unfold ad
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem w796107 {D D₁ : w063846} {ι : w271790 D D₁} (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
    (φ : ℚ →+* R) (z : w295602 D.n R) : ι.map φ * ad D.L R z = ad D₁.L R (ι.map φ *ᵥ z) * ι.map φ := by
  have base : ∀ i, ι.map φ * ad D.L R (Pi.single i 1) = ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) * ι.map φ := by
    intro i
    have e := congrArg (fun A => A.map φ) (h (Pi.single i 1))
    simp only [Matrix.map_mul, w205878] at e
    have s1 : (fun j => φ ((Pi.single i (1 : ℚ) : w295602 D.n ℚ) j)) = (Pi.single i 1 : w295602 D.n R) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have s2 : (fun j => φ ((ι *ᵥ (Pi.single i (1 : ℚ) : w295602 D.n ℚ)) j)) = ι.map φ *ᵥ (Pi.single i 1 : w295602 D.n R) := by
      ext j; simp [Matrix.mulVec_single]
    rw [s1, s2] at e
    exact e
  rw [w058646 D.L z, Matrix.mul_sum]
  rw [w058646 D₁.L (ι.map φ *ᵥ z), Matrix.sum_mul]
  have col : ∀ i, ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) = ∑ k, ι.map φ k i • ad D₁.L R (Pi.single k 1) := by
    intro i; rw [w058646 D₁.L]; simp [Matrix.mulVec_single]
  simp only [Matrix.mul_smul, base, col, Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
end

open Complex

theorem w668658 {m : ℕ} (L : w148367 m) (x : w295602 m ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  have e : (ad L ℂ x *ᵥ x) k = ∑ i, ∑ j, x i * x j * (L.c i k j : ℂ) := by
    simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = -(∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  have h2 : (2 : ℂ) * (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = 0 := by linear_combination hS
  rw [e, Pi.zero_apply]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem w897091 (D : w063846) (y : w295602 D.n ℝ) : D.pm y *ᵥ v337716 y = 0 := by
  have a : D.w046811 y *ᵥ v337716 y = 0 := w668658 D.L (v337716 y)
  unfold w063846.pm
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec, a,
    Matrix.mulVec_zero, smul_zero, sub_zero, smul_zero]

theorem w447672 (D : w063846) (y : w295602 D.n ℝ) : D.co y y = 0 := by
  unfold w063846.co; rw [w897091, Matrix.mulVec_zero, smul_zero]

theorem w699043 {m n : ℕ} {A₁ : w427199 m ℂ} {A : w427199 n ℂ} {T : Matrix (Fin m) (Fin n) ℂ} (h : A₁ * T = T * A) :
    A₁ ^ 2 * T = T * A ^ 2 := by
  rw [pow_two, pow_two, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

abbrev w346477 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := ι.map (Rat.castHom ℂ)

section
variable {D D₁ : w063846} {ι : w271790 D D₁}

theorem w932031 (y : w295602 D.n ℝ) : v337716 (w039537 ι y) = w346477 ι *ᵥ v337716 y := by
  ext i
  simp [v337716, w039537, w346477, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem w293869 (y : w295602 D.n ℝ) : D₁.w046811 (w039537 ι y) * w346477 ι = w346477 ι * D.w046811 y := by
  unfold w063846.w046811; rw [w932031]; exact (w796107 h (Rat.castHom ℂ) (v337716 y)).symm

theorem w723095 (y : w295602 D.n ℝ) : D₁.pm (w039537 ι y) * w346477 ι = w346477 ι * D.pm y := by
  have a := w293869 h y
  have a2 := w699043 a
  unfold w063846.pm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem w804241 (y : w295602 D.n ℝ) : D₁.v132842 (w039537 ι y) * w346477 ι = w346477 ι * D.v132842 y := by
  have a := w293869 h y
  have a2 := w699043 a
  unfold w063846.v132842
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem w984847 (Z : w295602 D.n ℂ) : D₁.e2 (w346477 ι *ᵥ Z) * w346477 ι = w346477 ι * D.e2 Z := by
  have a := (w796107 h (Rat.castHom ℂ) Z).symm
  have a2 := w699043 a
  unfold w063846.e2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, a,
    Matrix.smul_mul, Matrix.mul_smul, a2]

abbrev w314716 (D : w063846) (y₁ y : w295602 D.n ℝ) : w427199 D.n ℂ := D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)

theorem w160266 (y₁ y : w295602 D.n ℝ) : w314716 D₁ (w039537 ι y₁) (w039537 ι y) * w346477 ι = w346477 ι * w314716 D y₁ y := by
  have p := w723095 h y
  have p₁ := w723095 h y₁
  have q : (1 - D₁.pm (w039537 ι y)) * w346477 ι = w346477 ι * (1 - D.pm y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p]
  have q₁ : (1 - D₁.pm (w039537 ι y₁)) * w346477 ι = w346477 ι * (1 - D.pm y₁) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p₁]
  simp only [w314716]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, p₁, ← Matrix.mul_assoc, p, Matrix.mul_assoc,
    Matrix.mul_assoc (1 - _), q₁, ← Matrix.mul_assoc (1 - D₁.pm (w039537 ι y)) (w346477 ι), q]
  simp only [Matrix.mul_assoc]

theorem w880988 (inj : Function.Injective (w346477 ι).mulVec) (y₁ y : w295602 D.n ℝ)
    (hM : IsUnit (w314716 D₁ (w039537 ι y₁) (w039537 ι y)).det) :
    D₁.co (w039537 ι y₁) (w039537 ι y) = w346477 ι *ᵥ D.co y₁ y := by
  have w432643 := w160266 h y₁ y
  set M₁ := w314716 D₁ (w039537 ι y₁) (w039537 ι y)
  set M := w314716 D y₁ y
  have i₁ : Function.Injective M₁.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hM)
  have iM : Function.Injective M.mulVec := by
    intro u v e
    apply inj; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, w432643, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  have w344452 : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 iM)
  have key : ∀ w, M₁⁻¹ *ᵥ (w346477 ι *ᵥ w) = w346477 ι *ᵥ (M⁻¹ *ᵥ w) := by
    intro w; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, Matrix.mulVec_mulVec, w432643,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ w344452, Matrix.mul_one]
  have hw : D₁.pm (w039537 ι y) *ᵥ v337716 (w039537 ι y₁) = w346477 ι *ᵥ (D.pm y *ᵥ v337716 y₁) := by
    rw [w932031, Matrix.mulVec_mulVec, w723095 h y, ← Matrix.mulVec_mulVec]
  unfold w063846.co
  rw [hw, key, Matrix.mulVec_smul]
end

section
variable {D D₁ : w063846} {ι : w271790 D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem w788516 (β₁ : w427199 D₁.n ℂ) (g : w427199 D.n ℂ) (hβ : β₁ * w346477 ι = w346477 ι * g) (y₀ : w295602 D.n ℝ)
    (Z : w295602 D.n ℂ) :
    (D₁.v132842 (w039537 ι y₀) * β₁ * D₁.e2 (w346477 ι *ᵥ Z) * D₁.v132842 (w039537 ι y₀) + (1 - D₁.v132842 (w039537 ι y₀))) * w346477 ι =
      w346477 ι * (D.v132842 y₀ * g * D.e2 Z * D.v132842 y₀ + (1 - D.v132842 y₀)) := by
  have p := w804241 h y₀
  have e := w984847 h Z
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p,
    Matrix.mul_assoc _ (D₁.v132842 _), p, ← Matrix.mul_assoc, Matrix.mul_assoc _ (D₁.e2 _), e, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ β₁, hβ, ← Matrix.mul_assoc, p]
  simp only [Matrix.mul_assoc]
end

theorem w417348 {D D₁ : w063846} {ι : w271790 D D₁} (inj : Function.Injective (w346477 ι).mulVec) :
    Function.Injective (w039537 ι : w295602 D.n ℝ → w295602 D₁.n ℝ) := by
  intro u v e
  have e' : w346477 ι *ᵥ v337716 u = w346477 ι *ᵥ v337716 v := by rw [← w932031, ← w932031, e]
  have := inj e'
  funext i
  exact Complex.ofReal_injective (congrFun this i)

section
variable {D D₁ : w063846} {ι : w271790 D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι) (inj : Function.Injective (w346477 ι).mulVec)
  (hX : ∀ y ∈ D.X, w039537 ι y ∈ D₁.X) (hy : D₁.y₀ = w039537 ι D.y₀) (hinj : Set.InjOn (D₁.co D₁.y₀) D₁.X)
include h inj hX hy hinj

theorem w271086 {y : w295602 D.n ℝ} (w793224 : y ∈ D.X) : D₁.co D₁.y₀ (w039537 ι y) = w346477 ι *ᵥ D.co D.y₀ y := by
  have m0 : D₁.y₀ ∈ D₁.X := show D₁.y₀ ∈ connectedComponentIn (w715738 D₁.L) D₁.y₀ from mem_connectedComponentIn D₁.mem
  by_cases hM : IsUnit (w314716 D₁ (w039537 ι D.y₀) (w039537 ι y)).det
  · rw [hy]; exact w880988 h inj _ _ hM
  · have z : D₁.co D₁.y₀ (w039537 ι y) = D₁.co D₁.y₀ D₁.y₀ := by
      rw [w447672, hy]; unfold w063846.co; rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]; simp
    have e := hinj (hX y w793224) m0 z
    rw [hy] at e
    have := w417348 inj e
    subst this
    rw [hy, w447672, w447672, Matrix.mulVec_zero]

theorem w214242 {f : w295602 D₁.n ℝ → ℂ} (hf : f ∈ D₁.w414667) : (fun y => f (w039537 ι y)) ∈ D.w414667 := by
  obtain ⟨⟨φ, hφ, hfe⟩, C, k, hC⟩ := hf
  refine ⟨⟨fun z => φ (w346477 ι *ᵥ z), ?_, ?_⟩, ?_⟩
  · have lin : Differentiable ℂ (fun z : w295602 D.n ℂ => w346477 ι *ᵥ z) := by
      have : (fun z : w295602 D.n ℂ => w346477 ι *ᵥ z) =
          ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin (w346477 ι))) := by
        funext z; simp
      rw [this]; exact ContinuousLinearMap.differentiable _
    refine hφ.comp lin.differentiableOn ?_
    rintro _ ⟨y, w793224, rfl⟩
    exact ⟨w039537 ι y, hX y w793224, w271086 h inj hX hy hinj w793224⟩
  · intro y w793224
    show f (w039537 ι y) = φ (w346477 ι *ᵥ D.co D.y₀ y)
    rw [hfe _ (hX y w793224), w271086 h inj hX hy hinj w793224]
  · set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ι.map (Rat.cast : ℚ → ℝ)))
    have hL : ∀ y, w039537 ι y = L y := by intro y; simp [L, w039537]
    refine ⟨max C 0 * (1 + ‖L‖) ^ k, k, fun y w793224 => ?_⟩
    have b : 1 + ‖w039537 ι y‖ ≤ (1 + ‖L‖) * (1 + ‖y‖) := by
      rw [hL]; nlinarith [L.le_opNorm y, norm_nonneg y, norm_nonneg L]
    calc ‖f (w039537 ι y)‖ ≤ C * (1 + ‖w039537 ι y‖) ^ k := hC _ (hX y w793224)
      _ ≤ max C 0 * (1 + ‖w039537 ι y‖) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * ((1 + ‖L‖) * (1 + ‖y‖)) ^ k := by gcongr
      _ = max C 0 * (1 + ‖L‖) ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow]; ring
end

theorem w827652 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) (hr : ι.rank = n) :
    Function.Injective (w346477 ι).mulVec := by
  have iq : Function.Injective ι.mulVec := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ι)
    rw [← Matrix.rank, hr, Module.finrank_fin_fun] at h1
    have h0 : LinearMap.ker (Matrix.mulVecLin ι) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact LinearMap.ker_eq_bot.1 h0
  have G : IsUnit (ιᵀ * ι).det := by
    have w882648 : Function.Injective (ιᵀ * ι).mulVec := by
      intro a b hab
      have hz : ι *ᵥ (a - b) = 0 := by
        have h0 : (ιᵀ * ι) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
        have h1 : (a - b) ⬝ᵥ ((ιᵀ * ι) *ᵥ (a - b)) = (ι *ᵥ (a - b)) ⬝ᵥ (ι *ᵥ (a - b)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h0, dotProduct_zero] at h1
        exact dotProduct_self_eq_zero.1 h1.symm
      exact sub_eq_zero.1 (iq (by rw [hz, Matrix.mulVec_zero]))
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 w882648)
  have Gc : IsUnit ((w346477 ι)ᵀ * w346477 ι).det := by
    have : (w346477 ι)ᵀ * w346477 ι = (ιᵀ * ι).map (Rat.castHom ℂ) := by
      rw [Matrix.map_mul, Matrix.transpose_map]
    rw [this]
    have hd := RingHom.map_det (Rat.castHom ℂ) (ιᵀ * ι)
    rw [RingHom.mapMatrix_apply] at hd
    rw [← hd]; exact G.map _
  have w612133 := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 Gc)
  intro u v e
  apply w612133
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

theorem w416853 (D : w063846) : D.y₀ ∈ D.X :=
  show D.y₀ ∈ connectedComponentIn (w715738 D.L) D.y₀ from mem_connectedComponentIn D.mem

theorem w163718 (hc : Lie.w725101) (coe : Lie.w264051) (D : w063846) : Set.InjOn (D.co D.y₀) D.X := by
  obtain ⟨-, -, w734129⟩ := coe D D.y₀ (w416853 D)
  have hb := (hc D.n D.L D.y₀ D.mem).1
  intro y hy y' hy' e
  obtain ⟨b, hb1, rfl⟩ := hb.surjOn hy
  obtain ⟨b', w489760, rfl⟩ := hb.surjOn hy'
  rw [(w734129 b hb1).1, (w734129 b' w489760).1] at e
  have : b = b' := by
    funext i
    have := congrArg (fun v => (v i).re) e
    simpa [Lie.w596062, v337716] using this
  rw [this]

def w671426 (D : w063846) (y₁ : w295602 D.n ℝ) (m : y₁ ∈ D.X) : w063846 := ⟨D.n, D.L, y₁, connectedComponentIn_subset _ _ m⟩

theorem w434278 (D : w063846) (y₁ : w295602 D.n ℝ) (m : y₁ ∈ D.X) : (w671426 D y₁ m).X = D.X :=
  (connectedComponentIn_eq m).symm

theorem w607911 (D : w063846) (y₁ : w295602 D.n ℝ) (m : y₁ ∈ D.X) (M : ℕ) : (w671426 D y₁ m).w499190 M = D.w499190 M := by
  have e : v202846 (w671426 D y₁ m).L (w671426 D y₁ m).y₀ = v202846 D.L D.y₀ := w434278 D y₁ m
  simp only [w063846.w499190, w323984]
  rw [e]
  rfl

def w355254 : Prop := ∀ (D : w063846) (y₁ : w295602 D.n ℝ) (m : y₁ ∈ D.X), ∃ j : w295602 D.n ℝ → ℂ, (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ Γ : Subgroup (w473129 D.n), Γ ≤ D.w499190 3 → ∀ k, ∀ f ∈ v208596 D Γ k, (fun y => j y ^ k * f y) ∈ v208596 (w671426 D y₁ m) Γ k

def w479082 : Prop := ∀ D D₁ (ι : w271790 D D₁) N X, v699051 D → v699051 D₁ → w748115 D D₁ ι N X → D₁.y₀ = w039537 ι D.y₀ →
  ∃ e : ℕ, 0 < e ∧ e ≤ D₁.n ∧ ∀ (β : w473129 D₁.n) (γ : w473129 D.n), β ∈ D₁.w499190 3 → γ ∈ D.w499190 3 → ι * w277309 γ.1 = w277309 β.1 * ι →
    ∀ y ∈ D.X, D₁.w825404 (β.1.map (Int.cast : ℤ → ℂ)) (w039537 ι y) = D.w825404 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e

theorem w285739 {D D₁ : w063846} {ι : w271790 D D₁} {γ : w473129 D.n} {β : w473129 D₁.n} (e : ι * w277309 γ.1 = w277309 β.1 * ι)
    (y : w295602 D.n ℝ) : w039537 ι (v089970 γ y) = v089970 β (w039537 ι y) := by
  have e' : (ι * w277309 γ.1).map (Rat.castHom ℝ) = (w277309 β.1 * ι).map (Rat.castHom ℝ) := by rw [e]
  rw [Matrix.map_mul, Matrix.map_mul] at e'
  have w617143 : (w277309 γ.1).map (Rat.castHom ℝ) = γ.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [w692049.w277309]
  have w020316 : (w277309 β.1).map (Rat.castHom ℝ) = β.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [w692049.w277309]
  rw [w617143, w020316, Rat.coe_castHom] at e'
  simp only [w039537, v089970, Matrix.mulVec_mulVec, e']

theorem w564012 (hc : Lie.w725101) (coe : Lie.w264051) {D D₁ : w063846} {ι : w271790 D D₁} {N X : ℕ} (hB : w748115 D D₁ ι N X)
    (hy : D₁.y₀ = w039537 ι D.y₀) {e : ℕ}
    (hd : ∀ (β : w473129 D₁.n) (γ : w473129 D.n), β ∈ D₁.w499190 3 → γ ∈ D.w499190 3 → ι * w277309 γ.1 = w277309 β.1 * ι →
      ∀ y ∈ D.X, D₁.w825404 (β.1.map (Int.cast : ℤ → ℂ)) (w039537 ι y) = D.w825404 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e)
    (Γ : Subgroup (w473129 D.n)) (hΓ : Γ ≤ D.w499190 3) (Γ₁ : Subgroup (w473129 D₁.n)) (w517565 : Γ₁ ≤ D₁.w499190 3)
    (hc' : ∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * w277309 γ.1 = w277309 β.1 * ι) (k : ℕ) (g : w295602 D₁.n ℝ → ℂ) (hg : g ∈ v208596 D₁ Γ₁ k) :
    (fun y => g (w039537 ι y)) ∈ v208596 D Γ (e * k) := by
  obtain ⟨-, hr, h, hX, -⟩ := hB
  have inj := w827652 ι hr
  refine ⟨w214242 h inj hX hy (w163718 hc coe D₁) hg.1, fun γ hγ y w793224 => ?_⟩
  obtain ⟨β, hβ, eβ⟩ := hc' γ hγ
  show g (w039537 ι (v089970 γ y)) = _ * g (w039537 ι y)
  rw [w285739 eβ, hg.2 β hβ _ (hX y w793224), hd β γ (w517565 hβ) (hΓ hγ) eβ y w793224, ← pow_mul]

theorem w951852 (hc : Lie.w725101) (coe : Lie.w264051) (mv : w355254) (dt : w479082) : w321748 := by
  intro D D₁ ι N X w563522 w293772 hB
  have m : w039537 ι D.y₀ ∈ D₁.X := hB.2.2.2.1 _ (w416853 D)
  obtain ⟨j₁, w297950, hj₁⟩ := mv D₁ _ m
  have hX' := w434278 D₁ _ m
  have hB' : w748115 D (w671426 D₁ _ m) ι N X := by
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact ⟨a, b, c, fun y hy => hX' ▸ d y hy, e, f⟩
  have w664802 : v699051 (w671426 D₁ _ m) := by
    refine ⟨fun h0 => w563522.1 (w417348 (w827652 ι hB.2.1) ?_), w293772.2⟩
    have : w039537 ι (0 : w295602 D.n ℝ) = 0 := by simp [w039537]
    rw [this]; exact h0
  obtain ⟨e, e0, en, w557112⟩ := dt D (w671426 D₁ _ m) ι N X w563522 w664802 hB' rfl
  refine ⟨e, fun y => j₁ (w039537 ι y), e0, en, fun y hy => w297950 _ (hB.2.2.2.1 y hy), ?_⟩
  intro Γ hΓ Γ₁ w517565 hc' k f hf
  have hf' := hj₁ Γ₁ w517565 k f hf
  have w407714 : Γ₁ ≤ (w671426 D₁ _ m).w499190 3 := by rw [w607911]; exact w517565
  exact w564012 hc coe hB' rfl w557112 Γ hΓ Γ₁ w407714 hc' k _ hf'

def w895375 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ) :
    (Fin e → Fin n → ℚ) →ₗ[ℚ] (Fin n₁ → ℚ) :=
  ∑ a, (Matrix.mulVecLin (ω a * ι)).comp (LinearMap.proj a)

theorem w945639 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (v : Fin e → Fin n → ℚ) : w895375 ι ω v = ∑ a, (ω a * ι) *ᵥ v a := by
  simp [w895375]

theorem w953308 {n n₁ : ℕ} (L : w148367 n) (L₁ : w148367 n₁) (ι : Matrix (Fin n₁) (Fin n) ℚ) (hn : 0 < n)
    (h : ∀ x, ι * ad L ℚ x = ad L₁ ℚ (ι *ᵥ x) * ι)
    (w942729 : ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤)
    (sp : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω * ad L₁ ℚ z = ad L₁ ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}) :
    ∃ (e : ℕ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ), (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧
      Function.Bijective (w895375 ι ω) := by
  classical
  let P : ℕ → Prop := fun e => ∃ ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ,
    (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧ Function.Injective (w895375 ι ω)
  have bound : ∀ e, P e → e ≤ n₁ := by
    rintro e ⟨ω, -, hi⟩
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  have P0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun u v _ => funext fun a => Fin.elim0 a⟩
  set e₀ := Nat.findGreatest P n₁ with he₀
  have w086616 : P e₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le n₁) P0
  obtain ⟨ω, hω, hi⟩ := w086616
  refine ⟨e₀, ω, hω, hi, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hR
  set R := LinearMap.range (w895375 ι ω)
  have w731930 : ∀ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ), (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') → ∀ x w,
      ad L₁ ℚ (ι *ᵥ x) *ᵥ ((ω' * ι) *ᵥ w) = (ω' * ι) *ᵥ (ad L ℚ x *ᵥ w) := by
    intro ω' hc x w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have w192961 : ∀ x, ∀ r ∈ R, ad L₁ ℚ (ι *ᵥ x) *ᵥ r ∈ R := by
    rintro x _ ⟨v, rfl⟩
    refine ⟨fun a => ad L ℚ x *ᵥ v a, ?_⟩
    rw [w945639, w945639, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => (w731930 (ω a) (hω a) x (v a)).symm
  obtain ⟨ω', x₀, hc', hx₀⟩ : ∃ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') ∧ (ω' * ι) *ᵥ x ∉ R := by
    by_contra hno
    push_neg at hno
    apply hR
    refine eq_top_iff.2 (le_trans sp (Submodule.span_le.2 ?_))
    rintro _ ⟨ω', x, hc, rfl⟩
    have := hno ω' x hc
    rwa [Matrix.mulVec_mulVec] at *
  set K := Submodule.comap (Matrix.mulVecLin (ω' * ι)) R
  have hK : K = ⊥ ∨ K = ⊤ := w942729 K fun x y hy => by
    show (ω' * ι) *ᵥ (ad L ℚ x *ᵥ y) ∈ R
    rw [← w731930 ω' hc' x y]; exact w192961 x _ hy
  have K0 : K = ⊥ := hK.resolve_right fun ht => hx₀ (show x₀ ∈ K by rw [ht]; trivial)
  have w047994 : P (e₀ + 1) := by
    refine ⟨Fin.snoc ω ω', fun a => Fin.lastCases (by simpa using hc') (fun i => by simpa using hω i) a, ?_⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v w573381
    rw [w945639, Fin.sum_univ_castSucc] at w573381
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at w573381
    have hl : v (Fin.last e₀) ∈ K := by
      show (ω' * ι) *ᵥ v (Fin.last e₀) ∈ R
      have : (ω' * ι) *ᵥ v (Fin.last e₀) = w895375 ι ω (fun a : Fin e₀ => -v a.castSucc) := by
        rw [w945639]
        simp only [Matrix.mulVec_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right w573381
      rw [this]; exact LinearMap.mem_range_self _ _
    rw [K0, Submodule.mem_bot] at hl
    rw [hl, Matrix.mulVec_zero, add_zero] at w573381
    have hc0 : (fun a : Fin e₀ => v a.castSucc) = 0 := hi (by rw [map_zero, w945639]; exact w573381)
    funext a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · exact hl
    · exact congrFun hc0 i
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e₀) (bound _ w047994) w047994

theorem w398200 {n n₁ e : ℕ} (W : Fin e → Matrix (Fin n₁) (Fin n) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ a, A₁ * W a = W a * A) :
    A₁ * Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) =
      Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) * Matrix.blockDiagonal (fun _ => A) := by
  classical
  ext r ⟨i, a⟩
  refine (congrFun (congrFun (hA a) r) i).trans (Eq.trans ?_ (Matrix.mul_apply (M := Matrix.of fun r (t : Fin n × Fin e) => W t.2 r t.1)).symm)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem w773440 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (w895375 ι ω)) : e * n = n₁ := by
  have w389279 := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (w895375 ι ω) hb)
  rw [Module.finrank_pi_fintype] at w389279
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at w389279
  exact w389279

theorem w985209 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (w895375 ι ω)) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ a, A₁ * (ω a * ι).map (Rat.castHom ℂ) = (ω a * ι).map (Rat.castHom ℂ) * A) : A₁.det = A.det ^ e := by
  classical
  let W : Fin e → Matrix (Fin n₁) (Fin n) ℂ := fun a => (ω a * ι).map (Rat.castHom ℂ)
  let w299855 : Matrix (Fin n₁) (Fin n × Fin e) ℚ := Matrix.of fun r t => (ω t.2 * ι) r t.1
  have hP : ∀ w, w299855 *ᵥ w = w895375 ι ω (fun a i => w (i, a)) := by
    intro w; ext r
    rw [w945639, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, w299855, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have card : Fintype.card (Fin n × Fin e) = Fintype.card (Fin n₁) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact w773440 ι ω hb
  let σ : Fin n × Fin e ≃ Fin n₁ := Fintype.equivOfCardEq card
  let Q : Matrix (Fin n₁) (Fin n₁) ℚ := w299855.submatrix id σ.symm
  have w529005 : Function.Injective Q.mulVec := by
    intro u v huv
    have hQ : ∀ u, Q *ᵥ u = w299855 *ᵥ (u ∘ σ) := by
      intro u; ext r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply, id, Function.comp]
      rw [← Equiv.sum_comp σ]
      simp only [Equiv.symm_apply_apply]
    rw [hQ, hQ, hP, hP] at huv
    have := hb.1 huv
    funext s
    have := congrFun (congrFun this (σ.symm s).2) (σ.symm s).1
    simpa using this
  have w926911 : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 w529005)
  let w719490 : Matrix (Fin n₁) (Fin n × Fin e) ℂ := Matrix.of fun r t => W t.2 r t.1
  let w912355 : Matrix (Fin n × Fin e) (Fin n × Fin e) ℂ := Matrix.blockDiagonal fun _ => A
  have key : A₁ * w719490 = w719490 * w912355 := w398200 W A₁ A hA
  have w894379 : w719490.submatrix id σ.symm = Q.map (Rat.castHom ℂ) := by
    ext r s; simp [w719490, W, Q, w299855]
  have w475049 : A₁ * w719490.submatrix id σ.symm = w719490.submatrix id σ.symm * w912355.submatrix σ.symm σ.symm := by
    calc A₁ * w719490.submatrix id σ.symm = (A₁ * w719490).submatrix id σ.symm := by
          rw [Matrix.submatrix_mul A₁ w719490 id id σ.symm Function.bijective_id, Matrix.submatrix_id_id]
      _ = (w719490 * w912355).submatrix id σ.symm := by rw [key]
      _ = _ := Matrix.submatrix_mul w719490 w912355 id σ.symm σ.symm σ.symm.bijective
  have w760520 : (w719490.submatrix id σ.symm).det ≠ 0 := by
    have hd := RingHom.map_det (Rat.castHom ℂ) Q
    rw [RingHom.mapMatrix_apply] at hd
    rw [w894379, ← hd]
    exact (w926911.map (Rat.castHom ℂ)).ne_zero
  have := congrArg Matrix.det w475049
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_comm] at this
  exact mul_left_cancel₀ w760520 this

theorem w965627 {m : ℕ} (L : w148367 m) (ω : Matrix (Fin m) (Fin m) ℚ) (hc : ∀ z, ω * ad L ℚ z = ad L ℚ z * ω)
    (W : w295602 m ℂ) : ω.map (Rat.castHom ℂ) * ad L ℂ W = ad L ℂ W * ω.map (Rat.castHom ℂ) := by
  have base : ∀ i, ω.map (Rat.castHom ℂ) * ad L ℂ (Pi.single i 1) = ad L ℂ (Pi.single i 1) * ω.map (Rat.castHom ℂ) := by
    intro i
    have e := congrArg (fun A => A.map (Rat.castHom ℂ)) (hc (Pi.single i 1))
    simp only [Matrix.map_mul, w205878] at e
    have s1 : (fun j => (Rat.castHom ℂ) ((Pi.single i (1 : ℚ) : w295602 m ℚ) j)) = (Pi.single i 1 : w295602 m ℂ) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    rw [s1] at e
    exact e
  rw [w058646 L W, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, base]

def w444742 : Prop := ∀ D₁ : w063846, v699051 D₁ → ∀ β ∈ D₁.w499190 3, ∀ ω : w427199 D₁.n ℚ,
  (∀ z, ω * ad D₁.L ℚ z = ad D₁.L ℚ z * ω) → w277309 β.1 * ω = ω * w277309 β.1

theorem w819114 (hc : Lie.w725101) (coe : Lie.w264051) (w221963 : w444742) : w479082 := by
  intro D D₁ ι N X w563522 w293772 hB hy
  obtain ⟨-, hr, h, hX, -, sp⟩ := hB
  have inj := w827652 ι hr
  have hinj := w163718 hc coe D₁
  have pos : ∀ E : w063846, v699051 E → 0 < E.n := by
    intro E w392112
    by_contra h0
    apply w392112.1
    funext i
    exact absurd i.2 (by omega)
  obtain ⟨e, ω, hω, hb⟩ := w953308 D.L D₁.L ι (pos D w563522) h w563522.2 sp
  have hcard := w773440 ι ω hb
  have n0 := pos D w563522
  have n1 := pos D₁ w293772
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← hcard]; exact Nat.le_mul_of_pos_right e n0
  intro β γ hβ hγ eβ y w793224
  have w971392 : β.1.map (Int.cast : ℤ → ℂ) * w346477 ι = w346477 ι * γ.1.map (Int.cast : ℤ → ℂ) := by
    have e' : (ι * w277309 γ.1).map (Rat.castHom ℂ) = (w277309 β.1 * ι).map (Rat.castHom ℂ) := by rw [eβ]
    rw [Matrix.map_mul, Matrix.map_mul] at e'
    have w617143 : (w277309 γ.1).map (Rat.castHom ℂ) = γ.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [w692049.w277309]
    have w020316 : (w277309 β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [w692049.w277309]
    rw [w617143, w020316] at e'
    exact e'.symm
  unfold w063846.w825404
  rw [w271086 h inj hX hy hinj w793224, hy]
  apply w985209 ι ω hb
  intro a
  set A₁ := D₁.v132842 (w039537 ι D.y₀) * β.1.map (Int.cast : ℤ → ℂ) * D₁.e2 (w346477 ι *ᵥ D.co D.y₀ y) * D₁.v132842 (w039537 ι D.y₀) +
    (1 - D₁.v132842 (w039537 ι D.y₀))
  have w364621 : ∀ W : w295602 D₁.n ℂ, Commute ((ω a).map (Rat.castHom ℂ)) (ad D₁.L ℂ W) := fun W => w965627 D₁.L (ω a) (hω a) W
  have w619158 : ∀ w, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.v132842 w) := by
    intro w; unfold w063846.v132842 w063846.w046811
    exact (((w364621 _).smul_right I).add_right ((w364621 _).pow_right 2)).smul_right _ |>.neg_right
  have w737882 : ∀ W, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.e2 W) := by
    intro W; unfold w063846.e2
    exact ((Commute.one_right _).add_right (w364621 W)).add_right (((w364621 W).pow_right 2).smul_right _)
  have cβ : Commute ((ω a).map (Rat.castHom ℂ)) (β.1.map (Int.cast : ℤ → ℂ)) := by
    have e1 := congrArg (fun A => A.map (Rat.castHom ℂ)) (w221963 D₁ w293772 β hβ (ω a) (hω a))
    simp only [Matrix.map_mul] at e1
    have w020316 : (w277309 β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [w692049.w277309]
    rw [w020316] at e1
    exact e1.symm
  have w929975 : Commute ((ω a).map (Rat.castHom ℂ)) A₁ :=
    ((((w619158 _).mul_right cβ).mul_right (w737882 _)).mul_right (w619158 _)).add_right ((Commute.one_right _).sub_right (w619158 _))
  have hj := w788516 h (β.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) w971392 D.y₀ (D.co D.y₀ y)
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← w929975.eq, Matrix.mul_assoc, hj]
  exact (Matrix.mul_assoc _ _ _).symm

end w581521.w209888
