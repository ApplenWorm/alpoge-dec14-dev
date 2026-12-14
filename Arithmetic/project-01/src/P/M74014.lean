import Mathlib

set_option autoImplicit false
noncomputable section
namespace w872523.P.w704041
open Matrix
open scoped ComplexOrder

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem v588094 {G R M : Type} [Group G] [CommRing R] [Monoid M] [Finite M] (ρ : G →* Matrix κ κ R) (χ : G →* R)
    (π : G →* M) (E : Matrix κ κ ℤ) (P : Matrix κ κ ℤ → Prop) (add : ∀ a b, P a → P b → P (a + b))
    (h1 : ∀ s, ∃ D, P D ∧ (ρ s)ᵀ * D.map (Int.cast : ℤ → R) * ρ s = χ s • E.map (Int.cast : ℤ → R))
    (h2 : ∀ s, π s = 1 → (ρ s)ᵀ * E.map (Int.cast : ℤ → R) * ρ s = χ s • E.map (Int.cast : ℤ → R)) :
    ∃ D, P D ∧ ∀ s, (ρ s)ᵀ * D.map (Int.cast : ℤ → R) * ρ s = χ s • D.map (Int.cast : ℤ → R) := by
  classical
  choose D hP hD using h1
  have comp : ∀ a b (X : Matrix κ κ R), (ρ (a * b))ᵀ * X * ρ (a * b) = (ρ b)ᵀ * ((ρ a)ᵀ * X * ρ a) * ρ b :=
    fun a b X => by simp only [map_mul, transpose_mul, Matrix.mul_assoc]
  have can : ∀ s (X Y : Matrix κ κ R), (ρ s)ᵀ * X * ρ s = (ρ s)ᵀ * Y * ρ s → X = Y := fun s X Y h => by
    have u : IsUnit (ρ s) := (Group.isUnit s).map ρ
    exact ((isUnit_transpose _).2 u).mul_left_cancel (u.mul_right_cancel h)
  let f := π.toHomUnits.rangeRestrict
  have w020667 : Function.Surjective f := π.toHomUnits.rangeRestrict_surjective
  have key : ∀ t s s', f s' = f t * f s →
      (ρ t)ᵀ * (D s').map (Int.cast : ℤ → R) * ρ t = χ t • (D s).map (Int.cast : ℤ → R) := fun t s s' h => by
    have o : f (s'⁻¹ * (t * s)) = 1 := by rw [map_mul, map_mul, map_inv, h, inv_mul_cancel]
    have o' : π (s'⁻¹ * (t * s)) = 1 := congrArg (fun x => ((x.1 : Mˣ) : M)) o
    have e : t * s = s' * (s'⁻¹ * (t * s)) := (mul_inv_cancel_left _ _).symm
    apply can s
    rw [← comp, e, comp, hD, Matrix.mul_smul, Matrix.smul_mul, h2 _ o', smul_smul, ← map_mul, ← e,
      Matrix.mul_smul, Matrix.smul_mul, hD, smul_smul, map_mul]
  let _ : Fintype π.toHomUnits.range := Fintype.ofFinite _
  refine ⟨∑ c, D (Function.surjInv w020667 c), Finset.sum_induction_nonempty _ P add Finset.univ_nonempty
    fun c _ => hP _, fun t => ?_⟩
  have w942729 : (∑ c, D (Function.surjInv w020667 c)).map (Int.cast : ℤ → R) =
      ∑ c, (D (Function.surjInv w020667 c)).map (Int.cast : ℤ → R) := map_sum (Int.castRingHom R).mapMatrix _ _
  rw [w942729, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft (f t))]
  exact Finset.sum_congr rfl fun c _ => key _ _ _ (by
    rw [Function.surjInv_eq w020667, Function.surjInv_eq w020667]; rfl)

variable {g : ℕ} {P : Matrix (Fin g) κ ℂ} {j : Matrix κ κ ℝ}

theorem v728589 (hp : P * j.map ((↑) : ℝ → ℂ) = Complex.I • P)
    (inj : Function.Injective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)) : j * j = -1 := by
  have k : ∀ x : κ → ℝ, (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • P *ᵥ fun i => (x i : ℂ) := fun x => by
    rw [← smul_mulVec, ← hp, ← mulVec_mulVec]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct])
  refine ext_of_mulVec_single fun a => ?_
  rw [← mulVec_mulVec, neg_mulVec, one_mulVec]
  apply inj
  show _ = P *ᵥ _
  beta_reduce
  rw [k, k, smul_smul, Complex.I_mul_I, neg_one_smul, ← mulVec_neg]
  exact congrArg _ (funext fun i => by simp)

theorem v489398 {H : Matrix (Fin g) (Fin g) ℂ} (hH : H.PosDef) (hp : P * j.map ((↑) : ℝ → ℂ) = Complex.I • P)
    (inj : Function.Injective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ))
    (int : ∀ a b, ∃ n : ℤ, (star (P *ᵥ Pi.single b 1) ⬝ᵥ H *ᵥ (P *ᵥ Pi.single a 1)).im = n) :
    ∃ E : Matrix κ κ ℤ, Eᵀ = -E ∧ (jᵀ * E.map (Int.cast : ℤ → ℝ)).PosDef := by
  have hM : (Pᴴ * H * P).IsHermitian := isHermitian_conjTranspose_mul_mul P hH.1
  have val : ∀ x y : κ → ℂ, star (P *ᵥ y) ⬝ᵥ H *ᵥ (P *ᵥ x) = star y ⬝ᵥ (Pᴴ * H * P) *ᵥ x := fun x y => by
    rw [star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star y)]
  have w286255 : Pᴴ * H * P * j.map ((↑) : ℝ → ℂ) = Complex.I • (Pᴴ * H * P) := by
    rw [Matrix.mul_assoc, hp, Matrix.mul_smul]
  have pos : ∀ x : κ → ℝ, x ≠ 0 → 0 < star (fun i => (x i : ℂ)) ⬝ᵥ (Pᴴ * H * P) *ᵥ fun i => (x i : ℂ) := fun x hx => by
    rw [← val]
    refine hH.dotProduct_mulVec_pos fun z => hx (inj ?_)
    refine z.trans ?_
    show _ = P *ᵥ _
    rw [show (fun i => (((0 : κ → ℝ) i : ℝ) : ℂ)) = 0 from funext fun i => by simp, mulVec_zero]
  simp only [val] at int
  generalize Pᴴ * H * P = M at hM w286255 pos int
  choose E hE using int
  have w745764 : ∀ a b, (M b a).im = E a b := fun a b => by
    rw [← hE]
    simp [mulVec_single_one, Pi.star_single]
  have w391106 : ∀ a b, M a b = starRingEnd ℂ (M b a) := fun a b => (hM.apply a b).symm
  have re : ∀ a b, (jᵀ * (of E).map (Int.cast : ℤ → ℝ)) a b = (M b a).re := fun a b => by
    have := congrArg Complex.im (congrFun₂ w286255 b a)
    simp only [mul_apply, map_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add, Matrix.smul_apply, smul_eq_mul, Complex.I_re, Complex.I_im, zero_mul, one_mul, w745764] at this
    rw [← this, mul_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  refine ⟨of E, ext fun a b => Int.cast_injective (α := ℝ) ?_, PosDef.of_dotProduct_mulVec_pos (ext fun a b => ?_)
    fun x hx => ?_⟩
  · show (E b a : ℝ) = ((-E a b : ℤ) : ℝ)
    rw [Int.cast_neg, ← w745764, ← w745764, w391106 a b, Complex.conj_im]
  · rw [conjTranspose_apply, star_trivial, re, re, w391106 a b, Complex.conj_re]
  · refine (Complex.pos_iff.1 (pos x hx)).1.trans_eq ?_
    simp only [dotProduct, mulVec, re, Complex.re_sum, Finset.mul_sum, star_trivial, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp
    ring

theorem w555095 {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (s : F → F) (c : ∀ N : ℕ+, ZMod N)
    (h : ∀ (N : ℕ+) (ζ : F), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ (c N).val) (N N' : ℕ+) (d : (N : ℕ) ∣ N') :
    ZMod.castHom d (ZMod N) (c N') = c N := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F N
  have e := (h N' ζ ((hζ.pow_eq_one_iff_dvd _).2 d)).symm.trans (h N ζ hζ.pow_eq_one)
  rw [(hζ.isOfFinOrder N.ne_zero).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val, ZMod.natCast_val] at e
  exact e

end w872523.P.w704041
