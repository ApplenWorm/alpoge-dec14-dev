module

public import P.M45441
public import P.M36161
public import P.M78089
public import P.M11322

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865

theorem w714051 : w157601 = 3 := by
  unfold w157601
  show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
  rw [w462433]
  norm_num [Nat.doubleFactorial]

theorem w278516 : (3 + 4 * √w157601) * Real.pi ≤ 2000 := by
  rw [w714051]
  have hs : √(3 : ℝ) ≤ 2 := by
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  nlinarith

variable {A : v746865} (d : v622112 A)

theorem w133768 : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  have := d.w780555 (v001272.triv A) (ι := Unit); rwa [d.w772610] at this

theorem w440243 : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  have := d.w000748 (v001272.triv A) (ι := Unit); rwa [d.w772610] at this

theorem w351084 (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.v189190 δ θ h).v311397 a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem w122758 {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 : δ * ((b - θ) / δ) ≤ δ * ⌈(b - θ) / δ⌉ :=
    mul_le_mul_of_nonneg_left (Int.le_ceil _) h.le
  have h2 : δ * (⌈(b - θ) / δ⌉ : ℝ) ≤ δ * ((b - θ) / δ + 1) :=
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le h.le
  rw [abs_le]; constructor <;> nlinarith

open Classical in
theorem w535598 {x : w142571 v642603} (hx : x.v818032) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.w152852 (((A.F x).v189190 δ θ h).v311397 a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [w351084]
    split_ifs with h1 h2
    · simp
    · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_Icc]
      right; right
      refine ⟨⌈(b - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
      · have : -(a : ℝ) - θ ≤ b - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
      · have : b - θ ≤ (a : ℝ) - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
    · simp
  · intro b
    rw [w351084]
    split_ifs
    · exact w819018 (w558743 A)
    · exact w819018 ⟨x, _, hx, rfl⟩
    · exact w819018 (w440099 A)

theorem w257084 {x : w142571 v642603} (hx : x.v818032) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).v189190 δ θ h).v311397 a).step b) ≤
      (3 + 4 * √w157601) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √w157601) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [w351084]
  split_ifs
  · rw [w133768]; linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.tow058570.w818045 hx] at hst
    have hσ : 0 ≤ x.norm := by rw [← (A.tow058570.w292090 hx).2]; exact dist_nonneg
    have := w696420 hσ h (w122758 θ b h)
    linarith
  · rw [w440243]; linarith

theorem w601343 {C : ℝ} (hC : (3 + 4 * √w157601) * Real.pi ≤ C) : d.w461594 C := by
  intro x δ θ h a hx
  have hfin := w535598 (A := A) hx θ h a
  refine ⟨hfin, ?_⟩
  have hσ : 0 ≤ x.norm := by rw [← (A.tow058570.w292090 hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  have hint := d.w788067 hfin
  have hb := (w042757 hs).const_mul (3 + 4 * √w157601)
  have hK : 0 ≤ 3 + 4 * √w157601 := by positivity
  have key : d.D (((A.F x).v189190 δ θ h).v311397 a) ≤ (3 + 4 * √w157601) * ((x.norm + δ) * Real.pi) := by
    rw [v622112.D, ← integral_neg, ← w080894 hs, ← integral_const_mul]
    exact integral_mono hint.neg hb fun b => w257084 d hx θ h a b
  rw [(A.tow058570.w292090 hx).2]
  have : (3 + 4 * √w157601) * Real.pi * (x.norm + δ) ≤ C * (x.norm + δ) :=
    mul_le_mul_of_nonneg_right hC hs.le
  nlinarith

end w883580.v602443
