import P.M33352
import P.M81211

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

namespace w276381

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem w412098 (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section w762476
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem w762476 {Q : v129527 K (w049505 r m)} (ω : v574918 r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.v604374}) A)
    (h2 : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.w277002}) A)
    (h3 : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.v599770}) B)
    (h4 : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.v641011}) B)
    (h5 : Q ∈ w271546 p (w049505 r m) K (w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ)) 0) :
    Q ∈ w271546 p (w049505 r m) K ω (ω v574918.v604374 * A + ω v574918.w277002 * A + ω v574918.v599770 * B + ω v574918.v641011 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω v574918.v604374 * w502878 {v574918.v604374} x + ω v574918.w277002 * w502878 {v574918.w277002} x + ω v574918.v599770 * w502878
      {v574918.v599770} x +
      ω v574918.v641011 * w502878 {v574918.v641011} x + (∑ y, ω y) * w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω v574918.v604374) (w270500.w014659 {v574918.v604374} x)
    have w570428 := mul_nonneg (hω v574918.w277002) (w270500.w014659 {v574918.w277002} x)
    have w074350 := mul_nonneg (hω v574918.v599770) (w270500.w014659 {v574918.v599770} x)
    have w809400 := mul_nonneg (hω v574918.v641011) (w270500.w014659 {v574918.v641011} x)
    have w888237 := mul_nonneg hS (w270500.w014659 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) x)
    by_cases hx : x ∈ ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011} : Finset (v574918 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : w502878 {v574918.v604374} (v574918.v604374 : v574918 r) = 1 := by simp [w502878]
        rw [this] at n1 ⊢; linarith
      · have : w502878 {v574918.w277002} (v574918.w277002 : v574918 r) = 1 := by simp [w502878]
        rw [this] at w570428 ⊢; linarith
      · have : w502878 {v574918.v599770} (v574918.v599770 : v574918 r) = 1 := by simp [w502878]
        rw [this] at w074350 ⊢; linarith
      · have : w502878 {v574918.v641011} (v574918.v641011 : v574918 r) = 1 := by simp [w502878]
        rw [this] at w809400 ⊢; linarith
    · have : w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) x = 1 := by
        show (if x ∈ ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ : Finset (v574918 r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at w888237 ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine w606670.2 fun a ha => ?_
  have e : v957260 p (fun x => ω v574918.v604374 * w502878 {v574918.v604374} x + ω v574918.w277002 * w502878 {v574918.w277002} x + ω v574918.v599770 * w502878
      {v574918.v599770} x +
      ω v574918.v641011 * w502878 {v574918.v641011} x + (∑ y, ω y) * w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) x) a =
      ω v574918.v604374 * v957260 p (w502878 {v574918.v604374}) a + ω v574918.w277002 * v957260 p (w502878 {v574918.w277002}) a + ω v574918.v599770 * v957260 p
          (w502878 {v574918.v599770}) a +
      ω v574918.v641011 * v957260 p (w502878 {v574918.v641011}) a + (∑ y, ω y) * v957260 p
          (w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ)) a := by
    simp only [w412098, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w456038 := mul_le_mul_of_nonneg_left (w606670.1 h1 a ha) (hω v574918.v604374)
  have w475049 := mul_le_mul_of_nonneg_left (w606670.1 h2 a ha) (hω v574918.w277002)
  have w303567 := mul_le_mul_of_nonneg_left (w606670.1 h3 a ha) (hω v574918.v599770)
  have w824431 := mul_le_mul_of_nonneg_left (w606670.1 h4 a ha) (hω v574918.v641011)
  have w353047 := mul_le_mul_of_nonneg_left (w606670.1 h5 a ha) hS
  have := w946431 (p := p) hle a
  rw [e] at this
  linarith

end w762476

end w276381

end w439130.A
