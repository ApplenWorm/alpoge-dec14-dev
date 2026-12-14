module

public import P.M80787

@[expose] public section

open Matrix
noncomputable section
namespace w357961
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w063783 (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  obtain ⟨g, hg⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have h₁ := congrArg Subtype.val (LinearMap.congr_fun hg (t.mulVecLin.rangeRestrict x))
  have h₂ := LinearMap.congr_fun hg' (t.mulVecLin.rangeRestrict x)
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg t.mulVecLin h₂).trans h₁

theorem w528022 [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨b, hb⟩ := w063783 t
  have h₀ : t * (1 - b * t) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb, sub_self]
  choose a ha using fun j => h (fun i => (1 - b * t : Matrix κ κ K) i j) (funext fun m => congrFun₂ h₀ m j)
  refine ⟨Matrix.of fun i j => a j i, b, eq_sub_iff_add_eq.1 ?_⟩
  ext i j
  exact congrFun (ha j) i

namespace v747052.Sub
variable {M : v747052.{u} K}

theorem w830202 {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : v663963 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := w528022 h
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : v089970 M.W t x = 0 := hx
    have := v834731 (R := K) x
    rw [← hab, w228837, w963817, w963817, hx', map_zero, add_zero] at this
    exact ⟨_, trivial, this⟩
  · rintro _ ⟨y, -, rfl⟩
    change v089970 M.W t (v089970 M.W s y) = 0
    rw [w240270, h₀, w237600]

theorem v360476 {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) : v663963 t (⊥ : M.Sub μ) = ⊥ := by
  rw [w830202 (s := (0 : Matrix κ Unit K)) (Matrix.mul_zero t) fun x hx => ⟨0, by simp [h x hx]⟩,
    w679744]

theorem v012573 {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) : map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← w830202 (t := (0 : Matrix Unit κ K)) (Matrix.zero_mul s) fun x _ => h x, v306500]

end v747052.Sub
end w357961
