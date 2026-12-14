import P.M06657

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w296983
open Complex Metric Filter Topology Function Set
variable {a R : ℕ} {f : V a → ℂ} {x : ℂ} {B : ℝ} {y : V a} {j : Fin a}
  (d : DifferentiableOn ℂ f (w544874 900 a)) (h : ∀ y ∈ w544874 900 a, ‖f y‖ * ∏ j, ‖y j‖ ^ R ≤ B)
include d h

theorem v500975 (j : Fin a) (k : ℤ) : IsClosed {y : w544874 900 a | w488775 fun t => f (update y.1 j t) * t ^ k} := by
  have e : {y : w544874 900 a | w488775 fun t => f (update y.1 j t) * t ^ k} =
      ⋂ t ∈ D, {y : w544874 900 a | ‖(∏ i ∈ {j}ᶜ, y.1 i ^ R) * (f (update y.1 j t) * t ^ k)‖ ≤ B * 850 ^ (k - R)} := by
    refine Set.ext fun y => ⟨fun b => mem_iInter₂.2 fun t i => w163896 d y.2 b _ (fun t i e => ?_) i, fun b =>
      w415405 (j := j) (R := R) (B := B * 850 ^ (k - R)) y.2 fun t i => (mem_iInter₂.1 b t i :)⟩
    rw [show t ^ k = t ^ R * t ^ (k - R) by rw [← zpow_natCast, ← zpow_add₀ (w457948 i).1, add_sub_cancel], ← mul_assoc (f _), ← mul_assoc,
      norm_mul, norm_zpow, e]
    exact mul_le_mul_of_nonneg_right (v233583 h y.2 j i) (by positivity)
  rw [e]
  exact isClosed_biInter fun t i => isClosed_le (.norm (.mul (continuous_finset_prod _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).pow R) (.mul (d.continuousOn.comp_continuous
    (continuous_subtype_val.update j continuous_const) fun y => w215508 y.2 j (w457948 i)) continuous_const))) continuous_const
theorem w421570 (z : ∀ y ∈ w544874 900 a, f y ≠ 0) (h' : ∀ y ∈ w544874 900 a, ‖(f y)⁻¹‖ * ∏ j, ‖y j‖ ^ R ≤ B) (j : Fin a) : ∃ k : ℤ, |k| ≤ R ∧
    ∀ y ∈ w544874 900 a, (w488775 fun t => f (update y j t) * t ^ (-k)) ∧ w488775 fun t => (f (update y j t))⁻¹ * t ^ (- -k) := by
  let S := fun k : ℤ => {y : w544874 900 a | (w488775 fun t => f (update y.1 j t) * t ^ (-k)) ∧ w488775 fun t => (f (update y.1 j t))⁻¹ * t ^ (- -k)}
  have z' := fun (y : w544874 900 a) t (i : t ∈ D) => z _ (w215508 y.2 j (w457948 i))
  have o : ∀ y, ∃ k ∈ Icc (-R : ℤ) (-R + (R + R : ℕ)), y ∈ S k := fun y => v121985 (w367446 d y.2 j w582664) (z' y) (R + R) (-R)
    (by simpa using w415405 (g := fun t => f (update y.1 j t) * t ^ R) y.2 fun t => v233583 h y.2 j)
    (by simpa using w415405 (g := fun t => (f (update y.1 j t))⁻¹ * t ^ R) y.2 fun t => v233583 (f := fun y => (f y)⁻¹) h' y.2 j)
  have c : ∀ k, IsClosed (S k) := fun k => (v500975 d h j (-k)).inter (v500975 (f := fun y => (f y)⁻¹) (d.inv z) h' j (- -k))
  obtain ⟨k, l, b⟩ := o ⟨1, fun _ => by simp⟩
  have e : (S k)ᶜ = ⋃ i ∈ Icc (-R : ℤ) (-R + (R + R : ℕ)) \ {k}, S i := Set.ext fun y => ⟨fun n =>
    let ⟨i, m, e⟩ := o y
    mem_iUnion₂.2 ⟨i, ⟨m, fun c => n ((congrArg S c).le e)⟩, e⟩, fun i n =>
    let ⟨_, m, e⟩ := mem_iUnion₂.1 i
    m.2 ((w424345 (z' y) e.1 n.2).antisymm (w424345 (z' y) n.1 e.2))⟩
  have u : S k = univ := IsClopen.eq_univ ⟨c k, isClosed_compl_iff.1 (by
    rw [e]; exact Finite.isClosed_biUnion ((finite_Icc _ _).subset fun _ m => m.1) fun i _ => c i)⟩ ⟨_, b⟩
  exact ⟨k, abs_le.2 ⟨l.1, by simpa using l.2⟩, fun y m => (u.ge (mem_univ ⟨y, m⟩) :)⟩
end w399838.v999912.w296983
