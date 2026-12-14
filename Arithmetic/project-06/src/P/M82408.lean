import P.M84160

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.E.w497490
open w322504

namespace w095010
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w775705 (w716620 : w754619) (w793623 : w300378) (w588247 : w649467) (S : w342987 dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : v973332 dep → ℕ} (ht : S.v893965 t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (w646443 S.p) (w461399 S.p dep (w646443 S.p) S.P.N)} (pair : w496447 S Z b) :
    (S.X.v129527 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      w919496.v560712 (S.w626286 t Z) (S.v804134 t b) ≤ max (w002476 (o097893 dep) C₀) (w155441 (o097893 dep) C₀) * S.P.ε * S.X.w702372 S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.w298902⟩,
      (w716620 dep C₀ S hS t ht y T Y θ hT hY).trans (w390677 S (le_max_left _ _))⟩
  · exact w972060 w793623 w588247 dep C₀ S hS t ht Z b pair

end w095010

theorem w615574 : w537809 := by
  intro w467954 w716620 w793623 w588247 w153129 w324757 ι _ _ dep S hS α Z b x y hx hy
  have hD : w981723 (o097893 dep) = 6 * max (max (max (w002476 (o097893 dep) (v130047 (o097893 dep))) (w155441 (o097893 dep) (v130047 (o097893 dep))))
      (w353513 (o097893 dep) (v130047 (o097893 dep)))) (w491053 (o097893 dep) (v130047 (o097893 dep))) := rfl
  show _ ≤ w981723 (o097893 dep) * (w756867 x + w756867 y) * S.P.ε * S.X.w702372 S.P
  rw [hD]
  set C := max (max (max (w002476 (o097893 dep) (v130047 (o097893 dep))) (w155441 (o097893 dep) (v130047 (o097893 dep))))
      (w353513 (o097893 dep) (v130047 (o097893 dep)))) (w491053 (o097893 dep) (v130047 (o097893 dep)))
  obtain ⟨t, ht⟩ := w467954 dep S hS
  have w223371 : ∀ a, w496447 S (Z a) (b a) → (S.X.v129527 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      w919496.v560712 (S.w626286 t (Z a)) (S.v804134 t (b a)) ≤ C * S.P.ε * S.X.w702372 S.P := fun a pa =>
    have w305471 := w095010.w775705 w716620 w793623 w588247 S hS ht pa
    ⟨w305471.1, w305471.2.trans (w390677 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have w741925 : ∀ Z', S.X.v129527 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |w553964 (S.w626286 t Z') - (w553964 Z' - w553964 (S.X.v129527 S.P))| ≤ C * S.P.ε * S.X.w702372 S.P := fun Z' low high =>
    (w153129 dep _ S hS t ht Z' low high).trans (w390677 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (w324757 dep _ S hS t ht).trans (w390677 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.w702372 S.P)
  have w395860 := w110972 (f := S.w626286 t) (b := fun a => S.v804134 t (b a)) (fun Z _ => S.w940497 t Z) w741925
    (hx.mono fun a => w223371 a) (hy.mono fun a => w223371 a)
  have w877941 := w920351 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.w702372 S.P := (abs_nonneg _).trans w877941
  have size : (1 : ℝ) ≤ w756867 x + w756867 y := by exact_mod_cast (w548518 x).trans (Nat.le_add_right ..)
  rw [S.w176825] at w395860
  calc _ ≤ _ := abs_sub_le _ (w850890 (x.eval b) (y.eval b) * w553964 (S.v382616 t)) _
    _ ≤ 5 * (w756867 x + w756867 y) * (C * S.P.ε * S.X.w702372 S.P) + (w756867 x + w756867 y) * (C * S.P.ε * S.X.w702372 S.P) :=
      add_le_add w395860 (w877941.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end w439130.w906888
