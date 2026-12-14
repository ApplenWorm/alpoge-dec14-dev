module

public import P.M31343

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

structure w722610 where
  J : w473935 v642603
  Δ : ℕ → w473935 v642603
  M : w322504.{0} ℚ
  F : w142571 v642603 → M.F
  model : w887255 w142571.v818032 J Δ
  rep : v208099 w142571.v818032 J M F
  gen : ∀ (ι : Type) [Fintype ι], M.w056596 (w437487 w142571.v818032 F) ι = Set.univ
  prod : w313321 w142571.v818032 F
  add : ∀ I I' (x x' : w142571 v642603), x.w892331 I → x'.w892331 I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : w142571 v642603), x.w892331 I → F (x.lift ϱ I) = (ϱ • F (w142571.F (w253013 I))) ⊞₂ F x
  w453896 : ∀ (ϱ : ℝ≥0) I (x x' : w142571 v642603), x.w892331 I → x'.w892331 I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def w915910.v892800 (m : w915910 v642603) (J : w473935 v642603) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ) (I : Finset v642603),
    s.v225906 w142571.v818032 → s.w662836 I →
      Tendsto (fun ϱ : ℝ => w445076 m.F (s.w809305 (w142571.lift ϱ I))) atTop (𝓝 (J s))

end w357961
