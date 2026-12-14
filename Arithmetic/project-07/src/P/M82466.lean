module

public import P.M57330
import P.M15565
import P.M50206

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w775528
theorem w271431 (S : Set (w775528 Λ M)) : ∃ b, IsLUB S b := w191166.v482028 S
instance : SupSet (w775528 Λ M) := ⟨fun S => (w271431 S).choose⟩
instance : CompleteLattice (w775528 Λ M) := completeLatticeOfSup _ fun S => (w271431 S).choose_spec
theorem w898197 (x y : w775528 Λ M) : v857391 (x ⊔ y) + v857391 (x ⊓ y) = v857391 x + v857391 y :=
  w191166.w898197 isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem w755407 : StrictMono (v857391 : w775528 Λ M → ℝ) := w191166.w755407
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem w599192 (a : ℕ → w775528 Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => v857391 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => v857391 (a n)) atTop (𝓝 (v857391 b)) := w191166.w599192 a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem w625916 (a : ℕ → w775528 Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => v857391 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => v857391 (a n)) atTop (𝓝 (v857391 b)) := w191166.w625916 a h
private theorem w325767 (s : OnePoint K) : (⊥ : w775528 Λ M).1 s = ⊥ :=
  le_bot_iff.1 ((bot_le : (⊥ : w775528 Λ M) ≤ ⟨_, w191166.w093953 ⊥⟩) s)
theorem w725224 : v857391 (⊥ : w775528 Λ M) = 0 := by rw [v857391, w325767, w322504.w629957]
instance : w694147 (w775528 Λ M) where
  val := v857391
  w391512 := w898197
  strict := w755407
  up := w599192
  down := w625916
  val_bot := w725224

theorem w415611 (s : OnePoint K) (x : w775528 Λ M) : val (x.1 s) = val x := w191166.w415611 x s
theorem w040380 (s : OnePoint K) : (⊤ : w775528 Λ M).1 s = ⊤ :=
  top_le_iff.1 (le_top (α := w775528 Λ M) (a := ⟨_, w191166.w093953 ⊤⟩) s)
theorem w402748 (s : OnePoint K) : (⊥ : w775528 Λ M).1 s = ⊥ := w325767 s
theorem w948958 : v296260 (w775528 Λ M) = M.v296260 := congrArg w322504.w553964 (w040380 OnePoint.infty)
def ev (s : OnePoint K) : w775528 Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem v691101 (x y : w775528 Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  w191166.w457514 (w191166.w998249 isGLB_pair)
theorem w898529 (x y : w775528 Λ M) (ε : ℝ) : w919496.v560712 x y ≤ ε ↔ ∀ s, w919496.v560712 (x.1 s) (y.1 s) ≤ ε := by
  refine ⟨fun h s => (w919496.w446086 (ev s).monotone (w415611 s) x y).trans h, fun h => ?_⟩
  simp only [w919496.w080976, w415611] at h ⊢
  exact le_of_tendsto' (((v691101 x y).const_mul 2).const_sub (val x + val y)) h
theorem w297597 (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : val (gen Λ f 𝔟 h) = 𝔟.v857391 := w191166.w782602 𝔟 f _
theorem w044243 (f : ℕ) {𝔟 w359321 : w657597 M} (h : 𝔟.w015542) (h' : w359321.w015542) :
    gen Λ f (𝔟.v467638 w359321) (h.v467638 h') = gen Λ f 𝔟 h ⊓ gen Λ f w359321 h' :=
  IsGLB.unique (w191166.w799898 (x := gen Λ f 𝔟 h) (y := gen Λ f w359321 h') (w191166.w013203 h h' f)) isGLB_pair
theorem w537346 (f : ℕ) {𝔟 w359321 : w657597 M} (h : 𝔟.w015542) (h' : w359321.w015542) :
    gen Λ f (𝔟.v769418 w359321) (h.v769418 h') = gen Λ f 𝔟 h ⊔ gen Λ f w359321 h' :=
  IsLUB.unique (w191166.w011238 (x := gen Λ f 𝔟 h) (y := gen Λ f w359321 h') (w191166.w217129 h h' f)) isLUB_pair
set_option linter.unusedSectionVars false in
theorem w927745 (f : ℕ) {𝔟 : w657597 M} (h : 𝔟.w015542) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.w101167 Λ).2.1.2 h) = gen Λ f 𝔟 h := Subtype.ext (w191166.w670664 𝔟 f)
set_option linter.unusedSectionVars false in
theorem w093953 (S : M.Sub Unit) : w738137 Λ fun _ => S := w191166.w093953 S
def w220534 (Λ : w143928 K) (S : M.Sub Unit) : w775528 Λ M := ⟨_, w093953 S⟩
theorem w932484 (S T : M.Sub Unit) : w220534 Λ (S ⊓ T) = w220534 Λ S ⊓ w220534 Λ T :=
  (w191166.w799898 (by simp [w220534, w919496.w445792])).unique isGLB_pair
theorem w092873 (S T : M.Sub Unit) : w220534 Λ (S ⊔ T) = w220534 Λ S ⊔ w220534 Λ T :=
  (w191166.w011238 (by simp [w220534, w919496.w445792])).unique isLUB_pair
theorem w070763 : w220534 Λ (⊤ : M.Sub Unit) = ⊤ := ext fun s => (w040380 s).symm
theorem w985357 : w220534 Λ (⊥ : M.Sub Unit) = ⊥ := ext fun s => (w402748 s).symm
def w871293 (Λ : w143928 K) (M : w322504.{0} K) : BoundedLatticeHom (M.Sub Unit) (w775528 Λ M) where
  toFun := w220534 Λ
  map_sup' := w092873
  map_inf' := w932484
  map_top' := w070763
  map_bot' := w985357

theorem w668788 {x y : w775528 Λ M} (h : Tendsto (fun s => w919496.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := w191166.w668788 h fun _ => le_rfl
theorem w278811 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : w775528 Λ M, ∀ᶠ s in cofinite, w919496.v560712 (c.1 s) (g s) ≤ ε) :
    ∃ c : w775528 Λ M, Tendsto (fun s => w919496.v560712 (c.1 s) (g s)) cofinite (𝓝 0) := w191166.w278811 h
theorem w575954 (x y : w775528 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    w919496.v560712 x (gen Λ f 𝔞 ha) ≤ ε ∧ w919496.v560712 y (gen Λ f 𝔟 hb) ≤ ε := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := w191166.w491642 x y hε
  exact ⟨f, 𝔞, 𝔟, ha.1, hb.1, (w898529 ..).2 ha.2, (w898529 ..).2 hb.2⟩

end w775528
end w904492
end w357961
