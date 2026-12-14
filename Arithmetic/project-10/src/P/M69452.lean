module

public import P.M17294
public import P.M90956
import P.M23182
import P.M69934
import P.M24769
import P.M38654

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure v747052.v556251 {M : v747052.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.v663963 t ∈ 𝒲 ι
theorem v747052.w192405 {M : v747052.{u} R} (𝒰 : Set (M.Sub Unit)) : v747052.v556251 fun ι _ => {S | v747052.v968609 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem w322504.w615023 {M : w322504.{u} R} (𝒰 : Set (M.Sub Unit)) : v747052.v556251 fun ι _ => M.w056596 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.w056596 𝒰 ι ↔ ∃ B, (M.w831806 𝒰).app ι B = A :=
    (M.w192982 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, v747052.Hom.w696044 _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, v747052.Hom.w102243 _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, v747052.Hom.w107827 _ A B⟩
  · exact lift.2 ⟨_, v747052.Hom.w169061 _ t A⟩
  · exact lift.2 ⟨_, v747052.Hom.w884161 _ t A⟩

namespace v747052.v556251
variable {M : v747052.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : v747052.v556251 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem v361912 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    v747052.Sub.v361912 A ∈ 𝒲 (ι × J) := by
  rw [v747052.Sub.v288430]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def v922057 : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end v747052.v556251

namespace v747052.Sub
variable {M : v747052.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem w851346 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.w668941 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr v089462 (v205885.trans ?_)
  rw [w216599 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact v089462
open Classical in
theorem w988530 (S : M.Sub ι) (T : M.Sub κ) :
    T.w668941 S = (S.w668941 T).v663963 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  w998530 fun x => by
    refine Iff.trans ?_ v205885.symm
    rw [w216599 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact w851346.trans (and_comm.trans (w851346 (x := fun k => x k.swap)).symm)
open Classical in
theorem w644637 (S : M.Sub ι) (U : M.Sub Unit) :
    S.w668941 U = (S ⊓ U.pow ι).v663963 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  w998530 fun x => by
    refine Iff.trans ?_ v205885.symm
    rw [w216599 (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact w851346.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (v998217 (x := fun i => x (i, ()))).symm)

private theorem w940884 (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (v361912 fun i => V i ⊓ U) = v361912 V ⊓ U.pow (Unit × κ) :=
  w998530 fun x => by
    simp only [v695908, v089462, v998217, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end v747052.Sub

namespace w322504
variable {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem w423731 (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : w553964 (M := M) (X.v663963 t) = w553964 X := by
  have w069986 : (X.v663963 t).map t = X := v747052.Sub.w998530 fun y => by
    simp only [v747052.Sub.v501117, v747052.Sub.v205885, w216599 e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.v663963 t ⊓ v747052.Sub.v663963 t ⊥ = ⊥ := bot_unique fun x hx => v747052.Sub.v860310.2 <| by
    have := v747052.Sub.v860310.1 (v747052.Sub.v205885.1 hx.2)
    rw [w216599 e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [w361357 t, w069986, ker, w629957, add_zero]
open Classical in
private theorem w797497 (S : M.Sub ι) (T : M.Sub κ) : w553964 (M := M) (T.w668941 S) = w553964 (M := M) (S.w668941 T) := by
  rw [v747052.Sub.w988530]
  exact w423731 (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem w031769 (S : M.Sub ι) (U : M.Sub Unit) :
    w553964 (M := M) (S.w668941 U) = w553964 (M := M) (S ⊓ U.pow ι) := by
  rw [v747052.Sub.w644637]
  exact w423731 (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end w322504

def w322504.Indep (M : w322504.{u} R) (𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ w611393 κ,
    w322504.w553964 (M := M) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T

namespace w322504.Indep
variable {M : w322504.{u} R} {𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 w611393) : M.Indep w611393 𝒲 := fun T hT S hS => by
  rw [w797497, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393)
include h c c'
theorem w246876 {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w611393 Unit) :
    w322504.w553964 (M := M) (S ⊓ U.pow ι) = w322504.w553964 S * w322504.w553964 U := by
  rw [← w031769, h S hS U hU]
theorem w723771 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ w611393 Unit) : v747052.Sub.v814383 v (fun i => V i ⊓ U) = v747052.Sub.v814383 v V ⊓ U.pow ι := by
  rw [v747052.Sub.w579179, v747052.Sub.w579179, v747052.Sub.w940884]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.v361912 hV
  refine w481802 (le_inf (v747052.Sub.v146988 t inf_le_left)
    ((v747052.Sub.v146988 t inf_le_right).trans (v747052.Sub.w458927 t U))) ?_
  have h₁ := w361357 (M := M) t (v747052.Sub.v361912 V ⊓ U.pow _)
  rw [inf_right_comm, h.w246876 c c' hS hU, h.w246876 c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    w361357 t (v747052.Sub.v361912 V)] at h₁
  rw [h.w246876 c c' (c.map t _ hS) hU]
  linarith
private theorem w051143 : w304782 (L := M.Sub Unit) c.v922057 c'.v922057 :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [v747052.Sub.w972527, w230914] using h.w246876 c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.v296260 = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ w611393 Unit)
include hm hy hz
theorem w693026 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ w611393 Unit) :
    w560912.w663959 (y ⊞₂ z) (y' ⊞₂ z') = ((w560912.w663959 y y').prod (w560912.w663959 z z')).map fun p => p.1 + p.2 :=
  (h.w051143 c c').w693026 hy hz hy' hz'
theorem w274476 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ w611393 Unit)
    (h0 : y.v463997 = y'.v463997) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.w051143 c c').w274476 hy hz hy' hz' hm h0
end w322504.Indep

theorem w313321.v255836 {N : Type} [w855532 N] [DecidableEq N] {K : Type} [Field K] {M : w322504.{u} K}
    {Q : w142571 N → Prop} {F : w142571 N → M.F} (h : w313321 Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | v747052.v968609 (w127576 Q F I) ι S}) fun ι _ => {S | v747052.v968609 (w127576 Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end w357961
