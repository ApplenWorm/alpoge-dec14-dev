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
theorem v747052.w192405 {M : v747052.{u} R} (𝒰 : Set (M.Sub Unit)) :
    v747052.v556251 fun ι _ => {S | v747052.v968609 𝒰 ι S} :=
  ⟨fun ι _ => v747052.v968609.bot ι, fun _ a _ b => v747052.v968609.inf a b, fun _ a _ b => v747052.v968609.sup a b,
    fun t _ a => v747052.v968609.map t a, fun t _ b => v747052.v968609.comap t b⟩
theorem w322504.w615023 {M : w322504.{u} R} (𝒰 : Set (M.Sub Unit)) : v747052.v556251 fun ι _ => M.w056596 𝒰 ι := by
  have r : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.w056596 𝒰 ι ↔ ∃ B, (M.w831806 𝒰).app ι B = A :=
    (M.w192982 𝒰).symm
  refine ⟨fun ι _ => r.2 ⟨⊥, (M.w831806 𝒰).w696044⟩, fun _ a _ b => ?_, fun _ a _ b => ?_,
    fun t _ a => ?_, fun t _ b => ?_⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.w831806 𝒰).w102243 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.w831806 𝒰).w107827 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    exact r.2 ⟨_, (M.w831806 𝒰).w169061 t A⟩
  · obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.w831806 𝒰).w884161 t B⟩

namespace v747052.v556251
variable {M : v747052.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : v747052.v556251 𝒲)
include c
private theorem w290761 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
private theorem w332571 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}
    (h : ∀ j, A j ∈ 𝒲 ι) :
    v747052.Sub.v361912 A ∈ 𝒲 (ι × J) := by
  rw [v747052.Sub.v288430]
  exact Finset.inf_induction (p := (· ∈ 𝒲 (ι × J))) (w290761 c _) (fun _ a _ b => c.inf _ a _ b)
    fun j _ => c.comap _ _ (h j)
private def v922057 : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end v747052.v556251

namespace v747052.Sub
variable {M : v747052.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
open Classical in
private theorem w955644 {α β : Type} :
    (fun (p : β × α) (q : α × β) => if p = q.swap then (1 : R) else 0) = w996693 R Prod.swap :=
  funext fun p => funext fun q => by
    by_cases e : q = p.swap
    · subst e
      simp [w996693]
    · simp [w996693, e, show ¬p = q.swap from fun h => e (by rw [h, Prod.swap_swap])]
open Classical in
private theorem w018652 :
    (fun (i : ι) (p : ι × Unit) => if i = p.1 then (1 : R) else 0) = w996693 R fun i => (i, ()) :=
  funext fun i => funext fun p => by
    by_cases e : p = (i, ())
    · subst e
      simp [w996693]
    · simp [w996693, e, show ¬i = p.1 from fun h => e (Prod.ext h.symm rfl)]
private theorem w851346 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.w668941 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  have e : S.w668941 T = v361912 (fun _ : κ => S) ⊓ (v361912 fun _ : ι => T).v663963 (w996693 R Prod.swap) := by
    rw [w668941, w955644]
  exact (Iff.of_eq (congrArg (fun A : M.Sub (ι × κ) => x ∈ A.1) e)).trans
    (Submodule.mem_inf.trans (and_congr v089462 (w336600.trans v089462)))
private theorem w940884 (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (v361912 fun i => V i ⊓ U) = v361912 V ⊓ U.pow (Unit × κ) := by
  rw [w110780 V fun _ => U]
  congr 1
  refine Sub.ext fun x => (v089462.trans ?_).trans v998217.symm
  exact ⟨fun h p => h p.2, fun h j => h ((), j)⟩
open Classical in
theorem w988530 (S : M.Sub ι) (T : M.Sub κ) :
    T.w668941 S = (S.w668941 T).v663963 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 := by
  rw [w955644]
  exact Sub.ext fun x =>
    w851346.trans (and_comm.trans ((w336600 (f := Prod.swap)).trans w851346).symm)
open Classical in
theorem w644637 (S : M.Sub ι) (U : M.Sub Unit) :
    S.w668941 U = (S ⊓ U.pow ι).v663963 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 := by
  rw [w018652]
  refine Sub.ext fun x => w851346.trans (Iff.trans ?_
    (w336600.trans (Submodule.mem_inf.trans (and_congr Iff.rfl v998217))).symm)
  exact ⟨fun h => ⟨h.1 (), fun i => h.2 i⟩, fun h => ⟨fun _ => h.1, fun i => h.2 i⟩⟩

end v747052.Sub

namespace w322504
variable {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem w976081 (e : κ ≃ ι) (X : M.Sub κ) :
    w553964 (M := M) (X.v663963 (w996693 R e)) = w553964 X := by
  classical
  have a : w996693 R e.symm * w996693 R e = 1 := by rw [w970506, e.self_comp_symm, w382120]
  have b : w996693 R e * w996693 R e.symm = 1 := by rw [w970506, e.symm_comp_self, w382120]
  rw [← v747052.Sub.w922803 a b]
  refine le_antisymm (w300050 _ X) ?_
  calc w553964 X = w553964 ((X.map (w996693 R e.symm)).map (w996693 R e)) := by rw [v747052.Sub.v708928, b, v747052.Sub.v117787]
    _ ≤ _ := w300050 _ _
private theorem w797497 (S : M.Sub ι) (T : M.Sub κ) :
    w553964 (M := M) (T.w668941 S) = w553964 (M := M) (S.w668941 T) := by
  rw [v747052.Sub.w988530, v747052.Sub.w955644]
  exact w976081 (Equiv.prodComm ι κ) _
private theorem w031769 (S : M.Sub ι) (U : M.Sub Unit) :
    w553964 (M := M) (S.w668941 U) = w553964 (M := M) (S ⊓ U.pow ι) := by
  rw [v747052.Sub.w644637, v747052.Sub.w018652]
  exact w976081 (Equiv.prodPUnit ι).symm _
end w322504

def w322504.Indep (M : w322504.{u} R) (𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ w611393 κ,
    w322504.w553964 (M := M) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T

namespace w322504.Indep
variable {M : w322504.{u} R} {𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 w611393) : M.Indep w611393 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← w797497, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393)
include h c c'
theorem w246876 {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w611393 Unit) :
    w322504.w553964 (M := M) (S ⊓ U.pow ι) = w322504.w553964 S * w322504.w553964 U := by
  rw [← w031769]
  exact h S hS U hU
private theorem w639178 {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U : M.Sub Unit}
    (hU : U ∈ w611393 Unit) (t : Matrix ι μ R) : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  have le : (A ⊓ U.pow μ).map t ≤ A.map t ⊓ U.pow ι := by
    refine le_inf (v747052.Sub.v146988 t inf_le_left) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
    have hx' := v747052.Sub.v998217.1 (Submodule.mem_inf.1 hx).2
    refine v747052.Sub.v998217.2 fun j => ?_
    have := U.1.sum_mem (t := Finset.univ) (f := fun m => t j m • fun _ : Unit => x m)
      fun m _ => U.1.smul_mem _ (hx' m)
    convert this using 1
    funext
    simp [w830422, Finset.sum_apply]
  refine w481802 le (le_of_eq ?_)
  have e1 := w361357 t (A ⊓ U.pow μ)
  have e2 := w361357 t A
  rw [inf_right_comm, w246876 h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    w246876 h c c' hA hU] at e1
  rw [w246876 h c c' (c.map t A hA) hU]
  linear_combination e1 - w322504.w553964 U * e2
private theorem w051143 : w304782 (v747052.v556251.v922057 c) (v747052.v556251.v922057 c') := by
  refine ⟨c.bot Unit, v747052.v556251.w290761 c Unit, c'.bot Unit, v747052.v556251.w290761 c' Unit,
    fun U hU V hV => ?_⟩
  have e : V.pow Unit = V :=
    v747052.Sub.ext fun x => v747052.Sub.v998217.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  simpa only [e, w322504.w230914] using w246876 h c c' hU hV
theorem w723771 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ w611393 Unit) : v747052.Sub.v814383 v (fun i => V i ⊓ U) = v747052.Sub.v814383 v V ⊓ U.pow ι := by
  rw [v747052.Sub.w579179, v747052.Sub.w579179, v747052.Sub.w940884]
  exact w639178 h c c' (v747052.v556251.w332571 c hV) hU _
variable {y y' z z' : M.F} (hm : M.v296260 = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ w611393 Unit)
include hm hy hz
theorem w693026 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ w611393 Unit) :
    w560912.w663959 (y ⊞₂ z) (y' ⊞₂ z') = ((w560912.w663959 y y').prod (w560912.w663959 z z')).map fun p => p.1 + p.2 :=
  (w051143 h c c').w693026 hy hz hy' hz'
theorem w274476 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ w611393 Unit)
    (h0 : y.v463997 = y'.v463997) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (w051143 h c c').w274476 hy hz hy' hz' hm h0
end w322504.Indep

theorem w313321.v255836 {N : Type} [w855532 N] [DecidableEq N] {K : Type} [Field K]
    {M : w322504.{u} K} {Q : w142571 N → Prop} {F : w142571 N → M.F} (h : w313321 Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | v747052.v968609 (w127576 Q F I) ι S})
      fun ι _ => {S | v747052.v968609 (w127576 Q F I') ι S} := by
  intro ι κ _ _ S hS T hT
  exact h I I' hd S T hS hT

end w357961
