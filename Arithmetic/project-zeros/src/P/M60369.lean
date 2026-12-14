module
public import P.M52620

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w756613
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w771601 {J : Type} (s : Finset J) (w : J → w756613 R A ι) :
    ∃ w' : w756613 R A ι, ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.comap 0 (.bot ι), fun M U => by simp [w756613.eval]⟩
  | cons j s hj ih =>
    obtain ⟨v, w573381⟩ := ih
    exact ⟨.inf (w j) v, fun M U => by simp [w756613.eval, w573381]⟩

theorem w274099 (w : w756613 R A ι) (κ : Type) [Fintype κ] : ∃ w' : w756613 R A (ι × κ),
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), w'.eval U = v747052.Sub.v361912 fun _ : κ => w.eval U := by
  obtain ⟨v, w573381⟩ :=
    w771601 Finset.univ fun j : κ => w756613.comap (w996693 R fun i : ι => (i, j)) w
  exact ⟨v, fun M U => by rw [w573381, v747052.Sub.v288430]; rfl⟩

theorem w398461 (w : w756613 R A ι) (w' : w756613 R A κ) : ∃ v : w756613 R A (ι × κ),
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).w668941 (w'.eval U) := by
  obtain ⟨v₁, h₁⟩ := w274099.{u} w κ
  obtain ⟨v₂, h₂⟩ := w274099.{u} w' ι
  classical
  exact ⟨.inf v₁ (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v₂),
    fun M U => by
      simp only [w756613.eval, v747052.Sub.w668941]
      rw [h₁, h₂]⟩
end w756613

variable {N : Type} [w855532 N] {K : Type} [Field K] {Q : w142571 N → Prop}

theorem w503846 {M : w322504.{u} K} {F : w142571 N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : v747052.v968609 (w127576 Q F A) ι S) : ∃ w : w756613 K ({x // Q x} × ℝ) ι, w.eval (w647159 Q F) = S ∧
      ∀ (M' : w322504.{u} K) (F' : w142571 N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.w892331 A → (F' x).step a ∈ 𝒰) → v747052.v968609 𝒰 ι (w.eval (w647159 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hA, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx hA)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.inf w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).inf (hw' M' F' 𝒰 h)⟩
  | sup _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.sup w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).sup (hw' M' F' 𝒰 h)⟩
  | map t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.map t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).map t⟩
  | comap t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.comap t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).comap t⟩

end w357961
