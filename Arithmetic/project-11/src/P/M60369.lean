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
  | empty => exact ⟨(w756613.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem w274099 (w : w756613 R A ι) (κ : Type) [Fintype κ] : ∃ w' : w756613 R A (ι × κ),
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), w'.eval U = v747052.Sub.v361912 fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := w771601.{u} Finset.univ fun j : κ => w.comap (w996693 R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, v747052.Sub.v288430]; rfl⟩

theorem w398461 (w : w756613 R A ι) (w' : w756613 R A κ) : ∃ v : w756613 R A (ι × κ),
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).w668941 (w'.eval U) := by
  obtain ⟨p, e⟩ := w.w274099.{u} κ
  obtain ⟨p', e'⟩ := w'.w274099.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [v747052.Sub.w668941, ← e, ← e']
    rfl⟩
end w756613

variable {N : Type} [w855532 N] {K : Type} [Field K] {Q : w142571 N → Prop}

theorem w503846 {M : w322504.{u} K} {F : w142571 N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : v747052.v968609 (w127576 Q F A) ι S) : ∃ w : w756613 K ({x // Q x} × ℝ) ι, w.eval (w647159 Q F) = S ∧
      ∀ (M' : w322504.{u} K) (F' : w142571 N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.w892331 A → (F' x).step a ∈ 𝒰) → v747052.v968609 𝒰 ι (w.eval (w647159 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end w357961
