module
public import P.M16255
public import P.M52815
public import P.M68148
public import P.M31654
public import P.M26443

@[expose] public section

noncomputable section

open NumberField Module
open w439130.v896959 (w627752)

namespace w439130.w250134

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {J : Ω → ℝ} {d : ℕ} {s : w119141}
  {ψ φ : Type} [Finite ψ] [Finite φ]

theorem w189896.w875848 (w887421 : w162056) (hd : ∀ o, finrank ℚ (F o) = d) (w513829 : ∀ o, 1 ≤ J o)
    (c : w972627 s φ) (t : w189896 s φ (w314732 F J))
    (ht : ∀ o, (t.w560990 (w314732.v080867 o)).w776169 c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), w627752 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.w560990 (w314732.v080867 o)).v135461 c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.w560990 (w314732.v080867 o)).v135461 c (a v), v z ≤ Real.exp (ρ * J o)) →
      w136331 ((t.w560990 (w314732.v080867 o)).v490912 c) a b < δ * J o := by
  obtain ⟨Z, w512847, hlift⟩ := t.w621400
  obtain ⟨t', w136205⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := w384573 w512847
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (w314732.v080867 o).comp (Subring.closure Z).subtype
  have w036682 : ∀ o, t.w560990 (w314732.v080867 o) = t'.w560990 (T o) := fun o => by
    rw [← w136205, w189896.w082576]
  have w632393 : t'.w776169 c :=
    w189896.w776169.w164136 (w314732.w364123.w534624 _) fun o => by
      rw [← w036682]
      exact ht o
  obtain ⟨ρ, hρ, w694965⟩ := w889706 w887421 (t'.w867625 c) w632393.w952917
    w632393.w911727 hd T (fun a => w314732.v674953.1 a.1.2) w513829 hδ
  refine ⟨ρ, hρ, fun o a b w970660 hb ha => ?_⟩
  rw [w036682] at hb ha ⊢
  have hm : (t'.w560990 (T o)).v490912 c = fun f => T o (t'.v490912 c f) := funext (t'.w932726 c (T o))
  rw [hm]
  refine w694965 o a b w970660 (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [w189896.w048130]
    exact ⟨z, hz, rfl⟩
  · rw [w189896.w048130]
    exact ⟨z, hz, rfl⟩

theorem w577912.w875848 (w887421 : w162056) (hT : w177396) (hd : ∀ o, finrank ℚ (F o) = d)
    (w513829 : ∀ o, 1 ≤ J o) (c : w695717 s ψ φ) (t : w577912 s ψ φ (w314732 F J))
    (ht : ∀ o, (t.w560990 (w314732.v080867 o)).w776169 c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → ψ ⊕ φ) (b : FinitePlace (F o) → ψ ⊕ φ),
      w627752 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.w560990 (w314732.v080867 o)).v135461 c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.w560990 (w314732.v080867 o)).v135461 c (a v), v z ≤ Real.exp (ρ * J o)) →
      w136331 ((t.w560990 (w314732.v080867 o)).v490912 c) a b < δ * J o := by
  obtain ⟨Z, w512847, hlift⟩ := t.w621400
  obtain ⟨t', w136205⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := w384573 w512847
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (w314732.v080867 o).comp (Subring.closure Z).subtype
  have w036682 : ∀ o, t.w560990 (w314732.v080867 o) = t'.w560990 (T o) := fun o => by
    rw [← w136205, w577912.w082576]
  have w632393 : t'.w776169 c :=
    w577912.w776169.w164136 (w314732.w364123.w534624 _) fun o => by
      rw [← w036682]
      exact ht o
  obtain ⟨ρ, hρ, w694965⟩ := w889706 w887421 (t'.w867625 c) w632393.w952917
    (w632393.w911727 hT) hd T (fun a => w314732.v674953.1 a.1.2) w513829 hδ
  refine ⟨ρ, hρ, fun o a b w970660 hb ha => ?_⟩
  rw [w036682] at hb ha ⊢
  have hm : (t'.w560990 (T o)).v490912 c = fun f => T o (t'.v490912 c f) := funext (t'.w932726 c (T o))
  rw [hm]
  refine w694965 o a b w970660 (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [w577912.w048130]
    exact ⟨z, hz, rfl⟩
  · rw [w577912.w048130]
    exact ⟨z, hz, rfl⟩

end w439130.w250134
