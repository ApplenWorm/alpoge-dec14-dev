module

public import P.M11853
public import P.M12098

@[expose] public section

noncomputable section
namespace w357961.v982146
open v747052 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : v747052.{u} R} {c : M.v341837} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w942635 {n : ℕ} (x : Fin n → v973332 M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : v114051 M) (y : ι → v973332 M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.w644784 ∧ g.v489398 = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (w996693 R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : v114051 M := ⟨n, Fintype.card ι, T.v663963 (w996693 R (Sum.map id e)), x⟩
  refine ⟨g, g.w644784 ∘ e, rfl, g.w702734.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [v114051.v489398, ← w484630, Sum.elim_comp_map]
    rfl
  · have h := w116778 (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (w996693 R Sum.inl)) h, Sub.v708928, w970506]
    rfl

def w548009 (c : M.v341837) {α : Type} (S : M.Sub α) : Submodule R (α → v973332 M →₀ R) where
  carrier := {v | w165908 c (v121055 v S)}
  zero_mem' := w439677.mono fun ω _ => v609111.2 (by rw [w558381]; exact zero_mem _)
  add_mem' h h' := (w165908.v467638 h h').mono fun ω hω => v609111.2 (by rw [w265443]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := w165908.mono h fun ω hω => v609111.2 (by rw [w615984]; exact S.1.smul_mem r hω)

theorem w438822 {α : Type} {S : M.Sub α} {v : α → v973332 M →₀ R} : v ∈ w548009 c S ↔ w165908 c (v121055 v S) := Iff.rfl

theorem w859317 (A B : M.Sub ι) : w548009 c (A ⊓ B) = w548009 c A ⊓ w548009 c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨w165908.mono h fun _ hω => hω.1, w165908.mono h fun _ hω => hω.2⟩, fun h => w165908.v467638 h.1 h.2⟩

theorem w782746 (t : Matrix κ ι R) (B : M.Sub κ) :
    w548009 c (B.v663963 t) = (w548009 c B).comap (v089970 (v973332 M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, w438822, w438822, w351910]

theorem w598502 (t : Matrix κ ι R) (A : M.Sub ι) :
    w548009 c (A.map t) ≤ (w548009 c A).map (v089970 (v973332 M →₀ R) t) ⊔ w548009 c (⊥ : M.Sub κ) := by
  intro v w573381
  obtain ⟨n, x, V, rfl⟩ := w227578 v
  let T : M.Sub (Fin n ⊕ ι) := A.v663963 (w996693 R Sum.inr) ⊓ (⊥ : M.Sub κ).v663963 (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ v089970 M.W V (a ∘ Sum.inl) - v089970 M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.w336600 ?_
    rw [SetLike.mem_coe, Sub.v205885, w015096, w680580, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, w365541, hpre⟩ := w942635 x T
  have hg : w165908 c g.pre := w165908.mono w573381 fun ω hω => by
    rw [v609111, w225904, w368169] at hω
    obtain ⟨b, hb, e⟩ := Sub.v501117.1 hω
    rw [hpre, w289756]
    exact Sub.w708436.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := w365541 ▸ hg.v489398
  refine Submodule.mem_sup.2 ⟨_, ⟨v993887 R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [w068358]
    exact ((hT _).1 hω).1
  · rw [v609111, w606434, w225904, w225904, w368169, w368169]
    exact ((hT _).1 hω).2

def w987745 (c : M.v341837) : w356032 M (v973332 M →₀ R) where
  ψ := w548009 c
  w590146 := w859317
  w733396 := w782746
  w378694 := w598502

theorem w148492 {A B : M.Sub ι} : w548009 c A ≤ w548009 c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v w573381 => w165908.w548706 w573381 (v568535 v h)⟩
  obtain ⟨g, y, hn, hy, hyg, w365541, hpre⟩ := w942635 (M := M) Fin.elim0 (A.v663963 (w996693 R Sum.inr))
  have w249287 : g.v489398 = pull y A := by rw [w365541, ← w484630, Sum.elim_comp_inr]
  have hg : w165908 c g.pre := w439677.mono fun ω _ => by
    rw [hpre, w289756, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : v993887 R y ∈ w548009 c A := by rw [w438822, w068358, ← w249287]; exact hg.v489398
  have hB : w165908 c (pull y B) := w068358 y B ▸ w438822.1 (h hA)
  exact (w249287 ▸ hB.v911530 hn (w067303 hyg B)).congr hy

theorem w518880 (M : v747052.{u} R) (c : M.v341837) : ∃ (N : v747052.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(w987745 c).v452872, (w987745 c).hom, fun _ _ => (w987745 c).v317923,
    fun _ _ _ _ => (w987745 c).w856469.trans w148492⟩

end w357961.v982146
