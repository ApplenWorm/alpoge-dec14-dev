module

public import P.M11853
public import P.M12098

@[expose] public section

noncomputable section
namespace w357961.v982146
open v747052 Function Set
universe u

variable {R : Type} [CommRing R] {M : v747052.{u} R} {c : M.v341837} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w942635 {n : ℕ} (x : Fin n → v973332 M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : v114051 M) (y : ι → v973332 M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.w644784 ∧ g.v489398 = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (w996693 R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : v114051 M := ⟨n, _, T.v663963 (w996693 R (Sum.map id e)), x⟩
  refine ⟨g, g.w644784 ∘ e, rfl, g.w702734.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · show pull _ _ = _
    rw [← w484630, Sum.elim_comp_map]
    rfl
  · show pull x ((T.v663963 (w996693 R (Sum.map id e))).map (w996693 R Sum.inl)) = _
    refine congrArg (pull x) (Sub.ext fun w => ?_)
    simp only [Sub.w708436, Sub.w336600]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z ∘ Sum.map id e.symm, ?_, h⟩⟩
    simpa [comp_assoc] using hz

def w548009 (c : M.v341837) {α : Type} (S : M.Sub α) : Submodule R (α → v973332 M →₀ R) where
  carrier := {v | w165908 c (v121055 v S)}
  zero_mem' := w439677.mono fun ω _ => by simp [v609111, w558381]
  add_mem' h h' := (h.v467638 h').mono fun ω ⟨h1, h2⟩ => by
    rw [v609111, w265443]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 => by
    rw [v609111, w615984]
    exact S.1.smul_mem r h1

theorem w438822 {α : Type} {S : M.Sub α} {v : α → v973332 M →₀ R} :
    v ∈ w548009 c S ↔ w165908 c (v121055 v S) := Iff.rfl

theorem w859317 (A B : M.Sub ι) : w548009 c (A ⊓ B) = w548009 c A ⊓ w548009 c B := by
  ext v
  simp only [Submodule.mem_inf, w438822, v121055, Sub.v105341, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.v467638 h.2⟩

theorem w782746 (t : Matrix κ ι R) (B : M.Sub κ) :
    w548009 c (B.v663963 t) = (w548009 c B).comap (v089970 (v973332 M →₀ R) t) := by
  ext
  simp only [Submodule.mem_comap, w438822, w351910]

private theorem v714250 {n : ℕ} (t : Matrix κ ι R) (V : Matrix κ (Fin n) R) (A : M.Sub ι)
    (z : Fin n ⊕ ι → M.W) :
    z ∈ (A.v663963 (w996693 R Sum.inr) ⊓ (⊥ : M.Sub κ).v663963 (t * w996693 R Sum.inr - V * w996693 R Sum.inl)).1 ↔
      z ∘ Sum.inr ∈ A.1 ∧ v089970 M.W t (z ∘ Sum.inr) = v089970 M.W V (z ∘ Sum.inl) := by
  simp only [Sub.v105341, Submodule.mem_inf, Sub.v205885, Sub.v254729, Submodule.mem_bot, w234840,
    w491894, sub_eq_zero]
  rw [← w491894 (R := R) Sum.inr z, ← w491894 (R := R) Sum.inl z, w240270, w240270]
  rfl

theorem w598502 (t : Matrix κ ι R) (A : M.Sub ι) :
    w548009 c (A.map t) ≤ (w548009 c A).map (v089970 (v973332 M →₀ R) t) ⊔ w548009 c (⊥ : M.Sub κ) := by
  intro v w573381
  obtain ⟨n, x, V, rfl⟩ := w227578 v
  obtain ⟨g, y, -, -, -, w365541, hpre⟩ := w942635 x
    (A.v663963 (w996693 R Sum.inr) ⊓ (⊥ : M.Sub κ).v663963 (t * w996693 R Sum.inr - V * w996693 R Sum.inl))
  have hg : w165908 c g.v489398 := w165908.v489398 <| hpre ▸ w573381.mono fun ω hω => by
    rw [v609111, w225904, w368169, Sub.v501117] at hω
    obtain ⟨a, ha, w630299⟩ := hω
    exact Sub.w708436.2 ⟨Sum.elim (ω ∘ x) a, (v714250 t V A _).2 ⟨ha, w630299⟩, rfl⟩
  rw [w365541] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨v993887 R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, w438822, w068358]
    exact hg.mono fun ω hω => ((v714250 t V A _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [v609111, w606434, w225904, w368169, sub_eq_zero, comp_assoc] using
      ((v714250 t V A _).1 (w289756.1 hω)).2.symm

def w987745 (c : M.v341837) : w356032 M (v973332 M →₀ R) where
  ψ := w548009 c
  w590146 := w859317
  w733396 := w782746
  w378694 := w598502

theorem w148492 {A B : M.Sub ι} : w548009 c A ≤ w548009 c B ↔ c.le A B := by
  obtain ⟨g, y, hn, hy, hyg, w365541, hpre⟩ := w942635 Fin.elim0 (A.v663963 (w996693 R Sum.inr))
  have hA : pull y A = g.v489398 := by rw [w365541, ← w484630, Sum.elim_comp_inr]
  have hg : w165908 c g.v489398 := w165908.v489398 <| hpre ▸ w439677.mono fun ω _ =>
    w289756.2 (by convert Submodule.zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v w573381 => w165908.w548706 w573381 (v568535 v h)⟩
  rw [hA]
  exact w165908.v911530 hn (w067303 hyg B) (w068358 y B ▸ h (w438822.2 (by rwa [w068358, hA])))

theorem w518880 (M : v747052.{u} R) (c : M.v341837) : ∃ (N : v747052.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(w987745 c).v452872, (w987745 c).hom, fun _ _ => (w987745 c).v317923,
    fun _ _ _ _ => (w987745 c).w856469.trans w148492⟩

end w357961.v982146
