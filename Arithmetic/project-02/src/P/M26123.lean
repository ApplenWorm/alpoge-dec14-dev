import P.M24923

noncomputable section

open Set

namespace w439130.w705092.w303889
open w772194 (v506607)

variable {B Y : Type}

theorem w996191 (C : w166840 B 1) (T : w166840 Y 2) (q : Y → B) (x : B) (t : v506607 1) :
    MvPolynomial.eval t (w363010 C T q x).Δ = MvPolynomial.eval ![C.p x 0, t 0] T.Δ := by
  rw [w363010, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have : (MvPolynomial.eval t).comp (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) = RingHom.id ℂ := by ext; simp
  rw [this, MvPolynomial.eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w376500 (C : w166840 B 1) (T : w166840 Y 2) (q : Y → B) (x : B) :
    (T.slice (Pi.single 0 (C.p x 0))).Δ = (w363010 C T q x).Δ := by
  simp only [w166840.slice, w363010]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w456931 (C : w166840 B 1) (T : w166840 Y 2) (q : Y → B) (x : B) (a : v506607 2) :
    (T.slice a).p = (w363010 C T q x).p := by
  funext y i
  fin_cases i
  rfl

variable [TopologicalSpace B] [TopologicalSpace Y] {C : w166840 B 1} {T : w166840 Y 2} {q : Y → B} {x : B} {f : Y → ℂ}

theorem w686225.w435055 (h : w686225 C T q) (x : B) :
    (w363010 C T q x).Ω ⊆ (T.slice (Pi.single 0 (C.p x 0))).Ω := by
  rintro y ⟨hy, rfl⟩
  exact ⟨hy, by simp [(h.2.2.2.1 y hy).2]⟩

theorem w686225.w833788 (h : w686225 C T q) (hf : (T.slice (Pi.single 0 (C.p x 0))).w750543 f) :
    (w363010 C T q x).w750543 f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.w435055 x (hσ.2.2 ξ hξ).1,
    by rw [w456931 C T q x]; exact (hσ.2.2 ξ hξ).2⟩⟩

theorem w686225.w223109 (l : w962545) (h : w686225 C T q) (hx : x ∈ C.Ω) (hf : T.w750543 f) :
    (w363010 C T q x).w750543 f :=
  h.w833788 (((l 1 Y T h.2.1).2 _ (by rw [w376500 C T q x]; exact h.2.2.2.2 x hx)).2.2.1 f hf)

theorem w686225.w088845 (l : w962545) (h : w686225 C T q) (hx : x ∈ C.Ω) (hf : T.w418478 f) :
    (w363010 C T q x).w418478 f := by
  obtain ⟨h1, a, c, hc⟩ :=
    ((l 1 Y T h.2.1).2 _ (by rw [w376500 C T q x]; exact h.2.2.2.2 x hx)).2.2.2.1 f hf
  rw [w376500 C T q x, w456931 C T q x] at hc
  exact ⟨h.w833788 h1, a, c, fun y hy => hc y (h.w435055 x hy)⟩

end w439130.w705092.w303889
