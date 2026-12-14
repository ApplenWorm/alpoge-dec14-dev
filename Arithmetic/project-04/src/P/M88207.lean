import P.M55739

noncomputable section

namespace w439130.w705092.w374723.w931289
open w351061 MvPolynomial w439130.V w439130.V.w618655

variable {d : ℕ} (X : w931289 d)

theorem w571003 (i : Fin X.n) : X.T i ≠ 0 := fun h => X.basis.1.ne_zero i (by simp [h, X.zero])

theorem v746689 (b : Fin (d + 1)) : X.y b.succ ≠ 0 := fun h => Fin.succ_ne_zero b (X.injective (h.trans X.zero.symm))

abbrev v399641 {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e)
    (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0) : Pair where
  K := X.K
  M := d
  x := X.y ∘ Fin.succ
  x_zero := X.one
  x_ne := X.v746689
  w501751 := by
    refine top_unique (X.top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [X.zero]
    exact zero_mem _
  n := X.n
  w107538 := X.D
  r := 1
  g _ := g
  deg _ := e
  homogeneous _ := hg
  proper := ⟨0, h₀⟩

def index (i : Fin X.n) : Fin (d + 1) := (X.T i).pred (X.w571003 i)

theorem w086246 {F : Type} (y : Fin (d + 2) → F) : (y ∘ Fin.succ) ∘ X.index = y ∘ X.T := by
  ext i
  simp [index]

variable {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e) (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0)

theorem w767781 {s : ℕ} (h : X.w889322 s X.y) (hs : v992012 s g) : w260337 s (X.v399641 hg h₀) X.index := by
  refine ⟨(Nat.le_succ _).trans h.1, ?_, fun b => ?_, fun _ => hs⟩ <;> simp only [X.w086246]
  exacts [X.basis.1, h.2 _]

theorem w296222 : w798481.w360299 (X.v399641 hg h₀) X.index := fun i j => by
  simpa [index, @eq_comm _ i j] using X.dual j i

theorem w561755 (u : Fin X.n → X.K) : (X.v399641 hg h₀).w965591 u = w927390 X.D u :=
  (Matrix.det_transpose _).symm

end w439130.w705092.w374723.w931289
