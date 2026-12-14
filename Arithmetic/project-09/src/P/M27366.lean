import P.M99558

noncomputable section
namespace w439130.G
open w357961 w357961.w075803

theorem w569317 (h : ∀ T : w673368, T.v855993 → w312700 T) : v700657 := by
  intro T hT
  by_contra w713276
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ v023688 M ≤ T.k * J ∧ ¬ w511621 T J y M := by
    intro i
    have hi : ¬ T.w165908 i i := fun hh => w713276 ⟨i, i, hh⟩
    simp only [w673368.w165908, not_forall, exists_prop] at hi
    obtain ⟨J, w513829, y, hy, M, hM, w159769, hc⟩ := hi
    exact ⟨J, y, M, w513829, hy, hM, w159769, hc⟩
  choose J y M w513829 using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(w513829 i).1, (w513829 i).2.1, (w513829 i).2.2.1, (w513829 i).2.2.2.1⟩
  exact (w513829 i).2.2.2.2 hi

theorem w010757 (hD : w322656 w560388.w095491) (hL : w243134 w560388.w095491) (hA : w097485 w560388.w095491)
    (hR : w300987 w560388.w095491) (hB : w915627 w560388.w095491) : v700657 :=
  w569317 (hB hL (hA hD) hR)

theorem w738564 (hP : ∀ R : w913560, 0 < R.n → Nonempty (w560388.v818032 w560388.w095491 R))
    (hD : w322656 w560388.w095491) (hW : w207276 w560388.w095491) (hA : w097485 w560388.w095491)
    (hR : w300987 w560388.w095491) (hB : w915627 w560388.w095491) : v700657 :=
  w010757 hD (hW hP) hA hR hB

end w439130.G
