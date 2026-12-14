module
public import P.M75280

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

private theorem w359033 (N M : ℕ) :
    {p : (Fin N → ℤ) × (Fin N → ℤ) | (∀ i, |p.1 i| ≤ M) ∧ ∀ i, |p.2 i| ≤ M}.Finite := by
  have hI : (Set.pi Set.univ fun _ : Fin N => Set.Icc (-(M : ℤ)) M).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hI.prod hI).subset ?_
  rintro ⟨c, u⟩ ⟨hc, hu⟩
  exact ⟨fun i _ => abs_le.mp (hc i), fun i _ => abs_le.mp (hu i)⟩

open Classical in
private def w286522 (N : ℕ) (p : (Fin N → ℤ) × (Fin N → ℤ)) : ℕ :=
  if h : ∃ k, w449845 N p.1 p.2 k = 0 then Nat.find h else 0

private def w646168 (N M : ℕ) : ℕ :=
  Classical.choose ((w359033 N M).image (w286522 N)).bddAbove

private theorem w572442 (N M : ℕ) (c u0 : Fin N → ℤ)
    (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u0 i| ≤ M) :
    w286522 N (c, u0) ≤ w646168 N M :=
  Classical.choose_spec ((w359033 N M).image (w286522 N)).bddAbove
    ⟨(c, u0), ⟨hc, hu⟩, rfl⟩

theorem w801056 : w513910 := by
  refine ⟨w646168, fun N M c u0 hc hu h => ⟨w286522 N (c, u0), ?_, ?_⟩⟩
  · exact w572442 N M c u0 hc hu
  · simp only [w286522, h, ↓reduceDIte]
    exact Nat.find_spec h

end w439130.v447140.v804606
