module
public import P.M43053

@[expose] public section

theorem w439130.w966260.w249689.w468736 : w439130.w966260.w249689.w041575 := by
  intro w004937 w725063 w214884 hCD w021930 hPR w221249 hIn w252203 w503274 σ ν ζ φ _ _ _ _ n k hn hk
  classical
  obtain ⟨k', hk'⟩ := hIn w252203 w725063 σ ν ζ φ n k hn hk
  have w433931 : 0 < w439130.w966260.w249689.w492142 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ)
      (Fintype.card φ) := by
    unfold w439130.w966260.w249689.w492142
    positivity
  obtain ⟨κ, hκ⟩ :=
    w503274 (w439130.w966260.w249689.v810589 σ ν φ) (w439130.w966260.w249689.w153461 ζ φ) (Option σ) φ n _ hn w433931
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨w546469, w762839, hM⟩ := hκ m
  exact ⟨_, _, w004937 w725063 w214884 hCD w021930 hPR w221249 σ ν ζ φ n k k' _ κ m w546469 w762839 hn hk hk' hM le_rfl⟩
