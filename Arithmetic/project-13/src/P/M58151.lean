import P.M34622

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w062986 w439130.w906888 MvPolynomial

theorem w443163 (h1 : w610607) (h2 : w173192) (h3 : w149860) : w699201 := by
  intro p _ ι _ _ dep c hc
  choose π₀ w428092 w592256 using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (w357961.w080701.w702044 p) c hc N hN
  have w112245 : ∀ N hN τ γ, (w807993 p dep (w357961.w080701.w702044 p) τ γ).map (π₀ N hN) =
      w181772 p dep (w357961.w080701.w702044 p) N (w240864 p dep (w357961.w080701.w702044 p) τ γ) := fun N hN τ γ => by
    simpa only [w807993, w240864, w823769, w275957, not_le] using w428092 N hN fun w => γ ≤ w765952 p dep τ w
  have hle : ∀ N hN τ γ, (w582451 p dep (w357961.w080701.w702044 p) τ γ).map (π₀ N hN) =
      w181772 p dep (w357961.w080701.w702044 p) N (w518310 p dep (w357961.w080701.w702044 p) τ γ) := fun N hN τ γ => by
    simpa only [w582451, w518310, w823769, w275957, not_le] using w428092 N hN fun w => w765952 p dep τ w ≤ γ
  have hlt : ∀ N hN, (w679824 p dep (w357961.w080701.w702044 p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← w792715]
    simpa only [w679824, w360719, w823769, w275957, not_lt] using w428092 N hN fun w => w765952 p dep 1 w < N
  have w574495 : ∀ (y : w300491 p ι (w357961.w080701.w702044 p)) N hN (T : Finset ι) (θ : ℝ),
      ((w582451 p dep (w357961.w080701.w702044 p) (w502878 T) θ).map
          (LinearMap.mulLeft (w357961.w080701.w702044 p) (v908241 dep c (w357961.w080701.w702044 p) y))).map (π₀ N hN) =
        w181772 p dep (w357961.w080701.w702044 p) N (w084218 dep (w357961.w080701.w702044 p) y (w502878 T) θ) :=
    fun y N hN T θ => w592256 N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact w025986 _ (hlt N hN) ((w112245 N hN 1 N).trans w406246)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact w574495 _ N hN T θ
  · simp only [dite_eq_left hN]
    exact w112245 N hN τ γ
  · simp only [dite_eq_left hN]
    exact w574495 y N hN T θ

end w439130.w906888.w731238.w853034
