import P.M87777

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w357961.w904492 w903466 w357961.v747052.Sub w357961.v556251

theorem w705621 : w980180 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.v892529 ((s : ℚ), 1)).step ((E.w492462 : ℝ) - j - (i : ℕ) * k)
  set Z := T.w247121 ((G : ℝ) * padicValInt ℓ u)
      (A.w199037 ℓ ((E.v892529 ((s : ℚ), 1)).step ((E.w492462 : ℝ) - j - G * k)))
  have e0 : w373349 (w645948.ev 0 (j + 1)) (E.w915440 (j + 1)) = (E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j) := by
    have q : v385319 ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [v385319]
    have := w668174.w806848 E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have w253153 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.w857491 ((i : ℕ) * padicValInt ℓ s) (A.w199037 ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.w087250 ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.w857491 ((i : ℕ) * padicValInt ℓ s) (A.w199037 ℓ (V i)) ≤ A.w199037 ℓ (V i) := by
        have := w884251 (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
            (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [w033000 hC.1] at this
      refine h1.trans ((A.w199037 ℓ).mono (w560912.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((w369498 _ hC.1 w909028).2 hC.2.1).trans (w884251 ?_ w909028)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1)) ≤ Z := by
    have split := w668174.w665730 (g := !![1, -s; 0, 1])
        (by simp [Matrix.det_fin_two]) (j + 1)
    refine (v146988 _ ((A.w199037 ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [w104988 ℓ split, v747052.Sub.v708928, w645948.ev, w911748]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← w645948.ev, w983020]
    refine w645948.w342063 _ _ fun i => ?_
    rw [w645948.w606511, A.w282760 ℓ _ (A.w087250 ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      w645948.w775813 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.w199037 ℓ ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j))) Z
      ≤ T.rel (A.w199037 ℓ (w373349 (w645948.ev 0 (j + 1)) (E.w915440 (j + 1))))
          ((A.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1))) +
        T.rel ((A.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1))) Z := by
        rw [e0]
        exact w924590.w668624 _ _ _ _
    _ = A.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1)) := by
        rw [T.w644840 key, add_zero]
        rfl

end w439130.E.v307400
