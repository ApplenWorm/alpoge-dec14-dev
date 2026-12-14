module

public import P.M78757

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

private theorem w869520 (g : ℕ) : w137641 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(Matrix.isSymm_one).smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem w775384 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : w167748 M τ ∈ w537183 g M := by
  refine ⟨τ, hτ, 1, ?_⟩
  funext y
  cases y <;> simp [w167748]

private theorem w831842 {g M : ℕ} (T : Finset (w935068 g M))
    (x : w935068 g M ⊕ Frame g M → ℂ) :
    eval x (rename Sum.inl (w787330 T)) = eval (fun c => x (Sum.inl c)) (w787330 T) := by
  rw [eval_rename]
  rfl

theorem w705494 : w313833 := by
  intro w220614 w420677 g
  obtain ⟨M₀, w140021, hM⟩ := w220614 g
  refine ⟨4 * M₀, by omega, fun M w931902 hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 M₀) hdvd
  have w071698 : M₀ ∣ M := dvd_trans (dvd_mul_left M₀ 4) hdvd
  obtain ⟨T, hT, w172530⟩ := w420677 g M w931902 h4 _ (w869520 g)
  refine ⟨rename Sum.inl (w787330 T), ⟨_, w869520 g, ?_⟩, fun x hx hxh => ?_⟩
  · rw [w831842]
    exact w172530
  · have hz : x ∈ zeroLocus ℂ (w351290 g M) := by
      intro p hp
      change eval x p = 0
      exact hx p fun τ hτ => hp _ (w775384 (M := M) hτ)
    rw [w831842] at hxh
    obtain ⟨τ, hτ, s, hs⟩ := hM M w931902 w071698 x hz ⟨T, hT, hxh⟩
    exact ⟨τ, hτ, s, hs⟩

end w439130.w611278
