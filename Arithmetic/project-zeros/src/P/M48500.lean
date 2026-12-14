module

public import P.M75265
public import P.M09036
public import P.M56326
public import P.M23469

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w614937
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w227451 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → w263970 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : w131897 → w778835 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.w745515 f n m F Λ → f a τ i ≠ 0 →
      w668408 E.w E.sc m q → E.w450967 m (2 * F) q → w369767 X →
      w530770 (E.S.v040221 (E.ℛ.w293067 (E.w740982 (E.w807316 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F
               (E.w889942 (τ, i)))) q X))
        (E.S.v040221 (E.ℛ.w293067 (E.w740982 (w537011 E (E.w784329 (w755153 f)) F (E.w889942 (τ, i)))) q X)) ≤
        (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := w920300.w541013.w862889 hH 0 k
  refine ⟨c₁, fun E hE ι _ _ f n m F Λ q _ X a τ i hI w741467 w223311 w930558 hX => ?_⟩
  obtain ⟨-, w737560, w736285, -, -, w386384, w001909, w553822, hdR, hap, w446516, w058789, w767990⟩ := w511488 E hI w741467 w223311
  have hS : E.v886155 m F q := E.w171800 w930558
  have hm1 : 1 ≤ m := hI.w098468.trans hI.n_le_m
  have w513829 : E.w295295 (fun _ : Option Empty => X) := by
    unfold w541013.w295295
    exact w357961.w080701.w063112.w523873 hX (Equiv.funUnique (Option Empty) _).symm
  have hpr : ∀ j : Option Empty, v780494 (fun ω => E.v163401 F ((fun _ : Option Empty => X) j) ω ≠
      E.w943211 1 F (fun _ : Option Empty => X) j ω) ≤ E.sc.τ / 16 := by
    intro j
    have e : ∀ ω, E.w943211 1 F (fun _ : Option Empty => X) j ω = E.v163401 F X ω := by
      intro ω
      have hj : j = default := Subsingleton.elim j default
      subst hj
      simp only [w541013.w943211]
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_smul]
    simp only [e, ne_eq, not_true_eq_false]
    have h0 : v780494 (fun _ : w131897 => False) = 0 := by simp [v780494]
    rw [h0]
    have := E.sc.w282656
    positivity
  have h := h₁ E hE (μ := Empty) m F (w637528 (E.w889942 (τ, i)).1 (E.w889942 (τ, i)).2 F)
    (w598260 E F (E.w889942 (τ, i)))
    (fun _ => E.w740982 (E.w807316 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F (E.w889942 (τ, i))))
    (fun _ => E.w740982 (w537011 E (E.w784329 (w755153 f)) F (E.w889942 (τ, i)))) 1 (fun _ => q) (fun _ => q)
    (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hm1 hI.w032480 hI.w206267 w553822 hdR hap w446516 w058789 w767990
    (fun _ => w737560) (fun _ => w736285) (fun _ => w386384) (fun _ => w001909) (fun _ => hS) (fun _ => hS) w513829 w513829 hpr
  simpa [w541013.w158919, Finset.univ_unique, w068635] using h

end w920300.w541013.w614937

end
