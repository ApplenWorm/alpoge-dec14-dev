module
public import P.M24467
public import P.M41428

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w467935

open w883580 w357961 w357961.w080701 w903466 w920300.Filter

variable {w : w883580.w178017} {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem w547256 {y y' : w889322 w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

theorem w503970 {y y' y'' : w889322 w Γ} {e e' : ℝ} (h : v477383.w623087 y y' e) (h' : v477383.w623087 y' y'' e') :
    v477383.w623087 y y'' (e + e') := by
  intro X hX
  exact (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem w649958 {y y' : w889322 w Γ} {e e' : ℝ} (h : v477383.w623087 y y' e) (he : e ≤ e') : v477383.w623087 y y' e' := by
  intro X hX
  exact (h X hX).trans he

theorem w931413 (c ρ : ℝ≥0) (φ : Γ → Θ) (y : w889322 w Γ) :
    w889322.smul c (v477383.w062687 ρ φ y) = v477383.w062687 (c * ρ) φ (w889322.smul c y) := by
  apply w547256
  funext X
  show c • (y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) =
    c • y.Y X ⊞₂ (c * ρ) • w851296 w.A.tow058570 fun o => φ (X o)
  rw [w903466.w658576, smul_smul]

theorem w633227 (ρ ρ' : ℝ≥0) (φ : Γ → Θ) (y : w889322 w Γ) :
    v477383.w062687 ρ φ (v477383.w062687 ρ' φ y) = v477383.w062687 (ρ' + ρ) φ y := by
  apply w547256
  funext X
  exact w357961.w080701.w493080 _ _ _ _

theorem w037723 (ρ : ℝ≥0) (u : w889322 w Γ) : v477383.w062687 ρ id u = v477383.add (w889322.w780036 ρ) u := by
  apply w547256
  funext X
  exact w903466.w661912 _ _

theorem w389968 (ρ : ℝ≥0) : (w889322.w780036 ρ : w889322 w Γ) = v477383.w062687 ρ id v477383.v665726 := by
  apply w547256
  funext X
  exact (w903466.w305512 _).symm

theorem w146564 (P Q : w889322 w Γ) (a b : ℝ≥0) :
    v477383.add (v477383.add P (w889322.smul a Q)) (w889322.smul b Q) = v477383.add P (w889322.smul (a + b) Q) := by
  apply w547256
  funext X
  exact w357961.w080701.w493080 _ _ _ _

theorem w134492 (θ ρ : ℝ≥0) (hθ : 0 < θ) (w002545 : θ ≤ ρ) (y : w889322 w Γ) :
    v477383.w623087 (v477383.w145985 θ (v477383.w062687 ρ id y)) (v477383.w062687 (ρ - θ) id y) 0 := by
  set Z := v477383.w062687 (ρ - θ) id y with w512847
  have hY : ∀ X, (w889322.smul θ (w889322.smul θ⁻¹ Z)).Y X = Z.Y X := by
    intro X
    show θ • θ⁻¹ • Z.Y X = Z.Y X
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
  have h1 : v477383.w062687 ρ id y = v477383.add (w889322.smul θ (w889322.smul θ⁻¹ Z)) (w889322.w780036 θ) := by
    apply w547256
    funext X
    show _ = (w889322.smul θ (w889322.smul θ⁻¹ Z)).Y X ⊞₂ θ • w851296 w.A.tow058570 X
    rw [hY X]
    show y.Y X ⊞₂ ρ • w851296 w.A.tow058570 (fun o => id (X o)) =
      (y.Y X ⊞₂ (ρ - θ) • w851296 w.A.tow058570 (fun o => id (X o))) ⊞₂ θ • w851296 w.A.tow058570 (fun o => id (X o))
    rw [w357961.w080701.w493080, tsub_add_cancel_of_le w002545]
  have key := w920300.Filter.w241133.w317564 (w889322.smul θ⁻¹ Z) θ
  rw [h1]
  intro X hX
  have h := key X hX
  rw [hY X] at h
  exact h

end w920300.v193216.w467935
