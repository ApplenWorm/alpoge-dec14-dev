module

public import P.M00513
public import P.M48366
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w867670

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

private theorem w627946 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ w005195 : w889322 w Γ} {y y' : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = w005195.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act w005195 y' δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X w611673

private theorem w401008 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => w961946 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [w961946] at h'
  exact add_right_cancel h'

omit [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
private theorem w621949 (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) =>
      (w961946 p.1 d.1, w961946 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (w401008 d.1 h.1) (w401008 d.2 h.2)

private theorem w155832 (i : ℕ) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (w961946 p.1 d.1, w961946 p.2 d.2))
      (w062687 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => w242337 i a.2) (v665726 : w889322 w _))
      (w062687 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w242337 i d.2) (v665726 : w889322 w _)) 0 :=
  w461069 w621949 1 _ _ (fun e x => w961946 x e) (fun e => w401008 e)
    (fun _ _ => rfl)

private theorem w974177 (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (w961946 p.1 d.1, w961946 p.2 d.2))
      (w062687 ρ₀ (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => a.2) (v665726 : w889322 w _))
      (w062687 ρ₀ (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => d.2) (v665726 : w889322 w _)) 0 :=
  w461069 w621949 ρ₀ _ _ (fun e x => w961946 x e) (fun e => w401008 e)
    (fun _ _ => rfl)

private theorem w164464 (L : List ℕ) :
    ∃ (ξ : w889322 w ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))))
      (y : w889322 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))),
      (∀ A, ξ.Y A = (L.map fun i => w851296 w.A.tow058570 fun o => w242337 i (A o).2).foldr (· ⊞₂ ·) 0) ∧
      (∀ X, y.Y X = (L.map fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2).foldr (· ⊞₂ ·) 0) ∧
      Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (w961946 p.1 d.1, w961946 p.2 d.2)) ξ y 0 := by
  induction L with
  | nil =>
    refine ⟨v665726, v665726, fun _ => rfl, fun _ => rfl, w621949, fun A X _ => ?_⟩
    show dist ((0 : w.A.M.F) ⊞₂ 0) (0 ⊞₂ 0) ≤ 0
    rw [dist_self]
  | cons i L ih =>
    obtain ⟨ξ, y, hξ, hy, hle⟩ := ih
    refine ⟨add (w062687 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => w242337 i a.2) v665726) ξ,
      add (w062687 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w242337 i d.2) v665726) y,
      fun A => ?_, fun X => ?_, ?_⟩
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ ξ.Y A = _
      rw [hξ, w305512, one_smul]
      rfl
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ y.Y X = _
      rw [hy, w305512, one_smul]
      rfl
    · have h := v637389 (w155832 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') i) hle
      rwa [add_zero] at h

theorem w806166 (v : v617641) (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (w961946 p.1 d.1, w961946 p.2 d.2))
      (w822288 (q' := Q') v ρ₀ (v665726 : w889322 w (∀ α, ZMod (Q α))))
      (w822288 (q' := q') v ρ₀ (v665726 : w889322 w (∀ α, ZMod (q α)))) 0 := by
  obtain ⟨ξ, y, hξ, hy, hle⟩ := w164464 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q')
    (Finset.range r).toList
  have h := v637389 hle (w974177 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') ρ₀)
  rw [add_zero] at h
  refine w627946 h (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hξ, w305512, w305512]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hy, w305512, w305512]
    rfl

end w920300.v173046.w867670
