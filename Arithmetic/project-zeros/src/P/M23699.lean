module

public import P.M00513
public import P.M48366
public import P.M67785
public import P.M74690
public import P.M30961

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w770605

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v193216.w774468

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

omit [Fintype Φ] [DecidableEq Φ] in
theorem w803060 (v : v617641) (x y : Φ × Fin (r + 1) → ℤ) :
    w927692 v (x + y) = w927692 v x + w927692 v y := by
  funext p
  cases v with
  | none => rfl
  | some s =>
    change (w846005 r s).mulVec ((fun l => x (p.1, l)) + fun l => y (p.1, l)) p.2 = _
    rw [Matrix.mulVec_add]
    rfl

def w637814 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (γ : Γ) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (w177996 p.1 (T γ), w177996 p.2 (w927692 v (lift p.1) - w927692 v (lift (w177996 p.1 (T γ)))))

omit [DecidableEq Φ] [Fintype Γ] in
theorem w952977 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) (γ : Γ) :
    Function.Bijective fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w637814 v T p γ := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨Z₁, A₁⟩ ⟨Z₂, A₂⟩ h
  simp only [w637814, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have w512847 : Z₁ = Z₂ := by
    funext α
    have := congrFun h1 α
    simpa [w177996] using this
  subst w512847
  refine Prod.ext rfl ?_
  funext α
  have := congrFun h2 α
  simpa [w177996] using this

def v929462 (v : v617641) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : ∀ α, ZMod (q α) :=
  w177996 p.2 (w927692 v (lift p.1))

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [Fintype Γ] in
theorem w024716 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) : v929462 v (w637814 v T p γ) = v929462 v p := by
  funext α
  simp only [v929462, w637814, w177996, Pi.sub_apply]
  push_cast
  ring

def w838314 (v : v617641) :
    ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ≃ ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  toFun p := (p.1, w177996 p.2 (w927692 v (lift p.1)))
  invFun p := (p.1, w177996 p.2 (-w927692 v (lift p.1)))
  left_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [w177996]
  right_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [w177996]

theorem w955087 (v : v617641) (X : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : w369767 X) :
    w369767 fun o => v929462 v (X o) :=
  w723595 v477383.w650351 _ (w723595 (v477383.w546029 (w838314 v)) X hX)

def w629133 (v : v617641) (Y : w889322 w (∀ α, ZMod (q α))) : w889322 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :=
  Y.v663963 (v929462 v) (w955087 v)

theorem w723150 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) (Y : w889322 w (∀ α, ZMod (q α))) :
    Le (w637814 v T) (w629133 (q' := q') v Y) (v665726 : w889322 w Γ) 0 := by
  refine ⟨w952977 v T, fun A X _ => ?_⟩
  have e : (fun o => v929462 v (w637814 v T (A o) (X o))) = fun o => v929462 v (A o) :=
    funext fun o => w024716 v T (A o) (X o)
  change dist (Y.Y (fun o => v929462 v (A o)) ⊞₂ _) (Y.Y (fun o => v929462 v (w637814 v T (A o) (X o))) ⊞₂ _) ≤ 0
  rw [e, dist_self]

def w061942 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) :
    Φ × Fin (r + 1) → ℤ :=
  w927692 v (lift p.1) - w927692 v (lift (w177996 p.1 (T γ))) + w927692 v (T γ)

end w920300.v173046.w770605
