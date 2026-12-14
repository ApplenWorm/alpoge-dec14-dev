module
public import P.M61790
public import P.M50049
public import P.M94378

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w816737
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {r n : ℕ}

omit [W.IsDense] in
private theorem w867581 {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) : w485894 p (w883580.v036057 p γ) := by
  have w743437 : MeasurableSet (v383305 p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (w925589 (p := p)).1.1
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨hγ.1.indicator w743437, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [W.IsDense] in
private theorem w298875 {𝒦 : Set W.M.F} (h : w062227 𝒦) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : w381257 s u ∈ 𝒦 := by
  unfold w381257
  have hl : ∀ i ∈ s.toList, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))

private theorem w602618 {Γ σ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {X : w131897 → Γ}
    (hX : w369767 X) (T : Γ ≃ (σ → ZMod p)) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ γ α, w485894 p γ → D.w173384 γ (fun ω => T (X ω) α) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, w521195 x ∧ v050344 X x := by
  have hU : w369767 fun ω => T (X ω) := w063112.w523873 hX T
  obtain ⟨𝒦, w947021, w789783, hfix, -⟩ := D.flat (E := fun α ω => T (X ω) α) hU
  refine ⟨𝒦, w947021, fun γ α hγ => w789783 γ α hγ, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  intro ω ω' h
  funext α
  show T (X ω) α = T (X ω') α
  rw [h]

private theorem w326514 {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : w786356 (-s) (w786356 s y) = y := by
  unfold w786356
  rw [Matrix.mulVec_mulVec, w700195, neg_add_cancel, w582252, Matrix.one_mulVec]

private theorem w329984 {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : w786356 s (w786356 (-s) y) = y := by
  simpa using w326514 (-s) y

private def w839386 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun y := w786356 s y
  invFun y := w786356 (-s) y
  left_inv y := w326514 s y
  right_inv y := w329984 s y

private def w571578 (r n : ℕ) (s : ZMod p) :
    (Fin (r + 1) × Fin n → ZMod p) ≃ (Fin (r + 1) × Fin n → ZMod p) where
  toFun x a := w786356 s (fun α => x (α, a.2)) a.1
  invFun x a := w786356 (-s) (fun α => x (α, a.2)) a.1
  left_inv x := by
    funext a
    exact congrFun (w326514 s fun α => x (α, a.2)) a.1
  right_inv x := by
    funext a
    exact congrFun (w329984 s fun α => x (α, a.2)) a.1

theorem w867128 {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (w : v617641) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧
      (∀ γ : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, w485894 p (γ i)) → ∀ j < n, w111431 D γ (w471044 Z j) w ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, w521195 x ∧ v050344 Z x := by
  have hG : w369767 fun ω (a : Fin (r + 1) × Fin n) => w117678 p a.2 (Z ω a.1) :=
    w357961.w080701.w775807 (E := fun α ω => Z ω α) w512847
  have w990265 : w704569 (fun ω (a : Fin (r + 1) × Fin n) => w117678 p a.2 (Z ω a.1)) Z := by
    intro ω ω' h
    funext a
    show w117678 p a.2 (Z ω a.1) = w117678 p a.2 (Z ω' a.1)
    rw [h]
  cases w with
  | none =>
    obtain ⟨𝒦, w947021, w789783, hfix⟩ := w602618 (D := D) hG (Equiv.refl _)
    refine ⟨𝒦, w947021, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono w990265⟩⟩
    exact w298875 w947021 _ _ fun i _ => w789783 _ (i, ⟨j, hj⟩) (w867581 (hγ _))
  | some u =>
    obtain ⟨𝒦, w947021, w789783, hfix⟩ := w602618 (D := D) hG (w571578 r n (u : ZMod p))
    refine ⟨𝒦, w947021, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono w990265⟩⟩
    exact w298875 w947021 _ _ fun i _ => w789783 _ (i, ⟨j, hj⟩) (w867581 (hγ _))

theorem w014689 {e : w131897 → Fin (r + 1) → ZMod p} (he : w369767 e) {γ : Fin (r + 1) → ℝ → ℝ≥0}
    (hγ : ∀ i, w485894 p (γ i)) (w : v617641) : w521195 (w111431 D γ e w) ∧ v050344 e (w111431 D γ e w) := by
  cases w with
  | none =>
    obtain ⟨𝒦, w947021, w789783, hfix⟩ := w602618 (D := D) he (Equiv.refl _)
    exact hfix _ (w298875 w947021 _ _ fun i _ => w789783 _ i (w867581 (hγ _)))
  | some u =>
    obtain ⟨𝒦, w947021, w789783, hfix⟩ := w602618 (D := D) he (w839386 r (u : ZMod p))
    exact hfix _ (w298875 w947021 _ _ fun i _ => w789783 _ i (w867581 (hγ _)))

end w920300.w047857.w816737
