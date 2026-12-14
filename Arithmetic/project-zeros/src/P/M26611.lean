module

public import P.M91504
public import P.M99936
public import P.M04766
public import P.M52229

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v319936 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → w354910 L) (s : w354910 L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (W : ∀ i, w131897 → w778835 E.w.D (q' i)) (W' : ∀ i, w131897 → w778835 E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.w323743 m (a i) (q i)) → (∀ i, E.w323743 m s (q i)) → (∀ i, E.w323743 m (c i) (q' i)) →
      (∀ i, E.w323743 m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (a i)) → E.w328791 m r (E.Z ^ k')⁻¹ s → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, E.v886155 m r (q' i)) → (∀ i, E.v886155 m r (q'' i)) →
      E.w295295 X → E.w295295 W → E.w295295 W' →
      (∀ i, v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, v780494 (fun ω => E.v163401 r (W' i) ω ≠ E.w943211 G r X i ω) ≤ E.sc.τ / 16) →
      w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 c q' W)) ≤
        w530770 (E.S.v040221 (E.w158919 (fun _ => s) q X)) (E.S.v040221 (E.w158919 c q'' W')) + (E.Z ^ k)⁻¹ :=
  w053634.w957348

theorem w670303 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : w354910 L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, w131897 → w778835 E.w.D (q i))
      (W : ∀ i, w131897 → w778835 E.w.D (q' i)), G = 1 ∨ G = w818103 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m s (q i)) → (∀ i, E.w323743 m s (q' i)) → E.w328791 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.v886155 m r (q i)) → (∀ i, E.v886155 m r (q' i)) → E.w295295 X → E.w295295 W →
      (∀ i, v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.v040221 (E.w158919 (fun _ => s) q' W)) (E.S.v040221 (E.w158919 (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := w722392 (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := w053634.w653442 (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX w784762 w561876 w324854 w217322 w606438 w436931
    hres => ?_⟩
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w683599 : ∀ k₀ ≤ max k₁ k₂, E.w328791 m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    w328791.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ w081952 hk)) w561876
  rcases hG with rfl | rfl
  · refine h₁ E (hE.mono (le_max_left _ _)) m r (fun _ => s) q' q W X hcard (fun i => w784762 i) (fun i => hfX i)
      (fun _ => w683599 k₁ (le_max_left _ _)) w217322 w324854 w436931 w606438 fun i => ?_
    have h1 : E.w943211 1 r X i = E.v163401 r (X i) := by
      funext ω
      simp [w943211, Matrix.one_apply]
    have hτ := E.sc.w282656
    have hi := hres i
    rw [h1] at hi
    linarith
  · exact h₂ E (hE.mono (le_max_right _ _)) m r s _ q q' X W rfl hcard hr hfX w784762 (w683599 k₂ (le_max_right _ _))
      w324854 w217322 w606438 w436931 hres

theorem w572716 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → w354910 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m (b i) (q i)) → (∀ i, E.w323743 m (c i) (q i)) → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.w295295 X →
      w530770 (E.S.v040221 (E.w158919 b q X)) (E.S.v040221 (E.w158919 c q X)) ≤ ∑ i, w850857 m (c i) + (E.Z ^ k)⁻¹ :=
  w053634.w189690

end w920300.w541013

end
