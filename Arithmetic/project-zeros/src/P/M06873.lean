module
public import P.M91504
public import P.M88676
public import P.M44447
public import P.M94374
public import P.M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w200861
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w996010 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : w354910 L) (b : ι → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.w323743 m s₀ (E.P ^ e) → E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ s₀ → E.w328791 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (b z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ Y ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
          (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ (E.w947723 (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.w947723 X Y)) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hM⟩ := w722392 (L := L) (κ + 2) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr w795422 hs w029106 w260546 hf1 w092974 hfb w221876 hR1 hRb hS0 w224482 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hS2 : E.v886155 m r (E.P ^ e * E.Υ ^ 2) := w134786.w597114 hS0 w224482
  have w901934 : E.w323743 m s₀ (E.P ^ e * E.Υ ^ 4) := w134786.w246448 w029106 w092974
  have hres : E.v163401 r (E.w947723 (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.w947723 X Y)) =
      E.v163401 r Y := w134786.w919391 E w795422 (Dvd.intro _ rfl) (Dvd.intro _ rfl) X Y H'
  have hD : E.w.W.IsDense := E.w.tov166225.w175832
  let a : Option (Option ι) → w354910 L := fun i => match i with
    | none => s₁ | some none => s₀ | some (some z) => b z
  let q := w134786.w266819 (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (E.P ^ e)
  let q' := w134786.w266819 (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (E.P ^ e)
  let w946805 : ∀ i, w131897 → w778835 E.w.D (q i) := w134786.w270974 (E.w947723 X Y) Y T
  let w307633 : ∀ i, w131897 → w778835 E.w.D (q' i) := w134786.w270974 (E.w947723 X Y)
    (E.w947723 (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.w947723 X Y)) T
  have w513829 : E.w295295 w946805 :=
    w134786.w695777 _ _ _ (w134786.w709905 E X Y H H' T hU)
  have hJ' : E.w295295 w307633 :=
    w134786.w695777 _ _ _ (w134786.w351088 E r e w795422 X Y H H' T hU)
  have w604799 : ∀ i, E.w323743 m (a i) (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, w029106, hfb z]
  have w168814 : ∀ i, E.w323743 m (a i) (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, w901934, hfb z]
  have reg : ∀ {qq : Option (Option ι) → ℕ} [∀ i, NeZero (qq i)] (w689064 : ∀ i, w131897 → w778835 E.w.D (qq i)),
      E.w295295 w689064 → (∀ i, E.w323743 m (a i) (qq i)) →
      E.w158919 a qq w689064 = E.ℛ.w293067 (a none) (qq none) (w689064 none) ⊞₂ E.ℛ.w293067 (a (some none)) (qq (some none)) (w689064 (some none)) ⊞₂
        w381257 Finset.univ fun z => E.ℛ.w293067 (a (some (some z))) (qq (some (some z))) (w689064 (some (some z))) := by
    intro qq _ w689064 hX hF
    have hX' := w834876.1 hX
    have hx : ∀ i, w521195 (E.ℛ.w293067 (a i) (qq i) (w689064 i)) ∧ v050344 (w689064 i) (E.ℛ.w293067 (a i) (qq i) (w689064 i)) := by
      intro i
      have hT : w733139 E.w E.sc E.w229224 E.B m (a i) :=
        ⟨(hF i).1, (hF i).2.1, E.g, E.w654594, E.w989337, (hF i).2.2.2.1⟩
      exact ⟨E.ℛ.w252960 (w689064 i) hT (hF i).2.2.2.2 (hX'.1 i), E.ℛ.fix (w689064 i) hT (hF i).2.2.2.2 (hX'.1 i)⟩
    obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hX'.2 hx
    exact w134786.w860291 w209780 _ hmem
  have e1 := reg w946805 w513829 w604799
  have e2 := reg w307633 hJ' w168814
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hcard : (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 2) := by
    simp only [Fintype.card_option]
    push_cast
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    rw [pow_add]
    have h2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (10000 : ℝ) * E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hpr : ∀ i, v780494 (fun o => E.v163401 r (w946805 i) o ≠ E.v163401 r (w307633 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have h0 : v780494 (fun o => E.v163401 r (w946805 i) o ≠ E.v163401 r (w307633 i) o) = 0 := by
      rcases i with _ | _ | z
      · show v780494 (fun o => E.v163401 r (E.w947723 X Y) o ≠ E.v163401 r (E.w947723 X Y) o) = 0
        simp [v780494]
      · show v780494 (fun o => E.v163401 r Y o ≠
          E.v163401 r (E.w947723 (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.w947723 X Y)) o) = 0
        rw [hres]
        simp [v780494]
      · show v780494 (fun o => E.v163401 r (T z) o ≠ E.v163401 r (T z) o) = 0
        simp [v780494]
    rw [h0]
    have := E.sc.w282656
    linarith
  have w910240 : ∀ i, E.v886155 m r (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have w741999 : ∀ i, E.v886155 m r (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, w224482, hS0]
  have w561876 : ∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (a i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, w221876, hRb z]
  have key := hM E hE m r a q q' w946805 w307633 hcard w604799 w168814 w561876 w910240 w741999 w513829 hJ' hpr
  rw [e1, e2] at key
  exact key

end w920300.w541013.w200861

end
