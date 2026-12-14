module

public import P.M12591
public import P.M27479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w797323
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w425415 {ω : v052466} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {j n : ℕ}
    (ha : w849085 j a) (hjn : j ≤ n) {R B e τ ε : ℝ} (J : w.w223076 ω β q j a R B e τ ε) :
    ∃ J' : w.w223076 ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, w252960 := J.w252960, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have w513829 := J.names X hX
  unfold w883580.Field.v690086.w178017.w851305 at w513829 ⊢
  refine v052466.w953472.mono ω w513829 le_rfl fun P _ hP E hE => ?_
  have w745764 : w369767 E ∧ v780494 (fun o => E o ≠ w.w293067 P n (w136914 (w.v072991 β) (X o))) ≤ τ := hE
  have w400209 : w369767 (w357961.w080701.v040221 (P : ℕ) j ∘ E) := w745764.1.comp (w884073 (p := (P : ℕ)) hjn)
  have w418967 : ∀ o, E o = w.w293067 P n (w136914 (w.v072991 β) (X o)) →
      (w357961.w080701.v040221 (P : ℕ) j ∘ E) o = w.w293067 P j (w136914 (w.v072991 β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, w357961.w080701.v040221]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.w467740
    · rw [← w.w680422 hP' hjn, ZMod.castHom_apply]
    · simp [w883580.Field.v690086.w178017.w293067, hP']
  have hpr : v780494 (fun o => (w357961.w080701.v040221 (P : ℕ) j ∘ E) o ≠ w.w293067 P j (w136914 (w.v072991 β) (X o))) ≤
      v780494 (fun o => E o ≠ w.w293067 P n (w136914 (w.v072991 β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (w418967 o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.v886128.v439092 P n a E = w.v886128.v439092 P j a (w357961.w080701.v040221 (P : ℕ) j ∘ E) := by
    unfold w883580.w178017.v439092
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.w761562 (w.v886128.sys P h7) ha hjn w745764.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.w625872 P j τ (w357961.w080701.v040221 (P : ℕ) j ∘ E) (fun o => w136914 (w.v072991 β) (X o)) :=
    ⟨w400209, hpr.trans w745764.2⟩
  exact hP _ hH

theorem w879170 {ω : v052466} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.w223076 ω β q n a R B e τ ε) :
    (h ▸ J : w.w223076 ω β q n a' R B e τ ε).Y = J.Y := by
  subst h
  rfl

theorem w252167 {ω : v052466} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {b : ℕ → ℝ → ℝ≥0}
    {R B e τ ε e₁ : ℝ} (J : w.w223076 ω β q n b R B e τ ε) (hb : w849085 n b) (κ : ℝ≥0) (hκ : κ ≤ 1)
    (hω : w.w231743 ω) (hε : 0 ≤ ε) (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (he₁ : 0 < e₁)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (R + 2) * (B + w.w809109 * (R + 2) * Real.log (2 * (R + 2) / e))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.w223076 ω β q n (κ • b) (2 * (R + 2)) (B + w.w809109 * (R + 2) * Real.log (2 * (R + 2) / e))
        (30 * e + e₁) τ (ε + e₁), ∀ X, J'.Y X = κ • J.Y X := by
  classical
  obtain ⟨J', hJ'⟩ := w.w518522 (Finset.univ : Finset Unit) (N := 1) (by simp) le_rfl (fun _ => b)
    (fun _ => κ) (fun _ => J) hω hε (fun _ _ => hb) (fun _ _ => hκ) hR hB he he1 he₁ rfl
    (by simpa using hΛ)
  have hst : (fun m μ => ∑ i ∈ (Finset.univ : Finset Unit), (fun _ => κ) i * (fun _ => b) i m μ) = κ • b := by
    funext m μ
    simp
  obtain ⟨w196975, w639965⟩ := w883580.Field.v690086.w178017.w223076.mono w (R' := 2 * (R + 2))
    (B' := B + w.w809109 * (R + 2) * Real.log (2 * (R + 2) / e)) (e' := 30 * e + e₁) (τ' := τ) (ε' := ε + e₁) (hst ▸ J')
    (le_of_eq (by simp)) (le_of_eq (by simp)) (le_of_eq (by simp)) le_rfl (le_of_eq (by simp))
  refine ⟨w196975, fun X => ?_⟩
  rw [w639965, w879170 w hst J', hJ' X]
  show ((Finset.univ : Finset Unit).toList.map fun _ => κ • J.Y X).foldr (· ⊞₂ ·) 0 = κ • J.Y X
  simp [w357961.w903466.w360789]

theorem w851108 {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.v090508 (0 : w.W.M.F) R B e := by
  have hr : w032032 (0 : w.W.M.F) 0 := ⟨(w925144 one_pos).2.1, (w925144 one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).w219048, (Ext.IsRat.w219048 (w553956.w545799 _) hr).mono ?_ ?_, ?_⟩
  · simp [w560912.w745794]; linarith
  · rw [w553956.w973360]; linarith
  · have w749115 : w357961.v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
    rw [v645675.w979750 w749115, w560912.w745794, abs_zero];   exact he

end w920300.v476373.w797323
