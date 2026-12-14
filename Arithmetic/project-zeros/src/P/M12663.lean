module

public import P.M91504
public import P.M58901
public import P.M15734
public import P.M40657
public import P.M79256
public import P.M35002
public import P.M98724
public import P.M26091
public import P.M03472
public import P.M28661
public import P.M68071
public import P.M74183
public import P.M17602
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w759700
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w732316 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : w354910 L) (b : ι → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (H : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.w323743 m s₀ (E.P ^ e) → E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ s₀ → E.w328791 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (b z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      |w530770 (E.S.w664428 X) (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂
        E.w158919 b (fun _ => E.P ^ e) T)) - w850857 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, k + 2, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T _hι _hr w795422 _hs w148801 hf₀ _hf₁ hf₁ hfb _hr₀ w264324 w530552 w750284 w738364 hU
  classical
  have w315701 := w643995.w712482 E r e X Y H T w795422 hU
  set W := E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X with hW
  set A₁ := E.ℛ.w293067 s₁ _ W with hA₁
  set A₀ := E.ℛ.w293067 s₀ _ X with hA₀
  set A₂ := E.w158919 b (fun _ => E.P ^ e) T with hA₂
  set F := w851296 E.w.W X with hF
  have w651203 : w369767 X := w357961.w080701.w063112.w812984 w315701
  have hVU := w357961.w080701.w063112.w949131 w315701
  have hWU : w369767 W := w357961.w080701.w063112.w812984 (E' := fun ω z => T z ω) hVU
  have hTU : w369767 (fun ω z => T z ω) := w357961.w080701.w063112.w949131 (E := W) hVU
  have hTi : ∀ z, w369767 (T z) := fun z => ((w357961.w080701.w834876 (E := T)).1 hTU).1 z
  have w577631 : ∀ {a : w354910 L} {qq : ℕ}, E.w323743 m a qq → w733139 E.w E.sc E.w229224 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.w654594, E.w989337, hf.2.2.2.1⟩
  have w436628 : w357961.w080701.v050344 X A₀ := E.ℛ.fix X (w577631 hf₀) hf₀.2.2.2.2 w651203
  have hN₀ : w521195 A₀ := E.ℛ.w252960 X (w577631 hf₀) hf₀.2.2.2.2 w651203
  have w424197 : w357961.w080701.v050344 (fun ω => (W ω, fun z => T z ω)) A₁ :=
    (E.ℛ.fix W (w577631 hf₁) hf₁.2.2.2.2 hWU).mono (fun o o' h => congrArg Prod.fst h)
  have hN₁ : w521195 A₁ := E.ℛ.w252960 W (w577631 hf₁) hf₁.2.2.2.2 hWU
  have w066712 : w357961.w080701.v050344 (fun ω => (W ω, fun z => T z ω)) A₂ :=
    w883580.Field.v690086.w993584.w088508.w185167 E.w _ fun i _ =>
      (E.ℛ.fix (T i) (w577631 (hfb i)) (hfb i).2.2.2.2 (hTi i)).mono
        (fun o o' h => congrFun (congrArg Prod.snd h) i)
  have hN₂ : w521195 A₂ := w883580.Field.v690086.w993584.w088508.w398724 E.w _ fun i _ =>
    E.ℛ.w252960 (T i) (w577631 (hfb i)) (hfb i).2.2.2.2 (hTi i)
  have w125642 : w357961.w080701.Loc X := w651203.1
  have w190356 : w357961.w080701.v050344 X F := w357961.w080701.w866599 w125642
  have w266158 : w883580.Field.v690086.w950391 E.w.tov166225 F := w883580.Field.v690086.w690848 w125642
  have w804405 : w521195 F := w266158.w252960
  obtain ⟨u₁, hu₁, ho₁, w012985, w431140⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w315701 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ w012985 w431140
  have hK₀ : w560912.w746031 F u₁ A₀ := w012985 A₀ w436628
  have hK₁ : w560912.w746031 F u₁ A₁ := w431140 A₁ hN₁ w424197
  have hK₂ : w560912.w746031 F u₁ A₂ := w431140 A₂ hN₂ w066712
  have w291505 : w560912.w746031 F u₁ (A₁ ⊞₂ A₀) := ho₁.w867545 hK₁ hK₀
  have w112868 : w560912.w746031 F u₁ (A₁ ⊞₂ A₀ ⊞₂ A₂) := ho₁.w867545 w291505 hK₂
  have R := w920300.w379801.w965826 E.S w266158 hu₁ ho₁ w112868
  have w418712 := (w357961.w080701.w369767.v255836 w315701).symm
  have hz : ∀ {y : E.w.W.M.F}, w357961.w080701.v050344 (fun ω => (W ω, fun z => T z ω)) y → w521195 y → w530770 y F = 0 := by
    intro y hy w328037
    have h2 := w883580.Field.v690086.w061133.w833850 E.w.tov166225 w418712 (a := y) (a' := 0) (b := 0) (b' := F)
      ⟨hy, w328037⟩ (w883580.Field.v690086.w061133.v643380 E.w.tov166225 _) (w883580.Field.v690086.w061133.v643380 E.w.tov166225 X)
      ⟨w190356, w804405⟩
    simpa using h2
  have key : w530770 (E.S.w664428 X) (E.S.v040221 (A₁ ⊞₂ A₀ ⊞₂ A₂)) = w530770 A₀ F := by
    change w530770 (E.S.v040221 F) (E.S.v040221 (A₁ ⊞₂ A₀ ⊞₂ A₂)) = _
    rw [w903466.w044525 (E.S.v040221 F), R.2.1, w903466.w044525 _ F, ho₁.w772878 w291505 hK₂,
      ho₁.w772878 hK₁ hK₀, w903466.w044525 F A₁, hz w424197 hN₁, w903466.w044525 F A₂, hz w066712 hN₂,
      w903466.w044525 F A₀]
    ring
  have hm := w920300.v476373.w224956.w727510 E.ℛ (by have := hE.1; omega)
    (by have := hE.1; omega) (w577631 hf₀) hf₀.2.2.2.2 w651203
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega : k + 2 ≠ 0)) hE.2.1
  have w735590 : 0 < E.sc.T := by linarith
  have w462571 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 hE.1
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.w654594.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) w462571) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZT k)
  rw [key]
  exact le_trans hm hbound

end w920300.w541013.w759700

end
