module

public import P.M91504
public import P.M26611
public import P.M40657
public import P.M79256
public import P.M46242
public import P.M98724
public import P.M26091
public import P.M03472
public import P.M68071
public import P.M28661
public import P.M74183
public import P.M67268
public import P.M17602
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w855982 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → w354910 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : w131897 → Γ) (s : ℝ≥0),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → Real.log (Fintype.card Γ) ≤ E.Z ^ κ → s ≤ 1 →
      (∀ i, E.w323743 m (b i) (q i)) → (∀ i, E.w323743 m (c i) (q i)) → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → w369767 (fun ω => ((fun i => X i ω), V ω)) →
      w530770 (E.S.v040221 (E.w158919 b q X ⊞₂ w851296 E.w.W V)) (E.S.v040221 (E.w158919 c q X ⊞₂ s • w851296 E.w.W V)) ≤
        ∑ i, w850857 m (c i) + s * Real.log (Fintype.card Γ) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hmono⟩ := w572716 (L := L) κ k
  refine ⟨k', c, ?_⟩
  intro E hE ι _ _ m r b c' q _ X Γ _ V s hι hr w905148 _hs hb hc w561876 w910240 htop hU
  classical
  set w060009 : w131897 → ∀ i, w778835 E.w.D (q i) := fun o i => X i o with w178899
  set A := E.w158919 b q X with hA
  set C := E.w158919 c' q X with hC
  set F := w851296 E.w.W V with hF
  have w513829 : E.w295295 X := w357961.w080701.w063112.w812984 hU
  have w137697 := hmono E hE m r b c' q X hι hr hb hc w561876 w910240 htop w513829
  have w161318 := w357961.w080701.w188164.w160262 hU
  have w418712 := w357961.w080701.w369767.v255836 hU
  have w193832 : w357961.w080701.Loc V := (w357961.w080701.w063112.w949131 hU).1
  have w598021 : ∀ i, w369767 (X i) := fun i => ((w357961.w080701.w834876 (E := X)).1 w513829).1 i
  have w577631 : ∀ {a : w354910 L} {qq : ℕ}, E.w323743 m a qq → w733139 E.w E.sc E.w229224 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.w654594, E.w989337, hf.2.2.2.1⟩
  have w276029 : w357961.w080701.v050344 w060009 A := w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (w577631 (hb i)) (hb i).2.2.2.2 (w598021 i)).mono (fun o o' h => congrFun h i)
  have w072345 : w357961.w080701.v050344 w060009 C := w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (w577631 (hc i)) (hc i).2.2.2.2 (w598021 i)).mono (fun o o' h => congrFun h i)
  have w631487 : w521195 A := w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun i _ =>
    E.ℛ.w252960 (X i) (w577631 (hb i)) (hb i).2.2.2.2 (w598021 i)
  have w415848 : w521195 C := w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun i _ =>
    E.ℛ.w252960 (X i) (w577631 (hc i)) (hc i).2.2.2.2 (w598021 i)
  have w190356 : w357961.w080701.v050344 V F := w357961.w080701.w866599 w193832
  have w266158 : w883580.Field.v690086.w950391 E.w.tov166225 F := w883580.Field.v690086.w690848 w193832
  have w804405 : w521195 F := w266158.w252960
  have w473149 : w883580.Field.v690086.w950391 E.w.tov166225 (s • F) := w266158.smul s
  obtain ⟨u1, hu1, w122121, w291949, w646578⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w161318 (1 : ℝ≥0)
  obtain ⟨w780697, hu2, w687105, w523167, w377210⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w161318 s
  simp only [one_smul] at w122121 w291949 w646578
  have w530638 : w560912.w746031 F u1 A := w646578 A w631487 w276029
  have w520887 : w560912.w746031 F u1 C := w646578 C w415848 w072345
  have w134722 : w560912.w746031 F u1 (s • F) := w122121.w426290 w122121.w472739 s
  have w510194 : w560912.w746031 (s • F) w780697 A := w377210 A w631487 w276029
  have w899461 : w560912.w746031 (s • F) w780697 C := w377210 C w415848 w072345
  have w275300 : w560912.w746031 (s • F) w780697 F := w523167 F w190356
  have w172979 := w920300.w379801.w965826 E.S w266158 hu1 w122121 w530638
  have w846028 := w920300.w379801.w965826 E.S w266158 hu1 w122121 w520887
  have w815149 := w920300.w379801.w965826 E.S w266158 hu1 w122121 w134722
  have w378912 := w920300.w379801.w965826 E.S w473149 hu2 w687105 w510194
  have w558910 := w920300.w379801.w965826 E.S w473149 hu2 w687105 w899461
  have w429141 := w920300.w379801.w965826 E.S w473149 hu2 w687105 w275300
  have w594065 := w920300.w379801.w382473 E.S w266158 hu1 w122121
  have w087399 := w920300.w379801.w382473 E.S w473149 hu2 w687105
  have hz : ∀ {Y : E.w.W.M.F}, w357961.w080701.v050344 w060009 Y → w521195 Y → w530770 Y F = 0 := by
    intro Y hY w212592
    have h2 := w883580.Field.v690086.w061133.w833850 E.w.tov166225 w418712 (a := Y) (a' := 0) (b := 0) (b' := F)
      ⟨hY, w212592⟩ (w883580.Field.v690086.w061133.v643380 E.w.tov166225 w060009)
      (w883580.Field.v690086.w061133.v643380 E.w.tov166225 V) ⟨w190356, w804405⟩
    simpa using h2
  have hH : w225675 F ^ 2 = Real.log (Fintype.card Γ) := by
    rw [w357961.w080701.w761826 w193832, w357961.w080701.w369767.H (w357961.w080701.w063112.w949131 hU)]
  have w929975 : w530770 (E.S.v040221 C) (E.S.v040221 F) = 0 := by rw [w846028.2.1]; exact hz w072345 w415848
  have w010438 : w530770 (E.S.v040221 A) (E.S.v040221 (s • F)) = 0 := by
    rw [w378912.2.1, w903466.w659468, hz w276029 w631487, mul_zero]
  have w930378 : w530770 (E.S.v040221 F) (E.S.v040221 (s • F)) = s * Real.log (Fintype.card Γ) := by
    rw [w429141.2.1, w903466.w659468, w903466.w206583, hH]
  have e1 : w530770 (E.S.v040221 A ⊞₂ E.S.v040221 F) (E.S.v040221 C ⊞₂ E.S.v040221 (s • F)) =
      w530770 (E.S.v040221 A ⊞₂ E.S.v040221 F) (E.S.v040221 C) + w530770 (E.S.v040221 A ⊞₂ E.S.v040221 F) (E.S.v040221 (s • F)) :=
    w087399.w828581 w558910.1 (w087399.w867545 w378912.1 w429141.1)
  have e2 : w530770 (E.S.v040221 C) (E.S.v040221 A ⊞₂ E.S.v040221 F) = w530770 (E.S.v040221 C) (E.S.v040221 A) + w530770 (E.S.v040221 C) (E.S.v040221 F) :=
    w594065.w828581 w172979.1 w846028.1
  have w694113 : w530770 (E.S.v040221 (s • F)) (E.S.v040221 A ⊞₂ E.S.v040221 F) =
      w530770 (E.S.v040221 (s • F)) (E.S.v040221 A) + w530770 (E.S.v040221 (s • F)) (E.S.v040221 F) :=
    w594065.w828581 w172979.1 w815149.1
  rw [w172979.2.2, w558910.2.2, e1, w903466.w044525 (E.S.v040221 A ⊞₂ E.S.v040221 F) (E.S.v040221 C), e2,
    w903466.w044525 (E.S.v040221 A ⊞₂ E.S.v040221 F) (E.S.v040221 (s • F)), w694113, w903466.w044525 (E.S.v040221 C) (E.S.v040221 A),
    w903466.w044525 (E.S.v040221 (s • F)) (E.S.v040221 A), w903466.w044525 (E.S.v040221 (s • F)) (E.S.v040221 F), w929975, w010438, w930378]
  linarith

end w920300.w541013

end
