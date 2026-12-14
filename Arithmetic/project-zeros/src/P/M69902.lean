module
public import P.M21289
public import P.M09036
public import P.M20150
public import P.M69489
public import P.M23469
public import P.M85606
public import P.M21725
public import P.M07095

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w601964.w419301

open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v022429 : ∀ w568087 : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (Θ : ι → w354910 L) (s : ℝ≥0), (∀ b, w354910.w662836 E.g m (Θ b)) → s ≤ 1 →
    ∀ f : κ → w263970 L, (∀ b τ j, w541013.w795044 w683382 f b τ j ≤ m) →
      (E.w255346 w683382 f q' w698149 ⊞₂ E.w837242 w683382 X w698149).v463997 = 0 ∧
      w225675 (E.w255346 w683382 f q' w698149 ⊞₂ E.w837242 w683382 X w698149) ≤ E.Z ^ (w568087 + 2) ∧
      (E.w158919 Θ (fun _ => q') w698149 ⊞₂ s • E.w837242 w683382 X w698149).v463997 = 0 ∧
      w225675 (E.w158919 Θ (fun _ => q') w698149 ⊞₂ s • E.w837242 w683382 X w698149) ≤ E.Z ^ (w568087 + 2) := by
  intro w568087
  obtain ⟨cn, hn⟩ := w696611 (L := L) w568087
  refine ⟨cn, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF Θ s w408410 hs1 f w465220
  have hU := (w920300.w566687.v993887 E w683382 m q q' X w698149 w568087 hF).1
  obtain ⟨hm1, w677183, -, w788139, -, w132521, -, -, w847476, -, -, -⟩ := id hF
  have hUp : w369767 (v908891 (fun o b => w698149 b o) (fun o k => E.w377375 w683382 X w698149 k o)) := hU
  have hUT := w369767.v206528 hUp
  have hUT' := w369767.snd hUp
  have w623420 : ∀ b, w369767 (w698149 b) := fun b => w369767.v122109 hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast w677183.trans E.w941426
  have w362475 : ∀ b, E.w323743 m (E.v500975 (w541013.w795044 w683382 f b)) q' := fun b =>
    w813709 (E := E) (w541013.w795044 w683382 f b) (w465220 b) hm1 hmn w677183 w847476
  have w703352 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (E.v500975 (w541013.w795044 w683382 f b)) := fun b =>
    ⟨hm1, hmn, E.g, E.w654594, E.w989337, (w362475 b).2.2.2.1⟩
  have w017821 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.w654594, E.w989337, w408410 b⟩
  have hloc : Loc (fun o k => E.w377375 w683382 X w698149 k o) := hUT'.1
  have w631487 : w521195 (E.w837242 w683382 X w698149) := w386961 hloc
  have hNB : w521195 (E.w255346 w683382 f q' w698149) :=
    w883580.Field.v690086.w858818.w398724 E.w Finset.univ _ fun b => E.ℛ.w252960 (w698149 b) (w703352 b) w847476 (w623420 b)
  have w105442 : w521195 (E.w158919 Θ (fun _ => q') w698149) :=
    w883580.Field.v690086.w858818.w398724 E.w Finset.univ _ fun b => E.ℛ.w252960 (w698149 b) (w017821 b) w847476 (w623420 b)
  have w934791 := w920300.w541013.w346616.w732033.w289769.w363842 E.w.toExt w631487
  have w172686 := w920300.w541013.w346616.w732033.w289769.w363842 E.w.toExt hNB
  have w394628 := w920300.w541013.w346616.w732033.w289769.w363842 E.w.toExt w105442
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w806963 : (1 : ℝ) ≤ E.Z ^ w568087 := one_le_pow₀ w081952
  have w442900 : w225675 (E.w837242 w683382 X w698149) ^ 2 = E.w874025 κ q := by
    rw [show E.w837242 w683382 X w698149 = w851296 E.w.W (fun o k => E.w377375 w683382 X w698149 k o) from rfl,
      w881223 E _ hUT', w541013.w874025, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have w786050 : w225675 (E.w837242 w683382 X w698149) ≤ E.Z ^ w568087 := by
    have h2 : w225675 (E.w837242 w683382 X w698149) ^ 2 ≤ (E.Z ^ w568087) ^ 2 := by
      rw [w442900]; nlinarith
    nlinarith
  have w004334 : w225675 (s • E.w837242 w683382 X w698149) ≤ E.Z ^ w568087 := by
    rw [w903466.w889675]
    have h0 : 0 ≤ w225675 (E.w837242 w683382 X w698149) := w603083 _
    calc (s : ℝ) * w225675 (E.w837242 w683382 X w698149) ≤ 1 * w225675 (E.w837242 w683382 X w698149) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h0
      _ ≤ E.Z ^ w568087 := by rw [one_mul]; exact w786050
  have hnB : w225675 (E.w255346 w683382 f q' w698149) ≤ E.Z ^ (w568087 + 1) :=
    hn E hE m (fun b => E.v500975 (w541013.w795044 w683382 f b)) (fun _ => q') w698149 w788139 w362475 w623420
  have w075696 : w225675 (E.w158919 Θ (fun _ => q') w698149) ≤ E.Z ^ (w568087 + 1) :=
    hn E hE m Θ (fun _ => q') w698149 w788139 (fun b => ⟨hm1, hmn, w677183, w408410 b, w847476⟩) w623420
  have hsum : E.Z ^ (w568087 + 1) + E.Z ^ w568087 ≤ E.Z ^ (w568087 + 2) := by
    have e : E.Z ^ (w568087 + 2) - (E.Z ^ (w568087 + 1) + E.Z ^ w568087) = E.Z ^ w568087 * (E.Z * (E.Z - 1) - 1) := by ring
    have w715732 : (100 : ℝ) ≤ E.Z := E.w472339
    have : 0 ≤ E.Z ^ w568087 * (E.Z * (E.Z - 1) - 1) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [w560912.w115079, w172686, w934791, add_zero]
  · exact (w883580.w175431.w156876 _ _).trans ((add_le_add hnB w786050).trans hsum)
  · rw [w560912.w115079, w560912.w064075, w394628, w934791, mul_zero, add_zero]
  · exact (w883580.w175431.w156876 _ _).trans ((add_le_add w075696 w004334).trans hsum)

end w920300.w601964.w419301

end
