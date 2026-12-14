module
public import P.M45825
public import P.M09036
public import P.M20150
public import P.M69489
public import P.M30314
public import P.M13429
public import P.M85606

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w601964

open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w816982 (E : w541013 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (w683382 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q)
    (w698149 : ι → w131897 → w778835 E.w.D q') (w568087 : ℕ) (hF : E.w820842 w568087 w683382 m q q' X w698149) (Θ : ι → w354910 L) (s : ℝ)
    (w408410 : ∀ b, w354910.w662836 E.g m (Θ b)) (hs : 0 ≤ s) :
    w530770 (E.w837242 w683382 X w698149) (E.w797488 w683382 Θ s X w698149) = s * E.w874025 κ q := by
  have hU := (w920300.w566687.v993887 E w683382 m q q' X w698149 w568087 hF).1
  obtain ⟨hm1, w677183, -, -, -, -, -, -, w847476, -, -, -⟩ := hF
  set T : w131897 → ι → w778835 E.w.D q' := fun o b => w698149 b o with w954161
  set T' : w131897 → κ → w778835 E.w.D q := fun o k => E.w377375 w683382 X w698149 k o with w430161
  have hUp : w369767 (v908891 T T') := hU
  have hUT : w369767 T := w369767.v206528 hUp
  have hUT' : w369767 T' := w369767.snd hUp
  have w623420 : ∀ b, w369767 (w698149 b) := fun b => w369767.v122109 hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast w677183.trans E.w941426
  have w577631 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.w654594, E.w989337, w408410 b⟩
  have w717792 : ∀ b, v050344 T (E.ℛ.w293067 (Θ b) q' (w698149 b)) := by
    intro b g hg
    refine E.ℛ.fix (w698149 b) (w577631 b) w847476 (w623420 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have w037114 : v050344 T (w381257 Finset.univ fun b => E.A • E.ℛ.w293067 (Θ b) q' (w698149 b)) :=
    (w140289 T).1.w381257 fun b _ => (w140289 T).1.smul _ _ (w717792 b)
  have hloc : Loc T' := hUT'.1
  have w786050 : v050344 T' (E.w837242 w683382 X w698149) := w866599 hloc
  have hN : w521195 (E.w837242 w683382 X w698149) := w386961 hloc
  haveI := E.w.toExt.w175832
  have h0 : w530770 (E.w837242 w683382 X w698149) (w381257 Finset.univ fun b => E.A • E.ℛ.w293067 (Θ b) q' (w698149 b)) = 0 :=
    w145035 (w369767.v255836 hUp).symm hN w786050 w037114
  have hn : w225675 (E.w837242 w683382 X w698149) ^ 2 = E.w874025 κ q := by
    rw [show E.w837242 w683382 X w698149 = w851296 E.w.W T' from rfl, w881223 E T' hUT', w874025, Fintype.card_fun,
      Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hu : E.w797488 w683382 Θ s X w698149 =
      s.toNNReal • E.w837242 w683382 X w698149 ⊞₂ w381257 Finset.univ (fun b => E.A • E.ℛ.w293067 (Θ b) q' (w698149 b)) := by
    rw [w797488, w661912]
  rw [hu, w357961.w080701.w115140.w834096, h0, hn, Real.coe_toNNReal _ hs, add_zero]

theorem v388482 (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (r : ℕ) (Θ : ι → w354910 L) (s : ℝ), (∀ b, w354910.w662836 E.g m (Θ b)) → (∀ b, E.w328791 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.v886155 m r q → E.v886155 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → w263970 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → w683382 k = w683382 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      s * E.w874025 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.w837242 w683382 X w698149) (E.S.v885041 (E.w797488 w683382 Θ s X w698149)) := by

  intro w568087 k
  refine ⟨0, 0, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF r Θ s w408410 w528665 hS hS' hr hΘ hsA hβ f hf hd
  have hb := (E.S.v485645.w429547 (E.w837242 w683382 X w698149) (E.w797488 w683382 Θ s X w698149)).1
  have hloc : Loc (fun o k => E.w377375 w683382 X w698149 k o) :=
    (w920300.w566687.v993887 E w683382 m q q' X w698149 w568087 hF).1.1.comp Prod.snd
  have hN : w521195 (E.w837242 w683382 X w698149) := w386961 hloc
  have hm := w920300.w541013.w346616.w732033.w289769.w363842 E.w.toExt hN
  have w814361 : 0 < E.g.β := E.g.w751549
  rw [w920300.w541013.w346616.w732033.w289769.w092284 E.w.toExt hm,
    w816982 E w683382 m q q' X w698149 w568087 hF Θ s w408410 (by linarith)] at hb
  have hz : (0 : ℝ) < E.Z := by linarith [E.w472339]
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  linarith

end w920300.w601964

end
