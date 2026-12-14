module
public import P.M45825
public import P.M09036
public import P.M07352
public import P.M20150
public import P.M83736
public import P.M35002
public import P.M03106

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w566687.w597828.w543356

open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w996297 : ∀ w568087 : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (Θ : ι → w354910 L) (s : ℝ), (∀ b, w354910.w662836 E.g m (Θ b)) → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : w354910 L) (k₁ : κ), E.w323743 m a q →
      -(E.sc.e * E.sc.T ^ 2) ≤ w530770 (E.ℛ.w293067 a q (X k₁)) (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
          (s / E.A).toNNReal • E.w837242 w683382 X w698149) := by
  intro w568087
  refine ⟨w568087 + 1, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF Θ s w408410 hsA _ a k₁ w604799
  classical
  haveI := E.w.w175832
  obtain ⟨hU, w990265⟩ := v993887 E w683382 m q q' X w698149 w568087 hF
  obtain ⟨_, _, w141772, _, _, w132521, _, w665042, w901459, _, _, _⟩ := hF
  set k := w683382 k₁ with hk
  let Ab : w131897 → (κ → w778835 E.w.D q) := fun o j => E.w377375 w683382 X w698149 j o
  let T : w131897 → w778835 E.w.D q' × (κ → w778835 E.w.D q) := fun o => (w698149 k o, Ab o)
  let T' : w131897 → ({b // b ≠ k} → w778835 E.w.D q') := fun o b => w698149 b.1 o
  let e₁ : (ι → w778835 E.w.D q') × (κ → w778835 E.w.D q) ≃
      (w778835 E.w.D q' × ({b // b ≠ k} → w778835 E.w.D q')) × (κ → w778835 E.w.D q) :=
    Equiv.prodCongr (Equiv.piSplitAt k (fun _ => w778835 E.w.D q')) (Equiv.refl _)
  let e₂ : (w778835 E.w.D q' × ({b // b ≠ k} → w778835 E.w.D q')) × (κ → w778835 E.w.D q) ≃
      (w778835 E.w.D q' × (κ → w778835 E.w.D q)) × ({b // b ≠ k} → w778835 E.w.D q') :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm)
  have w414016 : w369767 (v908891 T T') := by
    have h := w063112.w523873 hU (e₁.trans e₂)
    convert h using 1
    funext o
    rfl
  have hUX : w369767 (fun o k' => X k' o) := w063112.w812984 (E' := fun o b => w698149 b o) w141772
  have w349065 : w369767 (fun o b => w698149 b o) := w063112.w949131 (E := fun o k' => X k' o) w141772
  have w399732 : w369767 (X k₁) := ((w834876 (E := fun k' => X k')).1 hUX).1 k₁
  have w623420 : ∀ b, w369767 (w698149 b) := ((w834876 (E := fun b => w698149 b)).1 w349065).1
  have w154369 : Loc Ab := (w063112.w949131 (E := fun o b => w698149 b o) hU).1
  have w553500 : w733139 E.w E.sc E.w229224 E.B m a := ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  have w017821 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (Θ b) := fun b =>
    ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w408410 b⟩
  set x := E.ℛ.w293067 a q (X k₁) with hx
  set t : ℝ≥0 := (s / E.A).toNNReal with ht
  set x' := t • E.w837242 w683382 X w698149 with hx'
  set u' := w381257 (Finset.univ.filter fun b => b ≠ k) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) with hu'
  have w029736 : w704569 (X k₁) T := by
    intro ω ω' h
    apply (w990265 k₁).1 ω ω'
    have h1 : w698149 k ω = w698149 k ω' := congrArg Prod.fst h
    have h2 : Ab ω = Ab ω' := congrArg Prod.snd h
    exact Prod.ext h1 (congrFun h2 k₁)
  have w074880 : w704569 Ab T := fun ω ω' h => congrArg Prod.snd h
  have hxF : v050344 T x := (E.ℛ.fix (X k₁) w553500 w665042 w399732).mono w029736
  have w254376 : w521195 x := E.ℛ.w252960 (X k₁) w553500 w665042 w399732
  have w786050 : E.w837242 w683382 X w698149 = w851296 E.w.W Ab := rfl
  have w895565 : v050344 T x' := by
    have h0 : v050344 T (E.w837242 w683382 X w698149) := by rw [w786050]; exact (w866599 w154369).mono w074880
    intro g hg
    rw [hx', smul_comm, h0 g hg]
  have w832026 : w521195 x' := by rw [hx', w786050]; exact (w386961 w154369).smul t
  have w959069 : v050344 T' u' := by
    refine w883580.Field.v690086.w993584.w088508.w185167 E.w _ fun b hb => ?_
    refine (E.ℛ.fix (w698149 b) (w017821 b) w901459 (w623420 b)).mono ?_
    intro ω ω' h
    exact congrFun h ⟨b, (Finset.mem_filter.1 hb).2⟩
  have w909123 : w521195 u' :=
    w883580.Field.v690086.w993584.w088508.w398724 E.w _ fun b _ => E.ℛ.w252960 (w698149 b) (w017821 b) w901459 (w623420 b)
  have w036517 : v050344 T' (0 : E.w.W.M.F) := by
    have h := w883580.Field.v690086.w993584.w088508.w185167 (Z := T') E.w (∅ : Finset ι)
      (u := fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) (fun b hb => absurd hb (Finset.notMem_empty b))
    simpa [w381257] using h
  have w459418 : w521195 (0 : E.w.W.M.F) := w357961.w080701.w368836.w019281
  have hsplit := (w297391 E.w w414016 hxF w895565 w036517 w959069 w254376 w832026 w459418 w909123).2
  rw [w357961.w903466.w360789, w357961.w903466.w468558, add_zero] at hsplit
  have hgoal : w530770 x (u' ⊞₂ x') = ↑t * w530770 x (w851296 E.w.W Ab) := by
    rw [w357961.w903466.w661912, hsplit, hx', w786050, w357961.w903466.w659468]
  rw [hgoal]
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w279836 : H Ab ≤ E.sc.T ^ 2 := by
    have h1 : H Ab ≤ Real.log (Fintype.card (κ → w778835 E.w.D q)) := w883580.w340130 w154369
    have h2 : Real.log (Fintype.card (κ → w778835 E.w.D q)) = E.w874025 κ q := by
      simp only [w541013.w874025, w778835, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    have h3 : E.Z ^ w568087 ≤ E.sc.T :=
      (pow_le_pow_right₀ w081952 (Nat.le_succ w568087)).trans hE.2.1
    have h4 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    linarith
  have hN := w920300.v476373.w874615.w817524 E.ℛ hc1 w553500 w665042 w399732 w154369 w279836
  have w846707 : (0 : ℝ) ≤ t := t.2
  have w038255 : (t : ℝ) ≤ 1 := by
    rw [ht, Real.coe_toNNReal']
    exact max_le (div_le_one_of_le₀ hsA (NNReal.coe_nonneg _)) zero_le_one
  have w251178 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.w126749.le (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hN w846707
  have w911673 := mul_le_mul_of_nonneg_right w038255 w251178
  nlinarith

end w920300.w566687.w597828.w543356

end
