module

public import P.M21289
public import P.M09036
public import P.M22112
public import P.M20150
public import P.M07352
public import P.M69489
public import P.M95133
public import P.M56326
public import P.M23469
public import P.M30314
public import P.M13429
public import P.M68071
public import P.M62551
public import P.M72875
public import P.M19620
public import P.M93060

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w033922

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem split (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ f : κ → w541013.w263970 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → w683382 k = w683382 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.w454603 (w541013.w795044 w683382 f b) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.v886155 m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      w530770 (E.w255346 w683382 f q' w698149 ⊞₂ E.w837242 w683382 X w698149) (E.w343060 w683382 N X w698149) ≤ E.w874025 κ q + (E.Z ^ k)⁻¹ := by
  intro w568087 k
  obtain ⟨k', c₁, h₁⟩ := w541013.w922576 (L := L) w568087 k
  obtain ⟨c₂, h₂⟩ := w541013.w219536 hH k'
  obtain ⟨c₃, h₃⟩ := w541013.w033484 (L := L) w568087
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF f hf hd r N ht hr hS hq hN
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have w530396 : E.v364617 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hU := (w920300.w566687.v993887 E w683382 m q q' X w698149 w568087 hF).1
  obtain ⟨hm1, w677183, -, w788139, -, -, w681019, -, w847476, -, -, -⟩ := hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast w677183.trans E.w941426
  have w922698 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w595136 : N ≠ 0 := by
    rintro rfl
    exact NeZero.ne q' (by rw [hq, zero_mul])
  haveI : NeZero N := ⟨w595136⟩
  set T : w131897 → ι → w778835 E.w.D q' := fun o b => w698149 b o with w954161
  set T' : w131897 → κ → w778835 E.w.D q := fun o k => E.w377375 w683382 X w698149 k o with w430161
  set V : w131897 → ι → w778835 E.w.D N := fun o b => w909024 (E.w.v072991 1) N (E.w.w623945 1 (w698149 b) o) with w885043
  have hUp : w369767 (v908891 T T') := hU
  have hUT : w369767 T := w369767.v206528 hUp
  have hUT' : w369767 T' := w369767.snd hUp
  have w623420 : ∀ b, w369767 (w698149 b) := fun b => w369767.v122109 hUT b
  have w472839 := w376515.w130595 E w698149 hUT r N hq hN
  have hUV : w369767 V := w369767.snd w472839
  have w778637 : w704569 V T := by
    intro ω ω' h
    funext b
    have hb : w698149 b ω = w698149 b ω' := congrFun h b
    simp only [w885043]
    change w909024 (E.w.v072991 1) N (w136914 (E.w.v072991 1) (w698149 b ω)) = w909024 (E.w.v072991 1) N (w136914 (E.w.v072991 1) (w698149 b ω'))
    rw [hb]
  set G : ι → w541013.w263970 L := fun b => w541013.w795044 w683382 f b with w281082
  have hG : ∀ b τ j, G b τ j ≤ m := by
    intro b τ j
    show ∑ k ∈ Finset.univ.filter (fun k => w683382 k = b), f k τ j ≤ m
    by_cases h0 : ∃ k₀ ∈ Finset.univ.filter (fun k => w683382 k = b), f k₀ τ j ≠ 0
    · obtain ⟨k₀, hk₀, w713276⟩ := h0
      rw [Finset.sum_eq_single_of_mem k₀ hk₀ fun k hk w058584 => ?_]
      · exact hf k₀ τ j
      · have e1 := (Finset.mem_filter.1 hk).2
        have e2 := (Finset.mem_filter.1 hk₀).2
        exact hd k₀ k (Ne.symm w058584) (e2.trans e1.symm) τ j w713276
    · push_neg at h0
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
  have w363919 : ∀ b, E.w323743 m (E.v500975 (G b)) q' := fun b => E.w813709 (G b) (hG b) hm1 hmn w677183 w847476
  have w577631 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (E.v500975 (G b)) :=
    fun b => ⟨hm1, hmn, E.g, E.w654594, E.w989337, (w363919 b).2.2.2.1⟩
  have w054073 : ∀ b, E.w740982 (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) = E.v500975 (G b) := by
    intro b
    funext τ k μ
    simp only [w541013.w740982, w541013.v500975]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have w918993 : ∀ b, E.w328791 m r (E.Z ^ k')⁻¹ (E.v500975 (G b)) := by
    intro b
    have h := h₂ E w463963 m r (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) (G b) hm1 w677183 hmn hr (hG b)
      (by rw [w054073]; exact (w363919 b).2.2.2.1) (by rw [w054073]; intro _ _ _; exact le_rfl) (ht b)
    rwa [w054073] at h
  have w717792 : ∀ b, v050344 T (E.ℛ.w293067 (E.v500975 (G b)) q' (w698149 b)) := by
    intro b g hg
    refine E.ℛ.fix (w698149 b) (w577631 b) w847476 (w623420 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have w410755 : v050344 T (E.w255346 w683382 f q' w698149) := (w140289 T).1.w381257 fun b _ => w717792 b
  have w133564 := w883580.Field.Ext.w038301 E.w.toExt
  have w032601 : w848504 {x : E.w.W.M.F | w521195 x} := ⟨by
      have h0 := w386961 (W := E.w.W) (Loc.w966344 hUT'.1 (Z' := fun _ : w131897 => ()) (fun _ _ _ => rfl))
      rwa [w246748] at h0, fun c x hx => w133564.2.2 c x hx, fun x hx y hy => w133564.2.1 x y hx hy⟩
  have w328037 : w521195 (E.w255346 w683382 f q' w698149) :=
    w032601.w381257 fun b _ => E.ℛ.w252960 (w698149 b) (w577631 b) w847476 (w623420 b)
  have w786050 : v050344 T' (E.w837242 w683382 X w698149) := w866599 hUT'.1
  have hAN : w521195 (E.w837242 w683382 X w698149) := w386961 hUT'.1
  have w663476 : v050344 T (w851296 E.w.W V) := v050344.mono (w866599 hUV.1) w778637
  have w805796 : w521195 (w851296 E.w.W V) := w386961 hUV.1
  have w418712 : w357961.w080701.Indep V T' := (w369767.v255836 hUp).mono w778637 (fun _ _ h => h)
  have w804405 : E.w343060 w683382 N X w698149 = w851296 E.w.W V ⊞₂ E.w837242 w683382 X w698149 := (w878789 (W := E.w.W) w418712).1
  have hsplit := w920300.w566687.w297391 E.w hUp w410755 w663476 w786050 w786050 w328037 w805796 hAN hAN
  have hnA : w530770 (E.w837242 w683382 X w698149) (E.w837242 w683382 X w698149) = E.w874025 κ q := by
    rw [w206583, show E.w837242 w683382 X w698149 = w851296 E.w.W T' from rfl, w541013.w881223 E T' hUT',
      w541013.w874025, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have w491809 : Real.log (Fintype.card (ι → w778835 E.w.D N)) ≤ E.Z ^ w568087 := by
    refine le_trans ?_ w681019
    rw [w541013.w874025, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow, ← mul_assoc]
    have w854262 : (N : ℝ) ≤ q' := by
      rw [hq]
      exact_mod_cast Nat.le_mul_of_pos_right N (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.P)) r)
    have hN1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero w595136
    gcongr
  have w869904 : w225675 (w851296 E.w.W V) ≤ E.Z ^ w568087 := by
    have h2 := w541013.w881223 E V hUV
    have hp : (1 : ℝ) ≤ E.Z ^ w568087 := one_le_pow₀ w922698
    have h0 := w603083 (w851296 E.w.W V)
    nlinarith
  have w543532 : E.v970510 (w851296 E.w.W V) := by
    have h := h₃ E w530396 (ν := Empty) (μ := Unit) m (fun _ => 0) (fun _ => 1) (fun _ _ => 0)
      (fun _ => ι → w778835 E.w.D N) (fun _ => V) (fun _ => 0) (fun _ => 1)
      (by simp only [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ w922698)
      (fun e => e.elim) (fun e => e.elim) (fun _ => hUV) (fun _ => w491809) (fun e => e.elim) (fun _ => le_rfl)
    simpa [Finset.univ_eq_empty, Finset.univ_unique] using h
  have w008504 := h₁ E w371426 (ν := ι) m r (fun b => E.v500975 (G b)) (fun _ => q') w698149 (fun b => E.v163401 r (w698149 b)) V
    (w851296 E.w.W V) w788139 w677183 hr w363919 w918993 (fun _ => hS) hUT w472839
    (fun b => by rw [w181844.w206529 (fun o h => h rfl)]; linarith [E.sc.w282656]) w543532 w869904
    (w866599 hUV.1)
  have w418967 := E.S.res.w191662 (E.w255346 w683382 f q' w698149) (w851296 E.w.W V)
  rw [w804405, hsplit.2, hnA]
  have : w530770 (E.w255346 w683382 f q' w698149) (w851296 E.w.W V) ≤ (E.Z ^ k)⁻¹ := w418967.trans w008504
  linarith

end w920300.w033922

end
