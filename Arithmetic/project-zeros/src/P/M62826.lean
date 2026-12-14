module

public import P.M45825
public import P.M20150
public import P.M07352
public import P.M55734
public import P.M00967
public import P.M52545
public import P.M19620
public import P.M10674
public import P.M30314
public import P.M74183

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w566687

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w330322

theorem w784502 (w : v690086.w178017 L) {Γ Δ : Type} {Y : w131897 → Γ} {Z : w131897 → Δ} (h : w704569 Y Z)
    {y : w.W.M.F} (hy : v050344 Y y) : v050344 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem w751961 (w : v690086.w178017 L) : w521195 (0 : w.W.M.F) := by
  have h0 : w521195 (w851296 w.W (fun _ : w131897 => ())) := w386961 ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.w038301).2.2 0 _ h0
  rwa [w903466.v720974] at this

theorem w774421 (w : v690086.w178017 L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, w521195 (u i)) :
    w521195 (w381257 s u) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => exact w751961 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.w038301).2.1 _ _ (hu a) ih

theorem w834225 (w : v690086.w178017 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : w131897 → Γ} {T' : w131897 → Δ}
    (hT : w369767 (v908891 T T')) {a b r : w.W.M.F} (ha : v050344 T a) (hb : v050344 T b) (hr : v050344 T' r) (haN : w521195 a)
    (w369194 : w521195 b) (hrN : w521195 r) : dist (a ⊞₂ r) (b ⊞₂ r) = dist a b := by
  have h1 := (w297391 w hT ha hb hr hr haN w369194 hrN hrN).2
  have h2 := (w297391 w hT ha ha hr hr haN haN hrN hrN).2
  have h3 := (w297391 w hT hb hb hr hr w369194 w369194 hrN hrN).2
  have e1 := w903466.v758105 (a ⊞₂ r) (b ⊞₂ r)
  have e2 := w903466.v758105 a b
  have w674330 := w903466.w206583 (a ⊞₂ r)
  have w399631 := w903466.w206583 (b ⊞₂ r)
  have w514551 := w903466.w206583 a
  have w532452 := w903466.w206583 b
  have hsq : dist (a ⊞₂ r) (b ⊞₂ r) ^ 2 = dist a b ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

end w330322

open w330322

theorem move : ∀ w568087 : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (Θ : ι → w354910 L) (s : ℝ), (∀ b, w354910.w662836 E.g m (Θ b)) → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      dist (E.w797488 w683382 Θ s X w698149)
        (E.A • (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁) ⊞₂
          (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
            (s / E.A).toNNReal • E.w837242 w683382 X w698149))) ≤ 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
  intro w568087
  refine ⟨w568087 + 1, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF Θ s w408410 hΘ hsA w761064 k₁
  obtain ⟨hU, w774620⟩ := v993887 E w683382 m q q' X w698149 w568087 hF
  obtain ⟨w984185, hpr, -⟩ := w774620 k₁
  obtain ⟨hm1, w677183, w040044, -, -, w119781, -, w223311, w847476, -, -, -⟩ := hF
  set b₀ := w683382 k₁ with hb₀
  set w335606 : w131897 → κ → w778835 E.w.D q := fun o k => E.w377375 w683382 X w698149 k o with w155338
  set T : w131897 → w778835 E.w.D q' × (κ → w778835 E.w.D q) := v908891 (w698149 b₀) w335606 with hT
  set T' : w131897 → {b // b ≠ b₀} → w778835 E.w.D q' := fun o b => w698149 b.1 o with hT'
  have w802095 : w369767 (v908891 T T') := by
    let e : (ι → w778835 E.w.D q') × (κ → w778835 E.w.D q) ≃
        (w778835 E.w.D q' × (κ → w778835 E.w.D q)) × ({b // b ≠ b₀} → w778835 E.w.D q') :=
      { toFun := fun p => ((p.1 b₀, p.2), fun b => p.1 b.1)
        invFun := fun r => (fun b => if h : b = b₀ then r.1.1 else r.2 ⟨b, h⟩, r.1.2)
        left_inv := fun p => by
          refine Prod.ext (funext fun b => ?_) rfl
          by_cases h : b = b₀
          · subst h; simp
          · simp [h]
        right_inv := fun r => by
          refine Prod.ext (Prod.ext (by simp) rfl) (funext fun b => ?_)
          simp [b.2] }
    exact w063112.w523873 hU e
  have hUT : w369767 T := w369767.v206528 w802095
  have hUT' : w369767 T' := w369767.snd w802095
  have w081503 : w369767 (w698149 b₀) := w369767.v206528 hUT
  have w129980 : w369767 w335606 := w369767.snd hUT
  have w349065 : w369767 (fun o b => w698149 b o) := w369767.v206528 hU
  have w623420 : ∀ b, w369767 (w698149 b) := fun b => w369767.v122109 w349065 b
  have w236637 : w369767 (fun o k => X k o) := w369767.v206528 w040044
  have w978409 : w369767 (X k₁) := (w834876.1 w236637).1 k₁
  have hmn : m ≤ E.sc.n := by exact_mod_cast w677183.trans E.w941426
  have w577631 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.w654594, E.w989337, w408410 b⟩
  have hfB : w704569 (w698149 b₀) T := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    exact h1
  have w085801 : w704569 w335606 T := by
    intro ω ω' h
    have h1 := congrArg Prod.snd h
    exact h1
  have hfK : w704569 (X k₁) T := by
    intro ω ω' h
    apply w984185 ω ω'
    exact Prod.ext (hfB ω ω' h) (congrFun (w085801 ω ω' h) k₁)
  have hfR : ∀ b, b ≠ b₀ → w704569 (w698149 b) T' := fun b hb ω ω' h => congrFun h ⟨b, hb⟩
  set x := E.ℛ.w293067 (Θ b₀) q' (w698149 b₀) with hx
  set y := E.ℛ.w293067 (Θ b₀) q (X k₁) with hy
  set t := (s / E.A).toNNReal • E.w837242 w683382 X w698149 with ht
  set w433116 := w381257 (Finset.univ.filter fun b => b ≠ b₀) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) with w220781
  have hxF : v050344 T x := w784502 E.w hfB (E.ℛ.fix (w698149 b₀) (w577631 b₀) w847476 w081503)
  have w726112 : v050344 T y := w784502 E.w hfK (E.ℛ.fix (X k₁) (w577631 b₀) w223311 w978409)
  have w786050 : v050344 T (E.w837242 w683382 X w698149) := w784502 E.w w085801 (w866599 w129980.1)
  have htF : v050344 T t := (w140289 T).1.smul _ _ w786050
  have w461320 : v050344 T' w433116 := (w140289 T').1.w381257 fun b hb =>
    w784502 E.w (hfR b (Finset.mem_filter.1 hb).2) (E.ℛ.fix (w698149 b) (w577631 b) w847476 (w623420 b))
  have w804173 : v050344 T' (0 : E.w.W.M.F) := (w140289 T').1.zero
  have w254376 : w521195 x := E.ℛ.w252960 (w698149 b₀) (w577631 b₀) w847476 w081503
  have w328037 : w521195 y := E.ℛ.w252960 (X k₁) (w577631 b₀) w223311 w978409
  have w187204 : w521195 t := (w386961 w129980.1 : w521195 (E.w837242 w683382 X w698149)).smul _
  have hrN : w521195 w433116 := w774421 E.w _ _ fun b => E.ℛ.w252960 (w698149 b) (w577631 b) w847476 (w623420 b)
  have w459418 : w521195 (0 : E.w.W.M.F) := w751961 E.w
  have hP : (x ⊞₂ w433116) ⊞₂ t = (x ⊞₂ t) ⊞₂ w433116 := by
    have h := (w297391 E.w w802095 hxF htF w461320 w804173 w254376 w187204 hrN w459418).1
    rwa [w360789, w360789] at h
  have hQ : y ⊞₂ (w433116 ⊞₂ t) = (y ⊞₂ t) ⊞₂ w433116 := by
    have h := (w297391 E.w w802095 w726112 htF w804173 w461320 w328037 w187204 w459418 hrN).1
    rwa [w360789, w305512, w661912 t w433116] at h
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w814361 : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)]
  have w671926 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := w814361.le.trans w761064
  have w890153 : s.toNNReal = E.A * (s / E.A).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 w671926.le)]
    field_simp
  have hu : E.w797488 w683382 Θ s X w698149 = E.A • ((x ⊞₂ w433116) ⊞₂ t) := by
    have w627888 : (Finset.univ : Finset ι) = insert b₀ (Finset.univ.filter fun b => b ≠ b₀) := by
      ext b; by_cases h : b = b₀ <;> simp [h]
    have hnot : b₀ ∉ Finset.univ.filter fun b => b ≠ b₀ := by simp
    have hsplit : w381257 Finset.univ (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) = x ⊞₂ w433116 := by
      rw [w627888]
      exact w920300.v476373.w665105 w349065 _ (fun b => E.ℛ.w252960 (w698149 b) (w577631 b) w847476 (w623420 b))
        (fun b => E.ℛ.fix (w698149 b) (w577631 b) w847476 (w623420 b)) hnot
    rw [w541013.w797488, show w381257 Finset.univ (fun b => E.A • E.ℛ.w293067 (Θ b) q' (w698149 b)) =
        E.A • w381257 Finset.univ (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) from (w883580.w024786 _ _ _).symm,
      hsplit, w890153, ← smul_smul, w658576 E.A (x ⊞₂ w433116) t, ht]
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hH : H w335606 ≤ E.sc.T ^ 2 := by
    have w523757 : H w335606 = E.w874025 κ q := by
      rw [w369767.H w129980, w541013.w874025, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    rw [w523757]
    calc E.w874025 κ q ≤ E.Z ^ w568087 := w119781
      _ ≤ E.Z ^ (w568087 + 1) := pow_le_pow_right₀ w081952 (by omega)
      _ ≤ E.sc.T := hE.2.1
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have w411594 : ∀ τ j μ, Θ b₀ τ j μ ≤ (s / E.A).toNNReal := by
    intro τ j μ
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hs0 w671926.le), le_div_iff₀ w671926]
    linarith [hΘ b₀ τ j μ]
  have hs1 : (s / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact (div_le_one w671926).2 hsA
  have w713911 : v780494 (fun o => E.w.w623945 1 (X k₁) o ≠
      1 * E.w.w623945 1 (w698149 b₀) o + (fun z : κ → w778835 E.w.D q => w136914 (E.w.v072991 1) (z k₁)) (w335606 o)) ≤
      E.sc.τ / 8 := by
    have he : (fun o => E.w.w623945 1 (X k₁) o ≠
        1 * E.w.w623945 1 (w698149 b₀) o + (fun z : κ → w778835 E.w.D q => w136914 (E.w.v072991 1) (z k₁)) (w335606 o)) =
        (fun o => E.w.w623945 1 (X k₁) o ≠ E.w.w623945 1 (w698149 b₀) o + E.w.w623945 1 (E.w377375 w683382 X w698149 k₁) o) := by
      funext o
      rw [one_mul]
    rw [he]
    linarith [E.sc.w282656]
  have w800729 := w920300.v476373.w851863 E.ℛ hc1 (w577631 b₀) w847476 w223311 hUT w978409 hH w411594 hs1 1
    (Or.inl rfl) (fun z : κ → w778835 E.w.D q => w136914 (E.w.v072991 1) (z k₁)) w713911
  have w944743 : v050344 T (x ⊞₂ t) := (w140289 T).1.box _ hxF _ htF
  have w344006 : v050344 T (y ⊞₂ t) := (w140289 T).1.box _ w726112 _ htF
  have w094901 : w521195 (x ⊞₂ t) := (E.w.toExt.w038301).2.1 _ _ w254376 w187204
  have w978284 : w521195 (y ⊞₂ t) := (E.w.toExt.w038301).2.1 _ _ w328037 w187204
  have hd : dist ((x ⊞₂ t) ⊞₂ w433116) ((y ⊞₂ t) ⊞₂ w433116) = dist (x ⊞₂ t) (y ⊞₂ t) :=
    w834225 E.w w802095 w944743 w344006 w461320 w094901 w978284 hrN
  have key : dist (E.A • ((x ⊞₂ w433116) ⊞₂ t)) (E.A • (y ⊞₂ (w433116 ⊞₂ t))) ≤
      3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
    rw [w903466.w889043, hP, hQ, hd, dist_comm]
    calc (E.A : ℝ) * dist (y ⊞₂ t) (x ⊞₂ t) ≤ E.A * (3 * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul_of_nonneg_left w800729 E.A.coe_nonneg
      _ = 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by ring
  rw [hu]
  exact key

end w920300.w566687

end
