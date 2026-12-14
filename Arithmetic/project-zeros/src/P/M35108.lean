module

public import P.M21289
public import P.M09036
public import P.M25875
public import P.M11702
public import P.M27845
public import P.M21725
public import P.M52599
public import P.M32113
public import P.M94378
public import P.M62551
public import P.M12605

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300.w033922.w142698

open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field

theorem w377017 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w185167 {K : Type} [Field K] {W : w058570 K} {Γ σ : Type} {Z : w131897 → Γ} (s : Finset σ)
    {u : σ → W.M.F} (hu : ∀ i, v050344 Z (u i)) : v050344 Z (w381257 s u) := by
  unfold w381257
  induction s.toList with
  | nil => intro g _; exact w834850 g
  | cons i l ih =>
    intro g hg
    simp only [List.map_cons, List.foldr_cons]
    rw [w497732, hu i g hg, ih g hg]

def w609213 {ι κ : Type} (w683382 : κ → ι) (Γ Δ : Type) :
    (κ → Γ) × (ι → Δ) ≃ ∀ b : ι, Δ × ({k // w683382 k = b} → Γ) where
  toFun p b := (p.2 b, fun k => p.1 k.1)
  invFun g := (fun k => (g (w683382 k)).2 ⟨k, rfl⟩, fun b => (g b).1)
  left_inv _ := rfl
  right_inv g := by
    funext b
    refine Prod.ext rfl ?_
    funext ⟨k, hk⟩
    subst hk
    rfl

def w350433 {ι κ : Type} (w683382 : κ → ι) (Γ : Type) : (∀ b : ι, {k // w683382 k = b} → Γ) ≃ (κ → Γ) where
  toFun g k := g (w683382 k) ⟨k, rfl⟩
  invFun h _ k := h k.1
  left_inv g := by
    funext b ⟨k, hk⟩
    subst hk
    rfl
  right_inv _ := rfl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w797064 (w : v690086.w178017 L) {x y : w.W.M.F} (hx : w521195 x) (hy : w521195 y) : w521195 (x ⊞₂ y) := by
  have := v690086.w858818.w398724 w Finset.univ ![x, y] (fun i => by fin_cases i <;> simpa)
  simpa [w441121] using this

variable (E : w541013 L)

theorem w425339 (f : w541013.w263970 L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) :
    E.v500975 f τ i μ = 0 ∨ E.v500975 f τ i μ = 1 := by
  by_cases h : ∃ j < E.w646443, μ ∈ E.w317654 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [w541013.w098739.w088656 E f hj hμ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    exact Or.inl (w541013.w098739.w123567 E f h)

theorem w351502 {f f' : w541013.w263970 L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0)
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) : (E.v500975 f τ i μ : ℝ) * E.v500975 f' τ i μ = 0 := by
  by_cases h : ∃ j < E.w646443, μ ∈ E.w317654 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [w541013.w098739.w088656 E f hj hμ, w541013.w098739.w088656 E f' hj hμ]
    by_cases hf : f τ j = 0
    · simp [hf]
    · simp [hd τ j hf]
  · push_neg at h
    simp [w541013.w098739.w123567 E f h]

theorem w695820 (m : ℕ) {f f' : w541013.w263970 L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0) :
    w979548 m (E.v500975 f) (E.v500975 f') = 0 := by
  unfold w979548
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold w081091
  simp [w351502 E hd τ]

theorem w702492 {κ : Type} (s : Finset κ) (f : κ → w541013.w263970 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    (∀ k ∈ s, f k τ j = 0) ∨ ∃ k₀ ∈ s, ∀ k ∈ s, k ≠ k₀ → f k τ j = 0 := by
  by_cases h : ∃ k₀ ∈ s, f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, w713276⟩ := h
    exact Or.inr ⟨k₀, hk₀, fun k hk w058584 => hd k₀ hk₀ k hk (Ne.symm w058584) τ j w713276⟩
  · push_neg at h
    exact Or.inl h

theorem w888790 {κ : Type} (s : Finset κ) (f : κ → w541013.w263970 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) {m : ℕ}
    (hf : ∀ k τ j, f k τ j ≤ m) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : ∑ k ∈ s, f k τ j ≤ m := by
  rcases w702492 s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
  · rw [Finset.sum_eq_zero h0]
    exact Nat.zero_le _
  · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h)]
    exact hf _ _ _

theorem w501685 {κ : Type} (s : Finset κ) (f : κ → w541013.w263970 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) :
    E.v500975 (fun τ j => ∑ k ∈ s, f k τ j) = ∑ k ∈ s, E.v500975 (f k) := by
  funext τ i μ
  simp only [Finset.sum_apply]
  by_cases h : ∃ j < E.w646443, μ ∈ E.w317654 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [w541013.w098739.w088656 E _ hj hμ,
      Finset.sum_congr rfl fun k _ => w541013.w098739.w088656 E (f k) hj hμ]
    rcases w702492 s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
    · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun k hk => by simp [h0 k hk]]
      simp
    · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k hk w058584 => by simp [h0 k hk w058584]) (fun h => absurd hk₀ h)]
  · push_neg at h
    rw [w541013.w098739.w123567 E _ h]
    exact (Finset.sum_eq_zero fun k _ => w541013.w098739.w123567 E (f k) h).symm

end w920300.w033922.w142698

namespace w920300.w033922

open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field w142698

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v908000 (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ f : κ → w541013.w263970 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → w683382 k = w683382 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      dist (w381257 Finset.univ (fun k₁ => E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) ⊞₂ E.w837242 w683382 X w698149)
        (E.w255346 w683382 f q' w698149 ⊞₂ E.w837242 w683382 X w698149) ≤ (E.Z ^ k)⁻¹ := by
  intro w568087 k
  refine ⟨4 * w568087 + k + 4, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF f hf hd
  obtain ⟨hm1, w677183, hU, -, w275217, -, -, hq, hq', w985840, -, -⟩ := hF
  haveI : E.w.W.IsDense := E.w.toExt.w175832
  have hcR : 4 * w568087 + k + 4 ≤ E.w229224 := hE.1
  have hZT : E.Z ^ (4 * w568087 + k + 4) ≤ E.sc.T := hE.2.1
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hmn : m ≤ E.sc.n := by exact_mod_cast w677183.trans E.w941426
  have w123776 : ∀ g : w541013.w263970 L, (∀ τ j, g τ j ≤ m) → w733139 E.w E.sc E.w229224 E.B m (E.v500975 g) :=
    fun g hg => ⟨hm1, hmn, E.g, E.w654594, E.w989337, w541013.w481474.w680212 E hg⟩
  have hdb : ∀ b, ∀ k ∈ Finset.univ.filter (fun k => w683382 k = b),
      ∀ k' ∈ Finset.univ.filter (fun k => w683382 k = b), k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 := by
    intro b k hk k' hk' w713276
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact hd k k' w713276 (hk.trans hk'.symm)
  have hsum : ∀ b, (∑ k : {k // w683382 k = b}, E.v500975 (f k.1)) = E.v500975 (w541013.w795044 w683382 f b) := by
    intro b
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => w683382 k = b) (fun k => by simp) (fun k => E.v500975 (f k))]
    exact (w501685 E _ f (hdb b)).symm
  have w555678 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (∑ k : {k // w683382 k = b}, E.v500975 (f k.1)) := by
    intro b
    rw [hsum b]
    exact w123776 _ fun τ j => w888790 _ f (hdb b) hf τ j
  have w180398 : E.Z ^ w568087 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ E.Z ^ w568087 := by positivity
    have h4 : (E.Z ^ w568087) ^ 4 ≤ E.sc.T := by
      calc (E.Z ^ w568087) ^ 4 = E.Z ^ (4 * w568087) := by rw [← pow_mul, mul_comm]
        _ ≤ E.Z ^ (4 * w568087 + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ E.sc.T := hZT
    have w033666 : ((E.Z ^ w568087) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ = E.Z ^ w568087 := Real.pow_rpow_inv_natCast h0 (by norm_num)
    calc E.Z ^ w568087 = ((E.Z ^ w568087) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := w033666.symm
      _ ≤ E.sc.T ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = E.sc.T ^ (1 / 4 : ℝ) := by norm_num
  have hcard : ∀ b, (Fintype.card {k // w683382 k = b} : ℝ) ≤ E.sc.T ^ (1 / 4 : ℝ) := fun b =>
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) (w275217.trans w180398)
  have w349542 : (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 8 := by
    have : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) * q' := by positivity
    linarith
  have hY : w369767 fun o (b : ι) => ((w698149 b o, fun k : {k // w683382 k = b} => X k.1 o) :
      w778835 E.w.D q' × ({k // w683382 k = b} → w778835 E.w.D q)) :=
    w063112.w523873 hU (w609213 w683382 _ _)
  obtain ⟨w623420, w413901⟩ := w834876.mp hY
  have w386619 : w380137 X := (w834876.mp (w063112.w812984 hU)).2
  have w123109 : ∀ k, w369767 (X k) := (w834876.mp (w063112.w812984 hU)).1
  have w755456 : ∀ b, w369767 (w698149 b) := fun b => w063112.w812984 (w623420 b)
  have w896133 := fun b => E.ℛ.v908000 (κ := {k // w683382 k = b}) (m := m) (q := q) (q' := q')
    (fun k => E.v500975 (f k.1)) (by omega) (by omega) (fun k => w123776 _ (hf k.1)) (w555678 b)
    (fun k l w794563 => w695820 E m fun τ j w713276 =>
      hd k.1 l.1 (fun h => w794563 (Subtype.ext h)) (k.2.trans l.2.symm) τ j w713276)
    (fun k τ j μ => w425339 E (f k.1) τ j μ) (hcard b) hq hq' w349542 (w698149 b) (fun k => X k.1) (w623420 b)
  set u : ι → E.w.W.M.F := fun b =>
    w381257 Finset.univ fun k : {k // w683382 k = b} => E.ℛ.w293067 (E.v500975 (f k.1)) q (X k.1) with hu
  set v : ι → E.w.W.M.F := fun b =>
    w851296 E.w.W fun o (k : {k // w683382 k = b}) => E.w.w425505 1 (X k.1) (fun o' => -E.w.w623945 1 (w698149 b) o') o with w573381
  set r : ι → E.w.W.M.F := fun b =>
    E.ℛ.w293067 (∑ k : {k // w683382 k = b}, E.v500975 (f k.1)) q' (w698149 b) with hr
  have hMb : ∀ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) ≤ E.sc.e * E.sc.T ^ 2 * Fintype.card {k // w683382 k = b} :=
    fun b => (w896133 b).2.1
  have hA : ∀ b, w369767 fun o (k : {k // w683382 k = b}) => E.w.w425505 1 (X k.1) (fun o' => -E.w.w623945 1 (w698149 b) o') o :=
    fun b => w063112.w949131 (w896133 b).1
  have w751344 : w380137 fun b o (k : {k // w683382 k = b}) =>
      E.w.w425505 1 (X k.1) (fun o' => -E.w.w623945 1 (w698149 b) o') o :=
    w883580.w908958 w413901 fun b p k => w251105 (E.w.v072991 1) (p.2 k) (-w136914 (E.w.v072991 1) p.1)
  have w020695 : w369767 fun o (b : ι) (k : {k // w683382 k = b}) =>
      E.w.w425505 1 (X k.1) (fun o' => -E.w.w623945 1 (w698149 b) o') o :=
    (w834876 (E := fun b o (k : {k // w683382 k = b}) =>
      E.w.w425505 1 (X k.1) (fun o' => -E.w.w623945 1 (w698149 b) o') o)).mpr ⟨hA, w751344⟩
  have w916862 : w369767 fun o k₁ => E.w377375 w683382 X w698149 k₁ o := w063112.w523873 w020695 (w350433 w683382 _)
  obtain ⟨w093010, w657510⟩ := w834876.mp w916862
  have w296851 : ∀ k₁, w521195 (w851296 E.w.W (E.w377375 w683382 X w698149 k₁)) ∧
      v050344 (E.w377375 w683382 X w698149 k₁) (w851296 E.w.W (E.w377375 w683382 X w698149 k₁)) :=
    fun k₁ => ⟨w386961 (w093010 k₁).1, w866599 (w093010 k₁).1⟩
  obtain ⟨w690982, hK₂, w959408, -⟩ := w525773 w657510 w296851
  have hvb : ∀ b, v b = w381257 Finset.univ fun k₁ : {k // w683382 k = b} => w851296 E.w.W (E.w377375 w683382 X w698149 k₁.1) := by
    intro b
    refine (w845605 (hA b) Finset.univ fun o o' => ?_).trans (w660159 fun k₁ _ => ?_)
    · simp [funext_iff]
    · obtain ⟨k₁, rfl⟩ := k₁
      rfl
  have w786050 : E.w837242 w683382 X w698149 = w381257 Finset.univ v := by
    have h0 : E.w837242 w683382 X w698149 = w381257 Finset.univ fun k₁ => w851296 E.w.W (E.w377375 w683382 X w698149 k₁) :=
      w845605 w916862 Finset.univ fun o o' => by simp [funext_iff]
    rw [h0]
    refine hK₂.w159539 (fun k₁ _ => w959408 k₁) (fun b _ => ?_) fun z hz => ?_
    · rw [hvb b]
      exact hK₂.w298875 fun k₁ _ => w959408 k₁.1
    · rw [← Fintype.sum_fiberwise w683382]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hvb b]
      exact (hK₂.w667358 hz fun k₁ _ => w959408 k₁.1).symm
  have w364685 : ∀ k₁, w521195 (E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) ∧ v050344 (X k₁) (E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) :=
    fun k₁ => ⟨E.ℛ.w252960 (X k₁) (w123776 _ (hf k₁)) hq (w123109 k₁), E.ℛ.fix (X k₁) (w123776 _ (hf k₁)) hq (w123109 k₁)⟩
  obtain ⟨𝒦, hK, hmem, -⟩ := w525773 w386619 w364685
  have hreg : w381257 Finset.univ (fun k₁ => E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) = w381257 Finset.univ u := by
    refine hK.w159539 (fun k₁ _ => hmem k₁) (fun b _ => hK.w298875 fun k₁ _ => hmem k₁.1) fun z hz => ?_
    rw [← Fintype.sum_fiberwise w683382]
    exact Finset.sum_congr rfl fun b _ => (hK.w667358 hz fun k₁ _ => hmem k₁.1).symm
  have w506213 : ∀ b, w521195 (u b) ∧ v050344 (fun o => (w698149 b o, fun k : {k // w683382 k = b} => X k.1 o)) (u b) := fun b =>
    ⟨v690086.w858818.w398724 E.w _ _ fun k₁ => (w364685 k₁.1).1,
      w185167 _ fun k₁ => (w364685 k₁.1).2.mono fun o o' h => congrFun (congrArg Prod.snd h) k₁⟩
  have w974297 : ∀ b, w521195 (v b) ∧ v050344 (fun o => (w698149 b o, fun k : {k // w683382 k = b} => X k.1 o)) (v b) := by
    intro b
    refine ⟨w386961 (hA b).1, (w866599 (hA b).1).mono fun o o' h => ?_⟩
    have h1 : w698149 b o = w698149 b o' := congrArg Prod.fst h
    have h2 : ∀ k₁ : {k // w683382 k = b}, X k₁.1 o = X k₁.1 o' := fun k₁ => congrFun (congrArg Prod.snd h) k₁
    funext k₁
    simp only [v690086.w178017.w425505, v690086.w178017.w623945, h1, h2 k₁]
  have hrN : ∀ b, w521195 (r b) ∧ v050344 (fun o => (w698149 b o, fun k : {k // w683382 k = b} => X k.1 o)) (r b) := fun b =>
    ⟨E.ℛ.w252960 (w698149 b) (w555678 b) hq' (w755456 b),
      (E.ℛ.fix (w698149 b) (w555678 b) hq' (w755456 b)).mono fun o o' h => congrArg Prod.fst h⟩
  have hL : w381257 Finset.univ (fun k₁ => E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) ⊞₂ E.w837242 w683382 X w698149 =
      w381257 Finset.univ fun b => u b ⊞₂ v b := by
    rw [hreg, w786050]
    have := w699895 w413901 w506213 w974297 (fun b => w797064 E.w (w506213 b).1 (w974297 b).1) 1
    simpa only [one_smul] using this
  have w099323 : E.w255346 w683382 f q' w698149 = w381257 Finset.univ r := by
    unfold w541013.w255346
    exact w660159 fun b _ => (congrArg (fun a => E.ℛ.w293067 a q' (w698149 b)) (hsum b)).symm
  have hR : E.w255346 w683382 f q' w698149 ⊞₂ E.w837242 w683382 X w698149 = w381257 Finset.univ fun b => r b ⊞₂ v b := by
    rw [w099323, w786050]
    have := w699895 w413901 hrN w974297 (fun b => w797064 E.w (hrN b).1 (w974297 b).1) 1
    simpa only [one_smul] using this
  have hcs : (∑ b, (Fintype.card {k // w683382 k = b} : ℝ)) = Fintype.card κ := by
    have : ∑ b, Fintype.card {k // w683382 k = b} = Fintype.card κ := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv w683382)
    exact_mod_cast this
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have he0 : 0 < E.sc.e := E.sc.w126749
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w579332 : 0 < E.Z ^ k := by positivity
  have w671926 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0.le (by positivity)
  have h1 : (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.sc.T :=
    calc (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.Z ^ w568087 * E.Z ^ k := mul_le_mul_of_nonneg_right w275217 w579332.le
      _ = E.Z ^ (w568087 + k) := (pow_add _ _ _).symm
      _ ≤ E.Z ^ (4 * w568087 + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ E.sc.T := hZT
  have h2 : E.sc.e * E.sc.T ^ 2 * E.sc.T ≤ 1 := by
    have hpos : 0 < E.sc.T ^ E.w229224 := by positivity
    calc E.sc.e * E.sc.T ^ 2 * E.sc.T = E.sc.e * E.sc.T ^ 3 := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.w229224 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) he0.le
      _ ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ E.w229224 := mul_le_mul_of_nonneg_right he hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hL, hR]
  calc dist (w381257 Finset.univ fun b => u b ⊞₂ v b) (w381257 Finset.univ fun b => r b ⊞₂ v b)
      ≤ ∑ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) := w377017 _ _ _
    _ ≤ ∑ b, E.sc.e * E.sc.T ^ 2 * (Fintype.card {k // w683382 k = b} : ℝ) :=
        Finset.sum_le_sum fun b _ => hMb b
    _ = E.sc.e * E.sc.T ^ 2 * Fintype.card κ := by rw [← Finset.mul_sum, hcs]
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ w579332]
        calc E.sc.e * E.sc.T ^ 2 * Fintype.card κ * E.Z ^ k
            = E.sc.e * E.sc.T ^ 2 * (Fintype.card κ * E.Z ^ k) := by ring
          _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T := mul_le_mul_of_nonneg_left h1 w671926
          _ ≤ 1 := h2

end w920300.w033922

end
