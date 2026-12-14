module
public import P.M68006
public import P.M16074
public import P.M04715
public import P.M55108

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w940195.w472042

open w883580

theorem w943206 (g : w566519) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) :
    False := by
  have h1 := hi.2
  have h2 := hj.1
  have hij' : i + 1 ≤ j := hij
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hc g.w890138.le
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.w751549.le
  linarith

theorem w581185 (g : w566519) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 j) (i : ℕ) :
    (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [hμ]
  · rw [Set.indicator_of_notMem]
    intro hi
    rcases lt_or_gt_of_ne h with h' | h'
    · exact w943206 g h' hi hμ
    · exact w943206 g h' hμ hi

theorem w740192 (g : w566519) (i₀ i₁ m : ℕ) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 j) :
    g.w771401 i₀ i₁ m μ = if m = 0 ∧ j ∈ Finset.Ico i₀ i₁ then 1 else 0 := by
  unfold w566519.w771401
  by_cases hm : m = 0
  · simp [hm, w581185 g hμ]
  · simp [hm]

theorem w061660 (g : w566519) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.w616240 (g.w771401 i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · rw [w740192 g i₀ i₁ m hμ, w740192 g i₀ i₁ m hμ']
  · unfold w566519.w771401
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Set.indicator_of_notMem (hμ i (by omega)) _
    · rfl

theorem w952947 (g : w566519) (n : ℕ) :
    w849085 n (0 : ℕ → ℝ → ℝ≥0) ∧ g.w616240 (0 : ℕ → ℝ → ℝ≥0) ∧ ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
  ⟨⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

end w883580.Field.v690086.w993584.w940195.w472042

namespace w883580.Field.v690086.w993584.w940195

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

variable {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)}
  {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}

theorem w476666 (K : w446630 w c cF sc g w465045 σ p κ) (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    (I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi') (hlo : lo ≤ lo') :
    ∃ w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y),
      w750388 x y I.hxy X (w178017.w140335 pos σ (w178363 K)) σ lo w696289 ∧ w696289.w875043 lo' hi' := by
  classical
  have hx : ∀ m μ, w178017.w140335 pos σ (w178363 K) (x, σ) m μ = w564402 g (K.iA α₀) (w998438 p) m μ := by
    intro m μ
    simp only [w178017.w140335]
    rw [if_pos trivial, ← I.w358937, I.w585944.extend_apply]
  have hy : ∀ τ m μ, w178017.w140335 pos σ (w178363 K) (y, τ) m μ = 0 := by
    intro τ m μ
    simp only [w178017.w140335]
    split_ifs
    · rw [Function.extend_apply' _ _ _ (fun ⟨α, hα⟩ => I.w293381 ⟨α, hα⟩)]
      rfl
    · rfl
  have hoff : ∀ γ τ, τ ≠ σ → w178017.w140335 pos σ (w178363 K) (γ, τ) = 0 := by
    intro γ τ h
    simp only [w178017.w140335]
    rw [if_neg h]
  have hx1 : ∀ m μ, 1 ≤ m → w564402 g (K.iA α₀) (w998438 p) m μ = 0 := by
    intro m μ hm
    simp [w564402, w566519.w771401, show m ≠ 0 by omega]
  have w857782 : 1 ≤ w465045 := by linarith [K.w509209]
  have w902941 : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ w857782
  have w236722 : sc.T ^ c ≤ g.β := K.w654594.1.2.2.2.1
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w902941).trans w236722
  have hΓ : sc.T ^ c ≤ (K.Γ : ℝ) := by
    have h1 : g.β ≤ g.β * w465045 := le_mul_of_one_le_right (by linarith) w857782
    have h2 : 1 ≤ g.β * w465045 := w195375.trans h1
    have h3 : g.β * w465045 ≤ (g.β * w465045) ^ 3 := le_self_pow₀ h2 (by norm_num)
    linarith [K.w950682]
  have hQ : (w340002 y : ℝ) * sc.T ^ c ≤ w340002 x :=
    (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)).trans I.ratio
  have w568160 : lo ≤ g.β * sc.T ^ 2 := by
    have w967419 : w465045 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ w857782 (by norm_num)
    have h2 : w465045 ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) w967419 2
    calc lo ≤ hi := I.lo_le
      _ ≤ g.β * w465045 ^ 2 := I.w518708
      _ ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hν : (Fintype.card ν : ℝ) ≤ w465045 ^ 4 + 2 := by linarith [I.card]
  have hN : K.U.w668408 (fun α => w340002 (pos α)) := K.w858108 fun α => K.w288898 (I.w923272 α)
  have w346592 : ∀ α, w849085 sc.n (w564402 g (K.iA α) (w998438 p)) ∧ g.w616240 (w564402 g (K.iA α) (w998438 p)) ∧
      ∀ m μ, w564402 g (K.iA α) (w998438 p) m μ ≤ 1 := by
    intro α
    have J := K.U.w277285 α (w340002 (pos α)) (hN α).2.1 (hN α).2.2
    refine ⟨?_, w472042.w061660 g (K.w531057 α), J.le_one⟩
    have hs := J.w321324
    rw [K.w953151.2.1] at hs
    exact hs
  have w107972 : ∀ γ τ, w178017.w140335 pos σ (w178363 K) (γ, τ) = 0 ∨
      ∃ α, w178017.w140335 pos σ (w178363 K) (γ, τ) = w564402 g (K.iA α) (w998438 p) := by
    intro γ τ
    by_cases hτ : τ = σ
    · by_cases hγ : ∃ α, pos α = γ
      · obtain ⟨α, rfl⟩ := hγ
        refine Or.inr ⟨α, ?_⟩
        simp only [w178017.w140335]
        rw [if_pos hτ, I.w585944.extend_apply]
      · refine Or.inl ?_
        simp only [w178017.w140335]
        rw [if_pos hτ, Function.extend_apply' _ _ _ hγ]
        rfl
    · exact Or.inl (hoff γ τ hτ)
  have w398159 : K.w702867 w340002 (w178017.w140335 pos σ (w178363 K)) := by
    refine ⟨fun i => ?_, I.ok.2⟩
    obtain ⟨γ, τ⟩ := i
    rcases w107972 γ τ with h | ⟨α, h⟩
    · rw [h]
      exact w472042.w952947 g sc.n
    · rw [h]
      exact w346592 α
  have hint : ∀ m μ, w178017.w140335 pos σ (w178363 K) (y, σ) m μ ≤ w178017.w140335 pos σ (w178363 K) (x, σ) m μ ∧
      w178017.w140335 pos σ (w178363 K) (x, σ) (m + 1) μ ≤ w178017.w140335 pos σ (w178363 K) (y, σ) m μ := by
    intro m μ
    simp only [hy, hx]
    rw [hx1 (m + 1) μ (by omega)]
    exact ⟨bot_le, le_rfl⟩
  have w328243 : ∀ m μ, (w178017.w140335 pos σ (w178363 K) (x, σ) m μ : ℝ) - w178017.w140335 pos σ (w178363 K) (y, σ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ lo * ((w178017.w140335 pos σ (w178363 K) (x, σ) m μ : ℝ) -
        w178017.w140335 pos σ (w178363 K) (y, σ) m μ) ∧
      lo * ((w178017.w140335 pos σ (w178363 K) (x, σ) m μ : ℝ) - w178017.w140335 pos σ (w178363 K) (y, σ) m μ) ≤ μ := by
    intro m μ h
    simp only [hy, hx, NNReal.coe_zero, sub_zero] at h ⊢
    rcases w916805.w441077 g (K.iA α₀) (w998438 p) m μ with h0 | h1
    · exact absurd (by rw [h0]; rfl) h
    · have hw := I.w857858 m μ h
      rw [h1, NNReal.coe_one, mul_one]
      refine ⟨?_, hlo.trans hw.1⟩
      have hd : g.β / sc.T ^ 2 ≤ g.β := div_le_self (by linarith) (one_le_pow₀ w902941)
      linarith [I.w406919]
  have heq : ∀ τ', τ' ≠ σ → w178017.w140335 pos σ (w178363 K) (x, τ') = w178017.w140335 pos σ (w178363 K) (y, τ') :=
    fun τ' h => by rw [hoff x τ' h, hoff y τ' h]
  obtain ⟨w696289, w886503⟩ := w323032.w908485 K hc hc₂ w398159 hν I.w405995 I.hxy hQ σ I.w406919 w568160 hint w328243 heq
  refine ⟨w696289, w886503, ?_⟩
  intro m μ h
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := w886503
  rw [ha, ha] at h
  have e1 : w585325 x y I.hxy none = x := rfl
  have e2 : w585325 x y I.hxy (some (.inr w696289.j)) = y := rfl
  rw [e1, e2, hτ, hy, hx, NNReal.coe_zero, sub_zero] at h
  exact I.w857858 m μ h

theorem w532891 (K : w446630 w c cF sc g w465045 σ p κ) (I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi') :
    lo' ≤ hi' := by
  have hf1 : w852458 p ≠ 1 := fun h => I.hσ ((w068122 p K.frob).1 h)
  have hf2 : 2 ≤ w852458 p := by
    have := w039709.w472434 p
    omega
  have hP2 : (2 : ℝ) ≤ w147085 p := by exact_mod_cast p.1.P.2.two_le
  have hQ : (w147085 p : ℝ) ≤ w998438 p := by
    unfold w998438
    exact le_self_pow₀ (by linarith) (by omega)
  obtain ⟨hm, -, -, -⟩ := w962778 g (K.iA α₀) (show 1 ≤ w998438 p by linarith)
  have hpos : 0 < w604244 1 (w564402 g (K.iA α₀) (w998438 p)) := by
    have hl : Real.log 2 ≤ Real.log (w998438 p) := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    have h3 := g.w551512
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, (w564402 g (K.iA α₀) (w998438 p) 0 μ : ℝ) ≠ 0 := by
    by_contra h0
    push_neg at h0
    have w783849 : w604244 1 (w564402 g (K.iA α₀) (w998438 p)) = 0 := by simp [w604244, h0]
    linarith
  exact (I.w857858 0 μ hμ).1.trans (I.w857858 0 μ hμ).2

end w883580.Field.v690086.w993584.w940195
