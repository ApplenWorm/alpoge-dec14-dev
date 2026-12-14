module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma w251160 (W : WeierstrassCurve ℤ_[p]) : w411796 W W :=
  ⟨0, 0, 0, by rw [← VariableChange.one_def, one_smul]⟩

private lemma w614735 {W W' W'' : WeierstrassCurve ℤ_[p]} (h : w411796 W W')
    (h' : w411796 W' W'') : w411796 W W'' := by
  obtain ⟨r, s, t, rfl⟩ := h
  obtain ⟨r', s', t', rfl⟩ := h'
  refine ⟨r' + r, s' + s, t' + r' * s + t, ?_⟩
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def]

private lemma w565549 {W W' : WeierstrassCurve ℤ_[p]}
    (h : w411796 W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma w552475 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma w214440 (w424931 : w242093) (w700477 : w807167) (d : ℕ) :
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ_[p]), 1 ≤ n → w213565 W n → W.Δ ≠ 0 →
      W.Δ.valuation < n + d →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (k : ℕ), w411796 W W' ∧
        w727919 W' (.w401001 (k + 1)) := by
  induction d with
  | zero =>
    intro n W hn hW hΔ w573381
    have := (w552475 hΔ _).1 (w700477 p W n hn hW).1
    omega
  | succ d ih =>
    intro n W hn hW hΔ w573381
    by_cases ht : w195938 W n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨W, k, w251160 W, hW, ht⟩
    · obtain ⟨W', hW', w755212⟩ := w424931 p W n hn hW ht
      have w870431 := w565549 hW'
      obtain ⟨W'', k, w641503, hk⟩ :=
        ih (n + 1) W' (by omega) w755212 (by rwa [w870431]) (by rw [w870431]; omega)
      exact ⟨W'', k, w614735 hW' w641503, hk⟩

theorem w308351 : w046779 := by
  intro hcusp w667676 w432456 w424931 w700477 p _ W hΔ
  have w365541 : ∀ W' : WeierstrassCurve ℤ_[p], w411796 W W' → ∀ κ, w727919 W' κ →
      ∃ W'' : WeierstrassCurve ℤ_[p], w411796 W W'' ∧
        ((∃ κ, w727919 W'' κ) ∨ w022120 W'' 1 2 3 4 6) :=
    fun W' h κ hκ => ⟨W', h, Or.inl ⟨κ, hκ⟩⟩
  by_cases w098827 : (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄
  swap
  · refine w365541 W (w251160 W) (.w316087 W.Δ.valuation)
      ⟨(w552475 hΔ _).2 le_rfl, by rw [w552475 hΔ]; omega, ?_⟩
    by_contra! h
    exact w098827 ⟨by simpa using (w552475 hΔ 1).2 (by omega), h.2⟩
  obtain ⟨W₁, h₁, hc⟩ := hcusp p W w098827.1 w098827.2
  by_cases h₆ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆
  swap
  · exact w365541 W₁ h₁ .w795114 ⟨hc, h₆⟩
  by_cases h₈ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈
  swap
  · exact w365541 W₁ h₁ .w832021 ⟨hc, h₆, h₈⟩
  by_cases w788767 : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆
  swap
  · exact w365541 W₁ h₁ .w312668 ⟨hc, h₆, h₈, w788767⟩
  obtain ⟨W₂, h₂, ho₂⟩ := w667676 p W₁ hc h₆ h₈ w788767
  replace h₂ := w614735 h₁ h₂
  by_cases hd : (p : ℤ_[p]) ^ 7 ∣ w416330 W₂
  swap
  · exact w365541 W₂ h₂ (.w401001 0) ⟨ho₂, hd⟩
  obtain ⟨W₃, h₃, w455777⟩ := (w432456 p W₂).1 ho₂ hd
  replace h₃ := w614735 h₂ h₃
  have w516516 : W₃.Δ = W.Δ := w565549 h₃
  by_cases ha₂ : (p : ℤ_[p]) ^ 2 ∣ W₃.a₂
  swap
  · obtain ⟨w921259, k, h₄, hk⟩ := w214440 w424931 w700477 W.Δ.valuation 1 W₃ le_rfl
      ⟨w455777, ha₂⟩ (by rwa [w516516]) (by rw [w516516]; omega)
    exact w365541 w921259 (w614735 h₃ h₄) _ hk
  have w199040 : w022120 W₃ 1 2 2 3 4 := ⟨w455777.1, ha₂, w455777.2.2⟩
  by_cases hb : (p : ℤ_[p]) ^ 5 ∣ W₃.b₆
  swap
  · exact w365541 W₃ h₃ .w164508 ⟨w199040, hb⟩
  obtain ⟨w921259, h₄, w127236⟩ := (w432456 p W₃).2 w199040 hb
  replace h₄ := w614735 h₃ h₄
  by_cases w350645 : (p : ℤ_[p]) ^ 4 ∣ w921259.a₄
  swap
  · exact w365541 w921259 h₄ .w254273 ⟨w127236, w350645⟩
  have w438032 : w022120 w921259 1 2 3 4 5 :=
    ⟨w127236.1, w127236.2.1, w127236.2.2.1, w350645, w127236.2.2.2.2⟩
  by_cases w720244 : (p : ℤ_[p]) ^ 6 ∣ w921259.a₆
  swap
  · exact w365541 w921259 h₄ .w977806 ⟨w438032, w720244⟩
  exact ⟨w921259, h₄, Or.inr ⟨w127236.1, w127236.2.1, w127236.2.2.1, w350645, w720244⟩⟩

end w387988.w007212
