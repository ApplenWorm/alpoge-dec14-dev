module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open scoped NNReal ENNReal

namespace w699284

theorem w664744 {F : Type} [Field F] [Algebra w687479 F] {s : w267866} {v : Valuation F ℝ≥0}
    (w573381 : w399005 s v) {G : Set F} {α : F ≃ₐ[w687479] F} {ρ : ℝ≥0} (w288486 : ρ < 1)
    (hG : ∀ a ∈ G, v a ≤ 1 ∧ v (α a - a) ≤ ρ)
    (w348245 : ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure G, ∃ b ∈ Subring.closure G, v b = 1 ∧ x * b = a)
    (y : F) : v (α y - y) ≤ ρ * v y := by
  have ring : ∀ a ∈ Subring.closure G, v a ≤ 1 ∧ v (α a - a) ≤ ρ := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem x hx => exact hG x hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy =>
      refine ⟨v.map_add_le hx.1 hy.1, ?_⟩
      rw [map_add, show α x + α y - (x + y) = (α x - x) + (α y - y) by ring]
      exact v.map_add_le hx.2 hy.2
    | neg x _ hx =>
      refine ⟨by rw [Valuation.map_neg]; exact hx.1, ?_⟩
      rw [map_neg, show -α x - -x = -(α x - x) by ring, Valuation.map_neg]
      exact hx.2
    | mul x y _ _ hx hy =>
      have hαx : v (α x) ≤ 1 := by
        rw [show α x = x + (α x - x) by ring]
        exact v.map_add_le hx.1 (hx.2.trans w288486.le)
      refine ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, ?_⟩
      rw [map_mul, show α x * α y - x * y = α x * (α y - y) + (α x - x) * y by ring]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' hαx hy.2
          _ = ρ := one_mul _
      · rw [map_mul]
        calc _ ≤ ρ * 1 := mul_le_mul' hx.2 hy.1
          _ = ρ := mul_one _
  have int : ∀ x, v x ≤ 1 → v (α x - x) ≤ ρ := fun x hx => by
    obtain ⟨a, ha, b, hb, vb, hxb⟩ := w348245 x hx
    have w425014 := ring a ha
    have w744003 := ring b hb
    have w905123 : v (α b) = 1 := by
      rw [show α b = b + (α b - b) by ring, v.map_add_eq_of_lt_left (by rw [vb]; exact w744003.2.trans_lt w288486), vb]
    have key : (α x - x) * (α b * b) = (α a - a) * b - a * (α b - b) := by
      have : α x * α b = α a := by rw [← map_mul, hxb]
      linear_combination b * this - α b * hxb
    have : v ((α x - x) * (α b * b)) ≤ ρ := by
      rw [key]
      refine v.map_sub_le ?_ ?_
      · rw [map_mul, vb, mul_one]
        exact w425014.2
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' w425014.1 w744003.2
          _ = ρ := one_mul _
    rwa [map_mul, map_mul, w905123, vb, mul_one, mul_one] at this
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨K, π, hK, -, w837908, -, hn⟩ := w573381.level {y}
  obtain ⟨n, hn⟩ := hn y (hK (by simp)) hy
  have w427383 : v (algebraMap w687479 F (π ^ (-n))) * v y = 1 := by
    rw [w573381.const, map_zpow₀, hn, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (s.v.ne_zero_iff.2 w837908))]
  have h := int (algebraMap w687479 F (π ^ (-n)) * y) (by rw [map_mul, w427383])
  rw [map_mul, AlgEquiv.commutes, ← mul_sub, map_mul] at h
  calc v (α y - y) = (v (algebraMap w687479 F (π ^ (-n))) * v y) * v (α y - y) := by rw [w427383, one_mul]
    _ = v y * (v (algebraMap w687479 F (π ^ (-n))) * v (α y - y)) := by ring
    _ ≤ v y * ρ := mul_le_mul' le_rfl h
    _ = ρ * v y := mul_comm _ _

theorem w328657 {F₁ F₂ F : Type} [Field F₁] [Field F₂] [Field F] [Algebra w687479 F₁] [Algebra w687479 F₂]
    [Algebra w687479 F] {i₁ : F₁ →ₐ[w687479] F} {i₂ : F₂ →ₐ[w687479] F} (hP : w919700 i₁ i₂) {α : F ≃ₐ[w687479] F}
    (h₁ : ∀ a, α (i₁ a) = i₁ a) (h₂ : ∀ a, α (i₂ a) = i₂ a) (y : F) : α y = y := by
  have e : Set.EqOn (α : F →+* F) (RingHom.id F) (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact h₂ a
    · exact h₁ a
  exact RingHom.eqOn_field_closure e (by rw [hP.2.2]; exact Subfield.mem_top y)

theorem w039086 {c N₁ N₂ R : ℝ≥0∞} (h : ∀ a < N₁, ∀ b < N₂, c * (a * b) ≤ R) : c * (N₁ * N₂) ≤ R := by
  rw [show c * (N₁ * N₂) = N₂ * (N₁ * c) by ring]
  refine ENNReal.mul_le_of_forall_lt fun b hb X hX => le_trans (mul_le_mul' le_rfl hX.le) ?_
  rw [show b * (N₁ * c) = N₁ * (c * b) by ring]
  refine ENNReal.mul_le_of_forall_lt fun a ha d hd => ?_
  calc a * d ≤ a * (c * b) := mul_le_mul' le_rfl hd.le
    _ = c * (a * b) := by ring
    _ ≤ R := h a ha b hb

theorem w951813 {F : Type} [Field F] [Algebra w687479 F] {g : ℕ} {s : w267866} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : w596148 s v (v489398 w687479 φ x) t) : (t : ℝ≥0∞) ≤ w922246 s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : w596148 s v (v489398 w687479 φ x) t => (t : ℝ≥0∞)) h)

end w699284

open w699284 in
public theorem w575533 : w902760 := by
  intro hconst w003287 hlift w776441 E₁ F₁ _ _ _ _ _ _ E₂ F₂ _ _ _ _ _ _ F _ _ i₁ i₂ s l g φ₁ x₁ φ₂ x₂ σ₁ σ₂ σ τ y
    ζ hl d₁ d₂ hP h₁ h₂ h₃ h₄ hy hζ hrel
  have w021973 := ((hconst s).2.2.2 l ζ hl hζ).1
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  have w727940 : τ y ≠ 0 := (map_ne_zero τ).2 hy
  have w180603 : σ y ≠ 0 := (map_ne_zero σ).2 hy
  have ζ' : algebraMap w687479 F ζ ≠ 1 := fun e => hζ1 ((algebraMap w687479 F).injective (by rw [e, map_one]))
  have w229978 : σ₁ ≠ 1 := fun e => by
    have fix := w328657 hP (α := σ) (fun a => by rw [h₁ a, e, AlgEquiv.one_apply]) h₂
    simp only [fix] at hrel
    have : (algebraMap w687479 F ζ - 1) * (y * τ y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hy w727940)))
  have w026792 : σ₂ ≠ 1 := fun e => by
    have fix := w328657 hP (α := τ) h₃ (fun a => by rw [h₄ a, e, AlgEquiv.one_apply])
    simp only [fix] at hrel
    have : (algebraMap w687479 F ζ - 1) * (σ y * y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero w180603 hy)))
  have bound : ∀ (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (t₂ ρ₁ ρ₂ : ℝ≥0), w399005 s v₁ →
      w596148 s v₂ (v489398 w687479 (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)) t₂ →
      ρ₁ < 1 → (∀ y, v₁ (σ₁ y - y) ≤ ρ₁ * v₁ y) → ρ₂ < 1 → (∀ y, v₂ (σ₂ y - y) ≤ ρ₂ * v₂ y) →
      s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    intro v₁ v₂ t₂ ρ₁ ρ₂ p₁ hn₂ w310067 c₁ w045415 c₂
    obtain ⟨T, -, hT, -⟩ := ((w003287 F₂ s v₂ g).2 _ _ hn₂).1
    obtain ⟨v, w573381, hv₁, hv₂, w762077⟩ := w776441 F₁ F₂ F i₁ i₂ s v₁ v₂ g T hP p₁ hT
    have hσ := w664744 w573381 w310067 (α := σ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₁ b, ← map_sub, hv₁]
        exact (c₁ b).trans (mul_le_of_le_one_right' hb)
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₂ b, sub_self, map_zero]
        exact zero_le) w762077
    have hτ := w664744 w573381 w045415 (α := τ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₃ b, sub_self, map_zero]
        exact zero_le
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₄ b, ← map_sub, hv₂]
        exact (c₂ b).trans (mul_le_of_le_one_right' hb)) w762077
    have hu1 : v (τ y / y - 1) ≤ ρ₂ := by
      rw [show τ y / y - 1 = (τ y - y) / y by rw [sub_div, div_self hy], map_div₀,
        div_le_iff₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hy))]
      exact hτ y
    have w654060 : v (τ y / y) = 1 := by
      rw [show τ y / y = 1 + (τ y / y - 1) by ring,
        v.map_add_eq_of_lt_left (by rw [map_one]; exact hu1.trans_lt w045415), map_one]
    have w831213 : σ (τ y / y) = algebraMap w687479 F ζ * (τ y / y) := by
      rw [map_div₀, div_eq_iff w180603]
      field_simp
      linear_combination hrel
    have key : s.v (ζ - 1) ≤ ρ₁ * ρ₂ := by
      have h := hσ (τ y / y - 1)
      rw [map_sub σ, map_one σ, w831213, show algebraMap w687479 F ζ * (τ y / y) - 1 - (τ y / y - 1) =
        algebraMap w687479 F (ζ - 1) * (τ y / y) by rw [map_sub (algebraMap w687479 F), map_one]; ring, map_mul, w654060, mul_one,
        w573381.const] at h
      exact h.trans (mul_le_mul' le_rfl hu1)
    rw [← w021973, ← mul_pow]
    exact pow_le_pow_left₀ zero_le key _
  refine w039086 fun a ha b hb => ?_
  lift a to ℝ≥0 using ha.ne_top
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v₁, t₁, ρ₁, hn₁, ht₁, hl₁, c₁⟩ := hlift E₁ F₁ s l g φ₁ x₁ σ₁ a hl d₁ w229978 ha
  obtain ⟨v₂, t₂, ρ₂, hn₂, ht₂, hl₂, c₂⟩ := hlift E₂ F₂ s l g φ₂ x₂ σ₂ b hl d₂ w026792 hb
  have hρ : s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    rcases c₁ with rfl | ⟨w310067, c₁⟩
    · rwa [one_pow, one_mul]
    rcases c₂ with rfl | ⟨w045415, c₂⟩
    · rwa [one_pow, mul_one]
    exact bound v₁ v₂ t₂ ρ₁ ρ₂ hn₁.1 hn₂ w310067 c₁ w045415 c₂
  refine le_trans ?_ (mul_le_mul' (w951813 hn₁) (w951813 hn₂))
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  calc s.v l * (a * b) ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) * (a * b) := mul_le_mul' hρ le_rfl
    _ = (a * ρ₁ ^ (l - 1)) * (b * ρ₂ ^ (l - 1)) := by ring
    _ ≤ t₁ * t₂ := mul_le_mul' ht₁ ht₂

end w439130.w611278.Dual
