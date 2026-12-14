module
public import P.M37043
public import P.M41321
public import P.M45132
public import P.M70893
public import P.M74183
public import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w524491
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w807664 {w : w178017 L} {c c₂ cF : ℕ} {sc : w816080} {g : w566519} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA w563421 : κ → ℕ} {S : κ → v088177 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, w131897 → w778835 w.D (q α)}
    {V : ∀ α, w131897 → Θ α} {Ps : Finset (v921748 L)} (U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps) (p : v921748 L)
    (hp : p ∈ Ps) : w147085 p ∣ (U.ctx p hp).Γ := by
  set K := U.ctx p hp
  obtain ⟨k, hk⟩ := K.w329261
  have hT : (100 : ℝ) ≤ sc.T := K.w509209
  have hT₂ : (1 : ℝ) ≤ U.sc₂.T := by
    rw [K.T_eq]; exact one_le_pow₀ (by linarith)
  have hβ₁ : g.β⁻¹ ≤ 1 := by
    have h1 := U.inner.2.2.1.2.1
    have h2 := U.inner.2.2.1.2.2
    have h3 : (U.sc₂.T ^ (4 * c₂ + 44))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT₂)
    linarith
  have hβ : 1 ≤ g.β := by
    have := g.w751549
    rwa [inv_le_one₀ this] at hβ₁
  have w112245 : (g.β * sc.T) ^ 3 ≤ (K.Γ : ℝ) := K.w950682
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exfalso
    rw [hk, h0, pow_zero] at w112245
    have : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
    have : (1 : ℝ) < (g.β * sc.T) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    push_cast at w112245
    linarith
  · rw [hk]; exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 h0)

open Classical in
theorem w106777 (hH : w416668 L) : ∃ w168776 : ℕ, 10 ≤ w168776 ∧ ∀ c₂ : ℕ, w168776 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s → σ = 1 →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504; ∀ p (hp : p ∈ Ps),
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      w530770 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843)) (w233149 w p U.lv.w117843 Sum.inl t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) +
          sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by
  obtain ⟨w430468, -, hg⟩ := v569708 (L := L) hH
  refine ⟨max 10 w430468, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have w754179 : 10 ≤ c₂ := le_trans (le_max_left _ _) hc₂
  have w783857 : w430468 ≤ c₂ := le_trans (le_max_right _ _) hc₂
  obtain ⟨c₁, h₁⟩ := w825940 (L := L) c₂ cF w754179
  obtain ⟨c₃, h₃⟩ := w576887 (L := L) c₂ cF w754179
  obtain ⟨c₄, h₄⟩ := w016114 (L := L) c₂ cF w754179
  refine ⟨max c₁ (max c₃ c₄), ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hC _ U
  letI := U.lv.w536504
  intro p hp t ht
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have w148024 : c₄ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set K := U.ctx p hp with hK
  have w887369 := U.w033691 p hp
  have hpos : K.U.w668408 fun α => w115894 (Ps := Ps) g sc.T sc.n q (Sum.inl α) :=
    K.w858108 fun α => w887369.2 (Sum.inl α)
  have w815779 : w369767 (fun o γ => U.lv.w117843 γ o) := (w250976.1 U.lv.w802675).1
  haveI : NeZero K.Γ := ⟨by
    obtain ⟨k, hk⟩ := K.w329261
    rw [hk]; exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E, hE, hI⟩ := w264918 (κ → w778835 w.D K.Γ) w815779.1
  have hW : w369767 (fun o => ((fun γ => U.lv.w117843 γ o), (fun α => E o α))) :=
    w250976.2 ⟨w815779, hE, hI.symm⟩
  have hdvd : w147085 p ∣ K.Γ := w807664 U p hp
  have hom : ∀ α, (Fintype.card w.D : ℝ) * K.Γ ≤ U.sc₂.τ * w115894 (Ps := Ps) g sc.T sc.n q (Sum.inl α) / 4 :=
    fun α => (h₁ c hc1 w sc g σ κ iA w563421 S q J Θ X V Ps s hC U p hp α).2
  have hcard := h₃ c hc3 w sc g σ κ iA w563421 S q J Θ X V Ps s hC U
  have w254702 := h₄ c w148024 w sc g σ κ iA w563421 S q J Θ X V Ps s hC U
  have key := hg c₂ w783857 cF hcF w U.sc₂ (w477810 g sc.T) sc.T σ p κ K (w820567 κ Ps sc.n)
    (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S) _ U.lv.Λ le_rfl w887369 hcard U.lv.w117843 w815779 w254702
    Sum.inl Sum.inl_injective hpos K.Γ (fun α o => E o α) hW hdvd hom 0 (Or.inl rfl) t ht 0 0 le_rfl
    (by simp) (by simp)
  simpa using key

end w883580.Field.v690086.w993584.w524491
