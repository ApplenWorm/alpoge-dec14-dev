module
public import P.M67883
public import P.M21008
public import P.M82388
public import P.M84367
public import P.M53710
public import P.M17503

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w057328
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def w222768 {κ : Type} {Ps : Finset (v921748 L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : w820567 κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

open Classical in
theorem w337163 (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ sc₂ : w816080, w960510 w sc sc₂ g c₂ cF → ∀ sc₁ : w816080,
      (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) → sc₁.T = sc₂.T → sc₁.τ = sc₂.τ →
      sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ → sc.e ≤ sc₁.e → sc.G ≤ sc₁.G → sc₂.T ^ 3 * sc₁.G ≤ sc₂.G →
      Real.log (sc₁.G / sc₁.e) ≤ sc₂.T →
      (∀ (w501155 : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (N : ℕ) [NeZero N], w849085 sc.n a →
        (w477810 g sc.T).w616240 a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N →
        (Fintype.card w.D : ℝ) * Real.log N ≤ sc₂.T →
        ∃ J' : w.w514595 sc₁ w501155 N a, ∀ X', w369767 X' → w.v090508 (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) →
      ∀ (_ : ∀ γ : w820567 κ Ps sc.n, NeZero (w115894 (Ps := Ps) g sc.T sc.n q γ)),
      ∃ Λ : w.w889322 sc₂ (w820567 κ Ps sc.n) (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S)
          (sc₂.T ^ 5)⁻¹,
        (∀ α (X' : w131897 → w778835 w.D (q α)), Λ.part (Sum.inl α) X' = w.w713064 (J α) X') ∧
        (∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0) ∧
        ∀ x (X' : w131897 → w778835 w.D (w115894 (Ps := Ps) g sc.T sc.n q (Sum.inr x))), w369767 X' →
          ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F, Λ.part (Sum.inr x) X' = w381257 Finset.univ y ∧
            ∀ τ', y τ' = 0 ∨ (w521195 (y τ') ∧ w.v090508 (y τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) := by
  obtain ⟨c₀, hc₀⟩ := w677458.w975835 (L := L) cH c₂ cF
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s h sc₂ hI sc₁ h₁ hT₁ hτ₁ he₁ hee w633919 hG₂
    w463900 w560890 w713276 => ?_⟩
  haveI := w713276
  have hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (J α 1).w221366
  obtain ⟨w046396, w910240, hcard, w958299⟩ := hc₀ c hc w sc g σ κ iA w563421 S q Θ X V Ps s h hq sc₂ hI
  clear hc₀
  obtain ⟨⟨hω₂, hn₂, -, w049951, hT₂⟩, he₂, ⟨hτ₂, -, -⟩, -, -, w432224⟩ := hI
  obtain ⟨hω₁, hn₁, w020212, w019538⟩ := h₁
  have hW₂ : w.w819806 c₂ sc₂ (w477810 g sc.T) sc₂.T := w432224.2
  have hω : w.w231743 sc₂.ω := hW₂.2.1.w131364
  have hW : w.w819806 c sc g sc.T := h.w654594.2
  have w916902 : w.w809109 ^ 10 ≤ sc.T := hW.2.2
  let w381627 : Finset (w820567 κ Ps sc.n × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i => w222768 σ sc.n i.1
  have ha0 : ∀ i ∉ w381627, w652656 g σ sc.n iA w563421 S i = 0 := by
    rintro ⟨γ, τ'⟩ hi
    have hi' : ¬ w222768 σ sc.n γ := fun hl => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    rcases γ with α | x
    · exact (hi' trivial).elim
    · by_cases hσ : σ = 1
      · simp [w652656, hσ]
      · have hj : x.2.2 = Fin.last (2 * sc.n) := by
          by_contra hj
          exact hi' ⟨hσ, hj⟩
        obtain ⟨p, α, j⟩ := x
        simp only at hj
        subst hj
        exact w225903.w512259 σ iA w563421 S h.depth p α τ'
  have hT : sc.T ≤ sc₁.T := by
    rw [hT₁, hT₂]
    exact le_self_pow₀ (by linarith [sc.w487912]) (by norm_num)
  have w055339 : ∀ α τ', ∃ J' : w.w514595 sc₁ τ' (q α) ((w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324),
      J'.Y = (J α τ').Y := fun α τ' =>
    w178017.w514595.v746314 w (J α τ') hω₁ hn₁ w020212 w019538 hT hee w633919 (by rw [hτ₁]; exact hτ₂)
      (by rw [hτ₁, w019538, hn₁]; exact w046396 α)
  have w495434 : ∀ (x : Ps × κ × Fin (2 * sc.n + 1)) (τ' : L ≃ₐ[ℚ] L),
      ∃ J' : w.w514595 sc₁ τ' (w115894 (Ps := Ps) g sc.T sc.n q (Sum.inr x)) (w652656 g σ sc.n iA w563421 S (Sum.inr x, τ')),
        ∀ X', w369767 X' → w.v090508 (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := fun x τ' =>
    w560890 τ' _ _ (w225903.w468358 σ iA w563421 S h.depth sc.w098468 x τ')
      (w225903.w100775 σ iA w563421 S sc.T x τ') (w225903.w991911 σ iA w563421 S x τ')
      (w910240 x).1 (w910240 x).2
  let w577698 : ∀ (γ : w820567 κ Ps sc.n) (τ' : L ≃ₐ[ℚ] L),
      w.w514595 sc₁ τ' (w115894 (Ps := Ps) g sc.T sc.n q γ) (w652656 g σ sc.n iA w563421 S (γ, τ')) := fun γ τ' =>
    Sum.rec (motive := fun γ => w.w514595 sc₁ τ' (w115894 (Ps := Ps) g sc.T sc.n q γ) (w652656 g σ sc.n iA w563421 S (γ, τ')))
      (fun α => (w055339 α τ').choose) (fun x => (w495434 x τ').choose) γ
  let w353905 : ∀ i : w381627, w.w514595 sc₁ i.1.2 (w115894 (Ps := Ps) g sc.T sc.n q i.1.1) (w652656 g σ sc.n iA w563421 S i.1) :=
    fun i => w577698 i.1.1 i.1.2
  have w372514 : (w381627.card : ℝ) ≤ sc.T ^ 5 := by
    have h1 : w381627.card ≤ Fintype.card (w820567 κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Fintype.card_prod]; exact Finset.card_le_univ _
    calc (w381627.card : ℝ) ≤ (Fintype.card (w820567 κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) := by exact_mod_cast h1
      _ ≤ sc.T ^ 5 := by push_cast; linarith [hcard]
  obtain ⟨hε, he, hN, hG, w122121, ho, hc⟩ := w251110.w499400 sc.w487912 hT₂ he₁ he₂ sc₂.w174030 w372514
    w958299 w916902 (by linarith [sc₁.w935568, sc₁.w487912]) hG₂
  have hst : ∀ i : w820567 κ Ps sc.n × (L ≃ₐ[ℚ] L), w849085 sc₂.n (w652656 g σ sc.n iA w563421 S i) := by
    rintro ⟨γ | x, τ'⟩
    · rw [hn₂]; exact (J γ τ').w321324
    · rw [hn₂]; exact w225903.w468358 σ iA w563421 S h.depth sc.w098468 x τ'
  obtain ⟨Λ, w998640, w579418⟩ := w178017.w889322.w180599 w (sc := sc₂) (sc' := sc₁) w381627 ha0 w353905 hω (hT₁ ▸ hc)
    (hω₁.trans hω₂.symm) (hn₁.trans hn₂.symm) hτ₁ (w019538.trans w049951.symm) hT₁.ge hst hε he w463900 hN hG w122121
    (by rw [hT₁]; exact ho)
  refine ⟨Λ, fun α X' => ?_, fun p α => w579418 _ fun τ' => ?_, fun x X' hX' => ?_⟩
  · refine (w998640 (Sum.inl α) X').trans ?_
    unfold w178017.w897876 w178017.w713064
    refine congrArg (w381257 Finset.univ) (funext fun τ' => ?_)
    rw [dif_pos (show (Sum.inl α, τ') ∈ w381627 from Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)]
    exact congrFun (w055339 α τ').choose_spec X'
  · exact fun hm => ((Finset.mem_filter.mp hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl
  · rw [show Λ.part (Sum.inr x) X' = w.w897876 w381627 w353905 (Sum.inr x) X' from w998640 _ X']
    unfold w178017.w897876
    refine ⟨_, rfl, fun τ' => ?_⟩
    by_cases hm : (Sum.inr x, τ') ∈ w381627
    · right
      simp only [dif_pos hm]
      exact ⟨(w353905 ⟨_, hm⟩).w252960 X' hX', (w495434 x τ').choose_spec X' hX'⟩
    · left
      simp only [dif_neg hm]

end w883580.Field.v690086.w993584.w057328
