module
public import P.M46938
public import P.M24412
public import P.M56770
public import P.M95083

@[expose] public section

noncomputable section
namespace w387988.w898504.w677773
open Finset NumberField IsDedekindDomain w944816 w735119
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem w445317 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (w403676.v656763 s).w249543 := by
  refine ⟨fun _ => by simp [w403676.v656763], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [w403676.v656763, this]

theorem w586212 {B C : Finset K} {σ : v750023 K} (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (σ.v008408 B C).w249543 :=
  w445317 (hA.product (hB.product hC))

theorem w000654 {Ω : Type} (μ : w403676 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.w987722 E ≤ μ.w987722 F := by
  unfold w403676.w987722
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω
  intro ω hω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem w245776 {Ω γ : Type} (μ : w403676 Ω) (hμ : μ.w249543) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (μ.v003468 W).w p := by
  unfold w403676.v003468
  exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (sum_nonneg fun ω _ => hμ.1 ω)

theorem w015116 {C : Finset K} (σ : v750023 K) {ω ω' : K × K × K} (h : σ.w355409 ω = σ.w355409 ω') :
    σ.w949345 C ω.1 ω.2.2 = σ.w949345 C ω'.1 ω'.2.2 := by
  simp only [v750023.w355409, Prod.mk.injEq, Quotient.eq] at h
  obtain ⟨hz, hl, hm⟩ := h
  unfold v750023.w949345
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans (σ.lam.iseqv.symm hl) h2, σ.mu.iseqv.trans (σ.mu.iseqv.symm hm) h3⟩
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans hl h2, σ.mu.iseqv.trans hm h3⟩


theorem w545477 {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : v750023 K}
    (hB : B.Nonempty) (hC : C.Nonempty) (w547986 : (0 : K) ∉ C) (w573381 : σ.v225906 P A C) (q : HeightOneSpectrum (𝓞 K))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ) (R₀ : ℕ) (τ : Quotient σ.F → ℤ × Set K) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (h : κ' ≤ (σ.v008408 B C).w987722 fun ω =>
      (v538031 q m Δ ω.2.2, w055047 q (lift Δ + v538031 q m Δ ω.2.2) ω.2.2) = τ (Quotient.mk σ.F (ω.1, ω.2.2)) ∧
        R₀ ≤ σ.w949345 C ω.1 ω.2.2) :
    κ' ^ 2 ≤ σ.w062294 B C q Δ R₀ := by
  set μ := σ.v008408 B C with w795119
  have hμ : μ.w249543 := w586212 w573381.2.1 hB hC
  set T : K × K × K → ℤ × Set K := fun ω => (v538031 q m Δ ω.2.2, w055047 q (lift Δ + v538031 q m Δ ω.2.2) ω.2.2)
  let rep : K × Quotient σ.lam × Quotient σ.mu → K × K × K := fun w =>
    if hw : ∃ ω ∈ μ.supp, σ.w355409 ω = w then hw.choose else (0, 0, 0)
  have hrep : ∀ ω ∈ μ.supp, rep (σ.w355409 ω) ∈ μ.supp ∧ σ.w355409 (rep (σ.w355409 ω)) = σ.w355409 ω := by
    intro ω hω
    have hw : ∃ ω' ∈ μ.supp, σ.w355409 ω' = σ.w355409 ω := ⟨ω, hω, rfl⟩
    simp only [rep, hw, ↓reduceDIte]
    exact hw.choose_spec
  let τ' : K × Quotient σ.lam × Quotient σ.mu → ℤ × Set K := fun w =>
    τ (Quotient.mk σ.F ((rep w).1, (rep w).2.2))
  let G : K × Quotient σ.lam × Quotient σ.mu → Prop := fun w => R₀ ≤ σ.w949345 C (rep w).1 (rep w).2.2
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
    intro ω hω
    simpa [w795119, v750023.v008408, w403676.v656763, mem_product] using hω
  have hF : ∀ ω ∈ μ.supp, Quotient.mk σ.F ((rep (σ.w355409 ω)).1, (rep (σ.w355409 ω)).2.2) = Quotient.mk σ.F (ω.1, ω.2.2) := by
    intro ω hω
    obtain ⟨hr, hw⟩ := hrep ω hω
    have h1 := hsupp _ hr
    have h2 := hsupp ω hω
    simp only [v750023.w355409, Prod.mk.injEq, Quotient.eq] at hw
    exact Quotient.sound (w573381.2.2.2.1 _ h1.1 _ h2.1 _ h1.2.2 _ h2.2.2 hw.1 hw.2.2)
  have hG : ∀ ω ∈ μ.supp, G (σ.w355409 ω) ↔ R₀ ≤ σ.w949345 C ω.1 ω.2.2 := by
    intro ω hω
    simp only [G]
    rw [w015116 σ (hrep ω hω).2]
  have h' : κ' ≤ μ.w987722 fun ω => T ω = τ' (σ.w355409 ω) ∧ G (σ.w355409 ω) := by
    refine h.trans (w000654 μ hμ.1 fun ω hω hE => ?_)
    refine ⟨?_, (hG ω hω).2 hE.2⟩
    simp only [τ', T]
    rw [hF ω hω]
    exact hE.1
  have hsq := w147495.w424790 μ σ.w355409 T τ' G hμ hκ' h'
  refine hsq.trans (w000654 _ (w245776 μ hμ σ.w355409) fun x hx hE => ?_)
  have hx' : x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp := by
    simp only [w403676.v003468, mem_filter, mem_product] at hx
    exact hx.1
  refine ⟨(hG x.1 hx'.1).1 hE.2, ?_⟩
  have hc0 : x.1.2.2 ≠ 0 := fun h0 => w547986 (h0 ▸ (hsupp _ hx'.1).2.2)
  obtain ⟨hl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hE.1
  have hmem : x.2.2.2 ∈ w055047 q (lift Δ + v538031 q m Δ x.1.2.2) x.1.2.2 := by
    rw [hs]
    simp [w055047]
  exact w071636 q m hΔ hc0 hmem

end w387988.w898504.w677773
