module
public import P.M46938
public import P.M24412
public import P.M90108
public import P.M48111
public import P.M43052

@[expose] public section

noncomputable section
namespace w387988.w898504.w264029
open Finset NumberField IsDedekindDomain w944816
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem w807452 {Ω : Type} (μ : w403676 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (E F : Ω → Prop) :
    μ.w987722 E ≤ μ.w987722 (fun ω => E ω ∧ F ω) + μ.w987722 (fun ω => ¬ F ω) := by
  unfold w403676.w987722
  rw [← sum_filter_add_sum_filter_not (μ.supp.filter E) F, filter_filter, filter_filter]
  refine add_le_add (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.2⟩

theorem w738146 {Ω : Type} (A' B C s : Finset Ω) (hs : s ⊆ A') (hB : B.Nonempty) (hC : C.Nonempty) :
    (w403676.v656763 (A' ×ˢ B ×ˢ C)).w987722 (fun ω => ω.1 ∈ s) = #s / #A' := by
  have hf : ((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) = s ×ˢ (B ×ˢ C) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, ha⟩; exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨hs ha, hb, hc⟩, ha⟩
  have h0 : (#(B ×ˢ C) : ℝ) ≠ 0 := by exact_mod_cast (hB.product hC).card_pos.ne'
  have h2 : ((#((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) : ℕ) : ℝ) = #s * #(B ×ˢ C) := by
    rw [hf, card_product]; push_cast; ring
  rw [w099631.w693795]
  calc _ = (#s * #(B ×ˢ C) : ℝ) / #(A' ×ˢ B ×ˢ C) := by congr 1; convert h2 using 3; ext; simp
    _ = _ := by rw [card_product (s := A')]; push_cast; rw [mul_div_mul_right _ _ h0]

theorem w175908 {B C : Finset K} {σ : v750023 K} (R₀ : ℕ) (hB : B.Nonempty) {a : K}
    (ha : a ∉ σ.w757149 B C R₀) (w772803 : a ∈ σ.A') :
    (#C : ℝ) ≤ 2 * #(C.filter fun c => R₀ ≤ σ.w949345 C a c) := by
  have hb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.w949345 C a p.2 < R₀)) := by
    intro h; exact ha (mem_filter.2 ⟨w772803, h⟩)
  have hf : ((B ×ˢ C).filter fun p => σ.w949345 C a p.2 < R₀) = B ×ˢ C.filter fun c => σ.w949345 C a c < R₀ := by
    ext ⟨b, c⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, card_product] at hb
  have hsplit := card_filter_add_card_filter_not (s := C) (fun c => σ.w949345 C a c < R₀)
  have hpos := hB.card_pos
  have : #(C.filter fun c => σ.w949345 C a c < R₀) * 2 < #C := by
    by_contra hc; push Not at hc
    exact hb (by nlinarith)
  have heq : (C.filter fun c => ¬ σ.w949345 C a c < R₀) = C.filter fun c => R₀ ≤ σ.w949345 C a c := by
    ext c; simp
  rw [heq] at hsplit
  have : #C ≤ 2 * #(C.filter fun c => R₀ ≤ σ.w949345 C a c) := by omega
  exact_mod_cast this

theorem w640760 {ε κ : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : v750023 K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.w587621 P A B C ε κ R₀)
    (q : HeightOneSpectrum (𝓞 K)) (k : ℤ)
    (h1 : κ < ((σ.v008408 B C).v003468 fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)).w987722
      fun p => p.1.1 - p.2.1 ∉ w775179 q k) :
    κ / 4 ≤ ((σ.v008408 B C).v003468 fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)).w987722
      fun x => x.1.1 - x.2.1 ∉ w775179 q k ∧ R₀ ≤ σ.w949345 C x.1.1 x.1.2.2 := by
  have hμ := w677773.w586212 hst.1.2.1 hB hC
  set ν := (σ.v008408 B C).v003468 fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1) with hν
  have w446629 := w677773.w245776 (σ.v008408 B C) hμ fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)
  let good : K → Prop := fun a => a ∈ σ.A' ∧ a ∉ σ.w757149 B C R₀
  have hg0 := w819970.w628330 σ.A' B C (fun p : K × K => (p.1 + p.2, v711957 P σ.n p.1))
    (fun a (_ : K) a' (_ : K) => a - a' ∉ w775179 q k) (fun a c => R₀ ≤ σ.w949345 C a c) good
    (fun a ha => by
      have h := w175908 R₀ hB ha.2 ha.1
      convert h using 4
      ext; simp)
  have hg : ν.w987722 (fun x => x.1.1 - x.2.1 ∉ w775179 q k ∧ good x.1.1) ≤
      2 * ν.w987722 (fun x => x.1.1 - x.2.1 ∉ w775179 q k ∧ R₀ ≤ σ.w949345 C x.1.1 x.1.2.2) := hg0
  have hsplit := w807452 ν w446629 (fun x => x.1.1 - x.2.1 ∉ w775179 q k) (fun x => good x.1.1)
  have w373821 : ν.w987722 (fun x => ¬ good x.1.1) ≤ #(σ.w757149 B C R₀) / #σ.A' := by
    rw [hν, w099631.w647791 (σ.v008408 B C) _ hμ (fun ω => ¬ good ω.1)]
    rw [← w738146 σ.A' B C (σ.w757149 B C R₀) (filter_subset _ _) hB hC]
    refine w677773.w000654 _ hμ.1 fun ω hω h => ?_
    have w399353 : ω.1 ∈ σ.A' := by simpa [v750023.v008408, w403676.v656763, mem_product] using (mem_product.1 hω).1
    by_contra hb
    exact h ⟨w399353, hb⟩
  have hA : (0 : ℝ) < #σ.A' := by exact_mod_cast hst.1.2.1.card_pos
  have hlt : (#(σ.w757149 B C R₀) : ℝ) / #σ.A' < κ / 2 := by
    rw [div_lt_iff₀ hA]; exact hst.2.2.1
  linarith

end w387988.w898504.w264029
