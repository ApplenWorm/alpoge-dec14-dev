module
public import P.M46938
public import P.M24412
public import P.M90108

@[expose] public section

noncomputable section
namespace w387988.w898504.w730416.w743238
open Finset Real NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section Laws
variable {Ω Ω₁ Ω₂ α β : Type}

private lemma w890981 (μ : w403676 Ω) (X : Ω → α) :
    μ.w536605 X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.w987722 fun ω' => X ω' = X ω) := by
  unfold w403676.w536605
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      μ.w ω * -Real.log (μ.w987722 fun ω' => X ω' = X ω) = μ.w ω * -Real.log (μ.w987722 fun ω' => X ω' = x) := by
    intro ω hω
    rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl h, ← sum_mul]
  simp only [Real.negMulLog, w403676.w987722]
  ring

private lemma w860075 (μ : w403676 Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.w536605 X = μ.w536605 Y := by
  rw [w890981, w890981]
  refine sum_congr rfl fun ω _ => ?_
  have hp : (μ.w987722 fun ω' => X ω' = X ω) = μ.w987722 fun ω' => Y ω' = Y ω := by
    unfold w403676.w987722
    exact sum_congr (filter_congr fun ω' _ => h ω ω') fun _ _ => rfl
  rw [hp]

private lemma w246003 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (h₂ : μ₂.w249543) (E : Ω₁ → Prop) :
    (μ₁.v227210 μ₂).w987722 (fun ω => E ω.1) = μ₁.w987722 E := by
  unfold w403676.w987722 w403676.v227210
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE, ← mul_sum, h₂.2]

private lemma w051316 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (h₁ : μ₁.w249543) (E : Ω₂ → Prop) :
    (μ₁.v227210 μ₂).w987722 (fun ω => E ω.2) = μ₂.w987722 E := by
  unfold w403676.w987722 w403676.v227210
  rw [sum_filter, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  by_cases hE : E b <;> simp [hE, ← sum_mul, h₁.2]

private lemma w445317 {s : Finset Ω} (hs : s.Nonempty) : (w403676.v656763 s).w249543 := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp [w403676.v656763], ?_⟩
  simp only [w403676.v656763, sum_const, nsmul_eq_mul]
  field_simp

end Laws

private lemma w036910 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K) :
    v711957 P n x = v711957 P n y ↔ ∀ q ∈ P, x - y ∈ w944816.w775179 q (n q) := by
  constructor
  · intro h q hq
    exact (w944816.w861951 q n x y hq).1 (congrFun h q)
  · intro h
    funext q
    by_cases hq : q ∈ P
    · exact (w944816.w861951 q n x y hq).2 (h q hq)
    · simp [v711957, hq]

private lemma w517921 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (x y : K) :
    v711957 P (Function.update n q (n q + 1)) x = v711957 P (Function.update n q (n q + 1)) y ↔
      v711957 P n x = v711957 P n y ∧ x - y ∈ w944816.w775179 q (n q + 1) := by
  simp only [w036910]
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, by simpa using h q hq⟩
    have h1 := h q' hq'
    by_cases w985840 : q' = q
    · rw [w985840] at h1 ⊢
      simp only [Function.update_self] at h1
      exact w944816.w534520 q (by omega : n q ≤ n q + 1) h1
    · simpa [Function.update_of_ne w985840] using h1
  · rintro ⟨h, h'⟩ q' hq'
    by_cases w985840 : q' = q
    · rw [w985840]
      simpa using h'
    · simpa [Function.update_of_ne w985840] using h q' hq'

omit [NumberField K] in
private lemma v297960 (S : AddSubgroup K) (a a' : K) : (a : K ⧸ S) = a' ↔ a - a' ∈ S := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]

private lemma w678540 {Ω : Type} (μ : w403676 Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) {γ : Type}
    (S : Ω → γ) :
    μ.w974530 Z (fun ω => (S ω, v711957 P n (Z ω))) -
        μ.w974530 Z (fun ω => (S ω, v711957 P (Function.update n q (n q + 1)) (Z ω))) =
      μ.w974530 (fun ω => (Z ω : K ⧸ w944816.w775179 q (n q + 1))) (fun ω => (S ω, v711957 P n (Z ω))) := by
  have e1 : μ.w536605 (fun ω => (Z ω, (S ω, v711957 P n (Z ω)))) =
      μ.w536605 (fun ω => (Z ω, (S ω, v711957 P (Function.update n q (n q + 1)) (Z ω)))) := by
    refine w860075 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
  have e2 : μ.w536605 (fun ω => (S ω, v711957 P (Function.update n q (n q + 1)) (Z ω))) =
      μ.w536605 (fun ω => ((Z ω : K ⧸ w944816.w775179 q (n q + 1)), (S ω, v711957 P n (Z ω)))) := by
    refine w860075 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, w517921 n hq, v297960]
    tauto
  unfold w403676.w974530
  rw [e1, e2]
  ring

private lemma w139322 {Ω : Type} (μ : w403676 Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) :
    μ.w974530 Z (fun ω => v711957 P n (Z ω)) -
        μ.w974530 Z (fun ω => v711957 P (Function.update n q (n q + 1)) (Z ω)) =
      μ.w974530 (fun ω => (Z ω : K ⧸ w944816.w775179 q (n q + 1))) (fun ω => v711957 P n (Z ω)) := by
  have e1 : μ.w536605 (fun ω => (Z ω, v711957 P n (Z ω))) =
      μ.w536605 (fun ω => (Z ω, v711957 P (Function.update n q (n q + 1)) (Z ω))) := by
    refine w860075 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
  have e2 : μ.w536605 (fun ω => v711957 P (Function.update n q (n q + 1)) (Z ω)) =
      μ.w536605 (fun ω => ((Z ω : K ⧸ w944816.w775179 q (n q + 1)), v711957 P n (Z ω))) := by
    refine w860075 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, w517921 n hq, v297960]
    tauto
  unfold w403676.w974530
  rw [e1, e2]
  ring

private lemma w701122 (σ : v750023 K) (B C : Finset K) :
    σ.v008408 B C = (w403676.v656763 σ.A').v227210 (w403676.v656763 (B ×ˢ C)) := by
  simp only [v750023.v008408, w403676.v656763, w403676.v227210]
  congr 1
  funext p
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem w148377 {ε κ : ℝ} (hA : w652399 ε κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : v750023 K} (hB : B.Nonempty) (hC : C.Nonempty)
    (hst : σ.w587621 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    κ < ((σ.v008408 B C).v003468 fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)).w987722
      fun p => p.1.1 - p.2.1 ∉ w944816.w775179 q (σ.n q + 1) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hV := hst.1
  have w713276 : σ.A'.Nonempty := hV.2.1
  set S := w944816.w775179 q (σ.n q + 1) with hS
  set n' := Function.update σ.n q (σ.n q + 1) with hn'
  have hP₁ : (w403676.v656763 σ.A').w249543 := w445317 w713276
  have hP₂ : (w403676.v656763 (B ×ˢ C)).w249543 := w445317 (hB.product hC)
  have w451795 := w701122 σ B C
  have w557112 : ((w403676.v656763 σ.A').v227210 (w403676.v656763 (B ×ˢ C))).w321621
      (fun ω : K × K × K => (ω.1 + ω.2.1, v711957 P σ.n ω.1))
      (fun ω => (v711957 P σ.n ω.1, v711957 P σ.n ω.2.1, (ω.1 : K ⧸ S) + (ω.2.1 : K ⧸ S))) := by
    intro ω _ ω' _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hs, hr⟩ := h
    refine ⟨hr, ?_, by rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hs]⟩
    rw [w036910] at hr ⊢
    intro q' hq'
    have hb : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hs
    rw [hb]
    exact neg_mem (hr q' hq')
  have w313408 : (((w403676.v656763 σ.A').v227210 (w403676.v656763 (B ×ˢ C))).v003468
      (fun ω : K × K × K => (ω.1 + ω.2.1, v711957 P σ.n ω.1))).w987722
        (fun p => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) ≤ κ := by
    have w000881 : (fun p : (K × K × K) × (K × K × K) => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) =
        fun p => p.1.1 - p.2.1 ∉ S := by
      funext p
      simp only [ne_eq, v297960]
    rw [w000881, ← w451795]
    exact hle
  have w569935 := hA (w403676.v656763 σ.A') (w403676.v656763 (B ×ˢ C)) (fun a => (a : K ⧸ S)) (fun a => v711957 P σ.n a)
    (fun p : K × K => (p.1 : K ⧸ S)) (fun p => v711957 P σ.n p.1)
    (fun ω : K × K × K => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) hP₁ hP₂ w557112 w313408
  have t1 : (w403676.v656763 σ.A').w974530 (fun a => (a : K ⧸ S)) (fun a => v711957 P σ.n a) =
      (σ.v008408 B C).w974530 (fun ω => (ω.1 : K ⧸ S)) (fun ω => v711957 P σ.n ω.1) := by
    rw [w451795]
    exact (w099631.w282982 _ _ _ _ _ _
      fun E => w246003 _ _ hP₂ fun a : K => E ((a : K ⧸ S), v711957 P σ.n a)).symm
  have t2 : (w403676.v656763 (B ×ˢ C)).w974530 (fun p : K × K => (p.1 : K ⧸ S)) (fun p => v711957 P σ.n p.1) =
      (σ.v008408 B C).w974530 (fun ω => (ω.2.1 : K ⧸ S)) (fun ω => v711957 P σ.n ω.2.1) := by
    rw [w451795]
    exact (w099631.w282982 _ _ _ _ _ _
      fun E => w051316 _ _ hP₁ fun p : K × K => E ((p.1 : K ⧸ S), v711957 P σ.n p.1)).symm
  rw [t1, t2, ← w451795] at w569935
  refine hst.2.2.2 ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ ⟨⟨?_, Or.inl rfl, ?_, ?_, ?_⟩, ?_,
    Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun a ha a' ha' c hc h => hV.2.2.2.2 a ha a' ha' c hc ((w517921 σ.n hq a a').1 h).1⟩
  · exact disjoint_empty_right _
  · exact union_empty _
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, le_rfl, le_rfl⟩
      show σ.n q' ≤ Function.update σ.n q (σ.n q + 1) q'
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast w713276.card_pos.ne'
    have w850081 : ∀ f : v750023 K → ℝ, v750023.v463997 σ ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ f =
        f ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ := by
      intro f
      simp [v750023.v463997, hc]
    rw [w850081, w850081]
    have e1 := w678540 (σ.v008408 B C) σ.n hq (fun ω : K × K × K => ω.1) (fun ω => ω.1 + ω.2.1)
    have e2 := w139322 (σ.v008408 B C) σ.n hq (fun ω : K × K × K => ω.1)
    have w694113 := w139322 (σ.v008408 B C) σ.n hq (fun ω : K × K × K => ω.2.1)
    have hl : v750023.v008408 B C ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ = σ.v008408 B C := rfl
    rw [← hn', ← hS] at e1 e2 w694113
    have w376330 := congrArg (fun t => ε * t) e2
    have w447797 := congrArg (fun t => ε * t) w694113
    simp only [v750023.w630835, v750023.w250974, hl]
    linarith

end w387988.w898504.w730416.w743238
