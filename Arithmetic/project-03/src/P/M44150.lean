module
public import P.M64160
public import P.M90936

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace w403676
variable {Ω Ω' α β β' γ : Type}

private lemma w915344 (μ : w403676 Ω) (X : Ω → α) :
    μ.w536605 X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.w987722 fun ω' => X ω' = X ω)) := by
  unfold w536605
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  calc negMulLog (μ.w987722 fun ω => X ω = x)
      = ∑ ω ∈ μ.supp with X ω = x, -(μ.w ω * Real.log (μ.w987722 fun ω' => X ω' = x)) := by
        simp only [negMulLog, neg_mul, sum_neg_distrib, ← sum_mul]; rfl
    _ = _ := sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

private lemma w860075 (μ : w403676 Ω) (X : Ω → α) (Y : Ω → β) (h₁ : μ.w321621 X Y)
    (h₂ : μ.w321621 Y X) : μ.w536605 X = μ.w536605 Y := by
  rw [w915344, w915344]
  refine sum_congr rfl fun ω hω => ?_
  have : (μ.w987722 fun ω' => X ω' = X ω) = μ.w987722 fun ω' => Y ω' = Y ω := by
    unfold w987722
    rw [filter_congr fun ω' w399353 => ⟨h₁ ω' w399353 ω hω, h₂ ω' w399353 ω hω⟩]
  rw [this]

private lemma w024483 (μ : w403676 Ω) (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (h₁ : μ.w321621 (fun ω => (X ω, W ω)) Z) (h₂ : μ.w321621 W' fun ω => (W ω, Z ω))
    (h₃ : μ.w321621 (fun ω => (W ω, Z ω)) W') : μ.w974530 X W - μ.w974530 X W' = μ.w974530 Z W := by
  unfold w974530
  have e₁ : μ.w536605 (fun ω => (X ω, W ω)) = μ.w536605 fun ω => (X ω, W ω, Z ω) :=
    w860075 _ _ _ (fun ω hω ω' w399353 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, h₁ ω hω ω' w399353 (by simp only [Prod.mk.injEq]; exact ⟨h.1, h.2⟩)⟩)
      fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e₂ : μ.w536605 (fun ω => (X ω, W' ω)) = μ.w536605 fun ω => (X ω, W ω, Z ω) :=
    w860075 _ _ _ (fun ω hω ω' w399353 h => by
        simp only [Prod.mk.injEq] at h ⊢
        have h' := h₂ ω hω ω' w399353 h.2
        simp only [Prod.mk.injEq] at h'
        exact ⟨h.1, h'⟩)
      fun ω hω ω' w399353 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h₃ ω hω ω' w399353 (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)⟩
  have e₃ : μ.w536605 W' = μ.w536605 fun ω => (Z ω, W ω) :=
    w860075 _ _ _ (fun ω hω ω' w399353 h => by
        have h' := h₂ ω hω ω' w399353 h
        simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.2, h'.1⟩)
      fun ω hω ω' w399353 h => by
        simp only [Prod.mk.injEq] at h
        exact h₃ ω hω ω' w399353 (by simp only [Prod.mk.injEq]; exact ⟨h.2, h.1⟩)
  rw [e₁, e₂, e₃]
  ring

private lemma w736432 (μ : w403676 Ω) {E F : Ω → Prop} (h : ∀ ω ∈ μ.supp, E ω ↔ F ω) :
    μ.w987722 E = μ.w987722 F := by
  unfold w987722
  rw [filter_congr h]

private lemma w476283 {s : Finset Ω} {v : Ω → ℝ} (w573381 : ∑ x ∈ s, v x = 1) (g : Ω → ℝ) (c : ℝ)
    (h : ∀ x, g x = v x * c) : ∑ x ∈ s, g x = c := by
  simp only [h, ← sum_mul, w573381, one_mul]

private lemma w773283 (μ : w403676 Ω) (ν : w403676 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (E : Ω' → Prop) :
    (μ.v227210 ν).w987722 (fun ω => E ω.2) = ν.w987722 E := by
  simp only [w987722, w403676.v227210, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ite_true]
    exact w476283 hμ _ _ fun x => by ring
  · simp [hy]

private lemma w512564 (μ : w403676 Ω) (ν : w403676 Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) :
    (μ.v227210 ν).w536605 (fun ω => X ω.1) = μ.w536605 X := by
  rw [w915344, w915344]
  have hp : ∀ ω : Ω × Ω', ((μ.v227210 ν).w987722 fun ω' => X ω'.1 = X ω.1) = μ.w987722 fun ω' => X ω' = X ω.1 := by
    intro ω
    simp only [w987722, w403676.v227210, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : X x = X ω.1
    · simp only [hx, ite_true]
      exact w476283 hν _ _ fun y => by ring
    · simp [hx]
  simp only [hp]
  simp only [w403676.v227210, sum_product]
  exact sum_congr rfl fun x _ => w476283 hν _ _ fun y => by ring

private lemma w327019 (μ : w403676 Ω) (ν : w403676 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (Y : Ω' → α) :
    (μ.v227210 ν).w536605 (fun ω => Y ω.2) = ν.w536605 Y := by
  rw [w915344, w915344]
  have hp : ∀ ω : Ω × Ω', ((μ.v227210 ν).w987722 fun ω' => Y ω'.2 = Y ω.2) = ν.w987722 fun ω' => Y ω' = Y ω.2 :=
    fun ω => w773283 μ ν hμ fun ω' => Y ω' = Y ω.2
  simp only [hp]
  simp only [w403676.v227210, sum_product_right]
  exact sum_congr rfl fun y _ => w476283 hμ _ _ fun x => by ring

private lemma w379831 (μ : w403676 Ω) (ν : w403676 Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) (Y : Ω → β) :
    (μ.v227210 ν).w974530 (fun ω => X ω.1) (fun ω => Y ω.1) = μ.w974530 X Y :=
  congrArg₂ (· - ·) (w512564 μ ν hν fun ω => (X ω, Y ω)) (w512564 μ ν hν Y)

private lemma w785788 (μ : w403676 Ω) (ν : w403676 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (X : Ω' → α) (Y : Ω' → β) :
    (μ.v227210 ν).w974530 (fun ω => X ω.2) (fun ω => Y ω.2) = ν.w974530 X Y :=
  congrArg₂ (· - ·) (w327019 μ ν hμ fun ω => (X ω, Y ω)) (w327019 μ ν hμ Y)

private lemma w009312 (μ : w403676 Ω) (ν : w403676 Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (g : Ω' → ℝ) :
    (μ.v227210 ν).v359787 (fun ω => g ω.2) = ν.v359787 g := by
  simp only [v359787, w403676.v227210, sum_product_right]
  exact sum_congr rfl fun y _ => w476283 hμ _ _ fun x => by ring

private lemma v515644 {μ : w403676 Ω} (hμ : μ.w249543) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ μ.v359787 g :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hg ω)

private lemma w656302 {s : Finset Ω} (hs : s.Nonempty) : (v656763 s).w249543 := by
  refine ⟨fun _ => by simp only [v656763]; positivity, ?_⟩
  simp only [v656763, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne')

private lemma w611844 {μ : w403676 Ω} {ν : w403676 Ω'} (hμ : μ.w249543) (hν : ν.w249543) : (μ.v227210 ν).w249543 := by
  refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  simp only [w403676.v227210, sum_product, ← mul_sum, hν.2, mul_one, hμ.2]

private lemma w693795 (s : Finset Ω) (E : Ω → Prop) : (v656763 s).w987722 E = #(s.filter E) / #s := by
  simp only [w987722, v656763, sum_const, nsmul_eq_mul, mul_one_div]

private lemma w101446 {μ : w403676 Ω} (hμ : μ.w249543) (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω)
    {E : Ω → Prop} (h : μ.w987722 E = 1) : ∀ ω ∈ μ.supp, E ω := by
  intro ω hω
  by_contra hE
  have hsplit := sum_filter_add_sum_filter_not μ.supp E μ.w
  have hnot : 0 < ∑ x ∈ μ.supp with ¬ E x, μ.w x :=
    sum_pos' (fun x hx => (hpos x (mem_filter.1 hx).1).le) ⟨ω, mem_filter.2 ⟨hω, hE⟩, hpos ω hω⟩
  unfold w987722 at h
  linarith [hμ.2]

end w403676

private lemma w791088 {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∃ m : ℤ, 2 * #(s.filter (m < f ·)) ≤ #s ∧ 2 * #(s.filter (f · < m)) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  let T := (s.image f).filter fun t => #s ≤ 2 * #(s.filter (f · ≤ t))
  have hT : T.Nonempty := by
    refine ⟨(s.image f).max' (hs.image f), mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [filter_true_of_mem fun x hx => le_max' _ _ (mem_image_of_mem f hx)]
    omega
  have w459353 := mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, ?_, ?_⟩
  · have h := card_filter_add_card_filter_not (s := s) fun x => f x ≤ T.min' hT
    simp only [not_le] at h
    omega
  · by_cases hex : ∃ x ∈ s, f x < T.min' hT
    · let U := (s.filter (f · < T.min' hT)).image f
      have hU : U.Nonempty := by
        obtain ⟨x, hx, hlt⟩ := hex
        exact ⟨f x, mem_image_of_mem f (mem_filter.2 ⟨hx, hlt⟩)⟩
      obtain ⟨x, hx, hxt⟩ := mem_image.1 (U.max'_mem hU)
      have htm : U.max' hU < T.min' hT := hxt ▸ (mem_filter.1 hx).2
      have heq : s.filter (f · < T.min' hT) = s.filter (f · ≤ U.max' hU) :=
        filter_congr fun y hy => ⟨fun h => le_max' _ _ (mem_image_of_mem f (mem_filter.2 ⟨hy, h⟩)),
          fun h => lt_of_le_of_lt h htm⟩
      have hnot : ¬ #s ≤ 2 * #(s.filter (f · ≤ U.max' hU)) := fun h =>
        (not_le.2 htm) (T.min'_le _ (mem_filter.2 ⟨hxt ▸ mem_image_of_mem f (mem_filter.1 hx).1, h⟩))
      rw [heq]
      omega
    · push Not at hex
      rw [filter_false_of_mem fun x hx => not_lt.2 (hex x hx)]
      simp

private def w897193 {ι : Type} (s : Finset ι) (f : ι → ℤ) : ℤ := (w791088 s f).choose

private lemma w497486 {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) {x y : ι}
    (h : r.r x y) : w897193 (s.filter (r.r x ·)) f = w897193 (s.filter (r.r y ·)) f := by
  congr 1
  exact filter_congr fun z _ => ⟨fun hz => r.iseqv.trans (r.iseqv.symm h) hz, fun hz => r.iseqv.trans h hz⟩

private lemma w825427 {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) (l : Quotient r) (t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    2 * (w403676.v656763 s).w987722 (fun x => Quotient.mk r x = l ∧ 0 < t * (f x - w897193 (s.filter (r.r x ·)) f)) ≤
      (w403676.v656763 s).w987722 fun x => Quotient.mk r x = l := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective l
  have w394419 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a) = s.filter (r.r a ·) :=
    filter_congr fun x _ => Quotient.eq.trans ⟨r.iseqv.symm, r.iseqv.symm⟩
  have w107372 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a ∧
      0 < t * (f x - w897193 (s.filter (r.r x ·)) f)) =
      (s.filter (r.r a ·)).filter fun x => 0 < t * (f x - w897193 (s.filter (r.r a ·)) f) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he, hp⟩
      have hr : r.r x a := Quotient.eq.1 he
      exact ⟨⟨hx, r.iseqv.symm hr⟩, by rwa [w497486 s r f hr] at hp⟩
    · rintro ⟨⟨hx, hr⟩, hp⟩
      exact ⟨hx, Quotient.sound (r.iseqv.symm hr), by rwa [w497486 s r f (r.iseqv.symm hr)]⟩
  have hm : 2 * #((s.filter (r.r a ·)).filter (w897193 (s.filter (r.r a ·)) f < f ·)) ≤ #(s.filter (r.r a ·)) ∧
      2 * #((s.filter (r.r a ·)).filter (f · < w897193 (s.filter (r.r a ·)) f)) ≤ #(s.filter (r.r a ·)) :=
    (w791088 _ f).choose_spec
  have : 2 * #((s.filter (r.r a ·)).filter fun x => 0 < t * (f x - w897193 (s.filter (r.r a ·)) f)) ≤
      #(s.filter (r.r a ·)) := by
    rcases ht with rfl | rfl
    · simpa only [one_mul, sub_pos] using hm.1
    · simpa only [neg_one_mul, neg_pos, sub_neg] using hm.2
  rw [← w107372, ← w394419] at this
  have key := (Nat.cast_le (α := ℝ)).2 this
  push_cast at key
  rw [w403676.w693795, w403676.w693795, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  convert key

private lemma v232594 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {a c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : v121985 q (a * c) = v121985 q a + v121985 q c := by
  unfold v121985
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hc)]
  ring

private lemma w403316 {ι δ : Type} (r : Setoid ι) (f : ι → δ) (x y : ι) :
    Quotient.mk (r ⊓ Setoid.ker f) x = Quotient.mk (r ⊓ Setoid.ker f) y ↔
      Quotient.mk r x = Quotient.mk r y ∧ f x = f y :=
  Quotient.eq.trans (Setoid.inf_iff_and.trans (and_congr Quotient.eq.symm Setoid.ker_def))

namespace v750023
variable {K : Type} [Field K] [NumberField K] {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K}
  {σ : v750023 K}

private lemma w606226 {ω : K × K × K} (h : ω ∈ (σ.v008408 B C).supp) : ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
  simpa [v750023.v008408, w403676.v656763, mem_product] using h

private lemma w701122 : σ.v008408 B C = (w403676.v656763 σ.A').v227210 ((w403676.v656763 B).v227210 (w403676.v656763 C)) := by
  simp only [v750023.v008408, w403676.v656763, w403676.v227210, card_product, Nat.cast_mul, one_div, mul_inv]

private lemma w008325 (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : (σ.v008408 B C).w249543 :=
  w403676.w656302 (hA.product (hB.product hC))

private lemma w499633 (τ : v750023 K) (f : v750023 K → ℝ) (h : τ.A' = σ.A') (w713276 : σ.A'.Nonempty) :
    v750023.v463997 σ τ {σ with A' := ∅} f = f τ := by
  simp only [v750023.v463997, h, card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by exact_mod_cast w713276.card_pos.ne'), one_mul]

private lemma w396482 (hL : w003576) {ε κ : ℝ} {R₀ : ℕ} (hst : σ.w587621 P A B C ε κ R₀)
    (w547986 : (0 : K) ∉ C) (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.v008408 B C).w974530 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) = 0 ∨
      ε * (σ.v008408 B C).w974530 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) <
        (σ.v008408 B C).w974530 (fun ω => bit ω.1) σ.w355409 := by
  obtain ⟨w573381, -, -, hnc⟩ := hst
  have w300820 := w008325 w573381.2.1 hB hC
  have hG := (hL (σ.v008408 B C) (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) (fun ω => bit ω.1) w300820).1
  by_contra hcon
  push Not at hcon
  obtain ⟨w736210, hle⟩ := hcon
  have w351366 : σ.w630835 P B C - v750023.w630835 P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.v008408 B C).w974530 (fun ω => bit ω.1) σ.w355409 := by
    have h := w403676.w024483 (σ.v008408 B C) (fun ω => ω.2.2) σ.w355409
      (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => bit ω.1)
      (fun ω hω ω' _ h => by
        simp only [v750023.w355409, Prod.mk.injEq] at h
        obtain ⟨hc, hz, -, -⟩ := h
        have hc0 : ω.2.2 ≠ 0 := fun h0 => w547986 (by rw [← h0]; exact (w606226 hω).2.2)
        rw [← hc] at hz
        exact congrArg bit (mul_right_cancel₀ hc0 hz))
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, w403316] at h
        obtain ⟨hz, ⟨hl, hb⟩, hm⟩ := h
        simp only [v750023.w355409, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [v750023.w355409, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, w403316]
        exact ⟨hz, ⟨hl, hb⟩, hm⟩)
    rw [← h]
    show (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.2) σ.w355409 -
      ((σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))) = _
    ring
  have w849384 : σ.w250974 P B C - v750023.w250974 P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.v008408 B C).w974530 (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) := by
    have h := w403676.w024483 (σ.v008408 B C) (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
      (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) (fun ω => bit ω.1)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [w403316] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [w403316]; exact h)
    rw [← h]
    show (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.v008408 B C).w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.v008408 B C).w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))) = _
    ring
  apply hnc {σ with lam := σ.lam ⊓ Setoid.ker bit} {σ with A' := ∅}
  refine ⟨⟨w573381, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [w499633 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl w573381.2.1,
      w499633 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl w573381.2.1, w351366, w849384]
    exact hle
  · rw [w499633 (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl w573381.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm w736210)]

private lemma w465819 (hL : w003576) {ε κ : ℝ} {R₀ : ℕ} (hε : 0 < ε) (hst : σ.w587621 P A B C ε κ R₀)
    (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.v008408 B C).w974530 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) = 0 ∨
      ε * (σ.v008408 B C).w974530 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) <
        (σ.v008408 B C).w974530 (fun ω => bit ω.2.2) σ.w355409 := by
  obtain ⟨w573381, -, -, hnc⟩ := hst
  have w300820 := w008325 w573381.2.1 hB hC
  have hG := (hL (σ.v008408 B C) (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => bit ω.2.2)
    w300820).1
  by_contra hcon
  push Not at hcon
  obtain ⟨w736210, hle⟩ := hcon
  have w079977 : v750023.v225906 P A C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    refine ⟨w573381.1, w573381.2.1, fun a ha a' ha' c hc c' hc' h => ?_, fun a ha a' ha' c hc c' hc' hz hm => ?_,
      fun a ha a' ha' c hc hres => ?_⟩
    · have h' := Setoid.inf_iff_and.1 h
      exact Setoid.inf_iff_and.2 ⟨w573381.2.2.1 a ha a' ha' c hc c' hc' h'.1, h'.2⟩
    · have hm' := Setoid.inf_iff_and.1 hm
      exact Setoid.inf_iff_and.2 ⟨w573381.2.2.2.1 a ha a' ha' c hc c' hc' hz hm'.1, hm'.2⟩
    · exact Setoid.inf_iff_and.2 ⟨w573381.2.2.2.2 a ha a' ha' c hc hres, (Setoid.ker_def.2 rfl : (Setoid.ker bit).r c c)⟩
  have w351366 : σ.w630835 P B C - v750023.w630835 P B C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} =
      (σ.v008408 B C).w974530 (fun ω => bit ω.2.2) σ.w355409 := by
    have h := w403676.w024483 (σ.v008408 B C) (fun ω => ω.2.2) σ.w355409
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))
      (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, w403316] at h
        obtain ⟨hz, hl, hm, hb⟩ := h
        simp only [v750023.w355409, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [v750023.w355409, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, w403316]
        exact ⟨hz, hl, hm, hb⟩)
    rw [← h]
    show (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.2) σ.w355409 -
      ((σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))) = _
    ring
  have w849384 : (σ.v008408 B C).w974530 (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
      σ.w250974 P B C - v750023.w250974 P B C
        {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    have h := w403676.w024483 (σ.v008408 B C) (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [w403316] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [w403316]; exact h)
    have hF := (hL (σ.v008408 B C) (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)) w300820).2.2.2.1
      (fun ω _ ω' _ h => Quotient.sound (Setoid.inf_iff_and.1 (Quotient.exact h)).1)
    show _ ≤ (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.v008408 B C).w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.v008408 B C).w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) +
        (σ.v008408 B C).w974530 (fun ω => ω.1 * ω.2.2)
          (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)))
    linarith
  set τ : v750023 K :=
    {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} with hτ
  apply hnc τ {σ with A' := ∅}
  refine ⟨⟨w079977, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, le_rfl, inf_le_left, inf_le_left⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [w499633 (σ := σ) τ _ rfl w573381.2.1, w499633 (σ := σ) τ _ rfl w573381.2.1, w351366]
    exact hle.trans (mul_le_mul_of_nonneg_left w849384 hε.le)
  · rw [w499633 (σ := σ) τ _ rfl w573381.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm w736210)]

end v750023

end w387988.w898504

namespace w387988.w898504.w363232
open Finset Real NumberField IsDedekindDomain
open scoped Classical

theorem w693658 : w401329 := by
  intro ε κ κ₁ K₁ hε w316566 hκ₁ hK₁ hB R₀ K _ _ P A B C σ w068587 w166251 w372906 w547986 hst q hq
  have hL : w003576 := w112242
  have hA := hst.1.2.1
  have hsA : ∑ a ∈ σ.A', (w403676.v656763 σ.A').w a = 1 := (w403676.w656302 hA).2
  have hsB : ∑ b ∈ B, (w403676.v656763 B).w b = 1 := (w403676.w656302 w068587).2
  have w451795 := v750023.w701122 (σ := σ) (B := B) (C := C)
  set μ₂ := (w403676.v656763 B).v227210 (w403676.v656763 C) with hμ₂
  have w920014 : μ₂.w249543 := w403676.w611844 (w403676.w656302 w068587) (w403676.w656302 w166251)
  set w787383 : K → ℤ := fun a => w897193 (σ.A'.filter (σ.lam.r a ·)) (v121985 q) with w134550
  set w239253 : K → ℤ := fun c => w897193 (C.filter (σ.mu.r c ·)) (v121985 q) with w228946
  have w099937 : ∀ (l : Quotient σ.lam) (s : ℤ), s = 1 ∨ s = -1 →
      2 * (w403676.v656763 σ.A').w987722 (fun a => Quotient.mk σ.lam a = l ∧ 0 < s * (v121985 q a - w787383 a)) ≤
        (w403676.v656763 σ.A').w987722 fun a => Quotient.mk σ.lam a = l :=
    fun l s hs => w825427 σ.A' σ.lam (v121985 q) l s hs
  have w468099 : ∀ (l : Quotient σ.mu) (s : ℤ), s = 1 ∨ s = -1 →
      2 * μ₂.w987722 (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (v121985 q p.2 - w239253 p.2)) ≤
        μ₂.w987722 fun p => Quotient.mk σ.mu p.2 = l := by
    intro l s hs
    have e₁ : μ₂.w987722 (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (v121985 q p.2 - w239253 p.2)) =
        (w403676.v656763 C).w987722 fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (v121985 q c - w239253 c) :=
      w403676.w773283 _ _ hsB fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (v121985 q c - w239253 c)
    have e₂ : μ₂.w987722 (fun p => Quotient.mk σ.mu p.2 = l) = (w403676.v656763 C).w987722 fun c => Quotient.mk σ.mu c = l :=
      w403676.w773283 _ _ hsB fun c => Quotient.mk σ.mu c = l
    rw [e₁, e₂]
    exact w825427 C σ.mu (v121985 q) l s hs
  have w713276 : ∀ x ∈ σ.A', x ≠ 0 := fun x hx h0 => w372906 (by rw [← h0]; exact hst.1.1 hx)
  have w362698 : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => w547986 (by rw [← h0]; exact hx)
  have w557112 : ((w403676.v656763 σ.A').v227210 μ₂).w321621 σ.w355409
      (fun ω => (Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2, v121985 q ω.1 - w787383 ω.1 +
          (v121985 q ω.2.2 - w239253 ω.2.2))) := by
    rw [← w451795]
    intro ω hω ω' w399353 h
    obtain ⟨ha, -, hc⟩ := v750023.w606226 hω
    obtain ⟨ha', -, hc'⟩ := v750023.w606226 w399353
    simp only [v750023.w355409, Prod.mk.injEq] at h
    obtain ⟨hz, hl, hm⟩ := h
    have w472461 : v121985 q ω.1 + v121985 q ω.2.2 = v121985 q ω'.1 + v121985 q ω'.2.2 := by
      rw [← v232594 q (w713276 _ ha) (w362698 _ hc), ← v232594 q (w713276 _ ha') (w362698 _ hc'), hz]
    have w960052 : w787383 ω.1 = w787383 ω'.1 := w497486 σ.A' σ.lam (v121985 q) (Quotient.exact hl)
    have w171211 : w239253 ω.2.2 = w239253 ω'.2.2 := w497486 C σ.mu (v121985 q) (Quotient.exact hm)
    simp only [Prod.mk.injEq]
    refine ⟨hl, hm, ?_⟩
    rw [w960052, w171211]
    linarith
  have w353071 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      (w403676.v656763 σ.A').w974530 (fun a => ρ < ((s * (v121985 q a - w787383 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) = 0 ∨
        ε * (w403676.v656763 σ.A').w974530 (fun a => ρ < ((s * (v121985 q a - w787383 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) <
          ((w403676.v656763 σ.A').v227210 μ₂).w974530 (fun ω => ρ < ((s * (v121985 q ω.1 - w787383 ω.1) : ℤ) : ℝ)) σ.w355409 := by
    intro s ρ _ _
    have h := v750023.w396482 hL hst w547986 w068587 w166251 fun a => ρ < ((s * (v121985 q a - w787383 a) : ℤ) : ℝ)
    have e₁ : (σ.v008408 B C).w974530 (fun ω => ρ < ((s * (v121985 q ω.1 - w787383 ω.1) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.lam ω.1) = (w403676.v656763 σ.A').w974530
          (fun a => ρ < ((s * (v121985 q a - w787383 a) : ℤ) : ℝ)) (fun a => Quotient.mk σ.lam a) := by
      rw [w451795]
      exact w403676.w379831 (w403676.v656763 σ.A') μ₂ w920014.2 (fun a => ρ < ((s * (v121985 q a - w787383 a) : ℤ) : ℝ))
        (fun a => Quotient.mk σ.lam a)
    rw [e₁, w451795] at h
    exact h
  have w743705 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      μ₂.w974530 (fun p => ρ < ((s * (v121985 q p.2 - w239253 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) = 0 ∨
        ε * μ₂.w974530 (fun p => ρ < ((s * (v121985 q p.2 - w239253 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) <
          ((w403676.v656763 σ.A').v227210 μ₂).w974530
            (fun ω => ρ < ((s * (v121985 q ω.2.2 - w239253 ω.2.2) : ℤ) : ℝ)) σ.w355409 := by
    intro s ρ _ _
    have h := v750023.w465819 hL hε hst w068587 w166251 fun c => ρ < ((s * (v121985 q c - w239253 c) : ℤ) : ℝ)
    have e₁ : (σ.v008408 B C).w974530 (fun ω => ρ < ((s * (v121985 q ω.2.2 - w239253 ω.2.2) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.mu ω.2.2) = μ₂.w974530
          (fun p => ρ < ((s * (v121985 q p.2 - w239253 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) := by
      rw [w451795]
      exact w403676.w785788 (w403676.v656763 σ.A') μ₂ hsA (fun p => ρ < ((s * (v121985 q p.2 - w239253 p.2) : ℤ) : ℝ))
        (fun p => Quotient.mk σ.mu p.2)
    rw [e₁, w451795] at h
    exact h
  rcases hB (w403676.v656763 σ.A') μ₂ (fun a => v121985 q a - w787383 a) (fun a => Quotient.mk σ.lam a)
      (fun p => v121985 q p.2 - w239253 p.2) (fun p => Quotient.mk σ.mu p.2) σ.w355409 (w403676.w656302 hA) w920014
      w099937 w468099 w557112 w353071 w743705 with w579418 | ⟨Δ, hΔ, w313408, w354342⟩
  · exfalso
    have hpos : ∀ ω ∈ ((w403676.v656763 σ.A').v227210 μ₂).supp, 0 < ((w403676.v656763 σ.A').v227210 μ₂).w ω := fun ω _ =>
      mul_pos (one_div_pos.2 (by exact_mod_cast hA.card_pos))
        (mul_pos (one_div_pos.2 (by exact_mod_cast w068587.card_pos)) (one_div_pos.2 (by exact_mod_cast w166251.card_pos)))
    have w264725 := w403676.w101446 (w403676.w611844 (w403676.w656302 hA) w920014) hpos w579418
    obtain ⟨b, hb⟩ := w068587
    obtain ⟨c₀, hc₀⟩ := w166251
    obtain ⟨a₀, ha₀⟩ := hA
    have w093696 : ∀ a ∈ σ.A', v121985 q a = w787383 a := fun a ha => by
      have h : v121985 q a - w787383 a = 0 :=
        (w264725 (a, b, c₀) (show (a, b, c₀) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc₀⟩⟩)).1
      omega
    have w776505 : ∀ c ∈ C, v121985 q c = w239253 c := fun c hc => by
      have h : v121985 q c - w239253 c = 0 :=
        (w264725 (a₀, b, c) (show (a₀, b, c) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha₀, mem_product.2 ⟨hb, hc⟩⟩)).2
      omega
    simp only [v750023.v761862, mem_filter] at hq
    rcases hq.2 with h | h
    · exact h fun a ha a' ha' hr => by
        rw [w093696 a ha, w093696 a' ha']
        exact w497486 σ.A' σ.lam (v121985 q) hr
    · exact h fun c hc c' hc' hr => by
        rw [w776505 c hc, w776505 c' hc']
        exact w497486 C σ.mu (v121985 q) hr
  · refine ⟨Δ, w239253, hΔ, fun c _ c' _ h => w497486 C σ.mu (v121985 q) h, ?_, ?_⟩
    · have e : (σ.v008408 B C).v359787 (fun ω => |(v121985 q ω.2.2 : ℝ) - (w239253 ω.2.2 : ℝ)|) =
          μ₂.v359787 fun p => |((v121985 q p.2 - w239253 p.2 : ℤ) : ℝ)| := by
        rw [w451795]
        refine (w403676.w009312 (w403676.v656763 σ.A') μ₂ hsA fun p => |(v121985 q p.2 : ℝ) - (w239253 p.2 : ℝ)|).trans ?_
        push_cast
        rfl
      have w966046 : 0 ≤ (w403676.v656763 σ.A').v359787 fun a => |((v121985 q a - w787383 a : ℤ) : ℝ)| :=
        w403676.v515644 (w403676.w656302 hA) fun _ => abs_nonneg _
      have w100907 : (w403676.v656763 σ.A').v359787 (fun a => |((v121985 q a - w787383 a : ℤ) : ℝ)|) +
          μ₂.v359787 (fun p => |((v121985 q p.2 - w239253 p.2 : ℤ) : ℝ)|) ≤ K₁ * Δ := w354342
      rw [e]
      linarith
    · rw [w451795]
      refine w313408.trans (le_of_eq (w403676.w736432 _ fun p hp => ?_))
      have hw : σ.w355409 p.1 = σ.w355409 p.2 := by simp only [w403676.v003468, mem_filter] at hp; exact hp.2
      have hm : w239253 p.1.2.2 = w239253 p.2.2.2 :=
        w497486 C σ.mu (v121985 q) (Quotient.exact (congrArg (fun w => w.2.2) hw))
      show (Δ : ℤ) ≤ |v121985 q p.1.2.2 - w239253 p.1.2.2 - (v121985 q p.2.2.2 - w239253 p.2.2.2)| ↔ _
      rw [hm, sub_sub_sub_cancel_right]

end w387988.w898504.w363232
