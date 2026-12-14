module
public import P.M46938

@[expose] public section

namespace w387988.w898504
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]

namespace v750023
variable (σ : v750023 K) (C : Finset K)

private noncomputable def v500975 (y : K × K) : Finset (K × K) :=
  (σ.A' ×ˢ C).filter fun p => p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2

private noncomputable def w479701 (y : K × K) : Finset K := (σ.v500975 C y).image Prod.snd


private lemma w956886 {y p : K × K} :
    p ∈ σ.v500975 C y ↔ p ∈ σ.A' ×ˢ C ∧ p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2 :=
  mem_filter

private lemma w956153 {y : K × K} (hy : y ∈ σ.A' ×ˢ C) : y ∈ σ.v500975 C y :=
  (σ.w956886 C).2 ⟨hy, rfl, σ.lam.iseqv.refl _, σ.mu.iseqv.refl _⟩

private lemma w890947 {y p : K × K} (hp : p ∈ σ.v500975 C y) : σ.v500975 C p = σ.v500975 C y := by
  obtain ⟨-, h1, h2, h3⟩ := (σ.w956886 C).1 hp
  ext z
  rw [σ.w956886 C, σ.w956886 C]
  constructor
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1, σ.lam.iseqv.trans h2 l, σ.mu.iseqv.trans h3 m⟩
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1.symm, σ.lam.iseqv.trans (σ.lam.iseqv.symm h2) l,
      σ.mu.iseqv.trans (σ.mu.iseqv.symm h3) m⟩

private lemma w222109 {y p : K × K} (hy : y ∈ σ.A' ×ˢ C) (hp : p ∈ σ.v500975 C y) : y ∈ σ.v500975 C p := by
  rw [σ.w890947 C hp]; exact σ.w956153 C hy

private lemma w592271 (y : K × K) : σ.v500975 C y ⊆ σ.A' ×ˢ C := filter_subset _ _

private lemma v304991 (h0 : (0 : K) ∉ C) (y : K × K) : Set.InjOn Prod.snd (σ.v500975 C y : Set (K × K)) := by
  intro p hp p' hp' e
  obtain ⟨w357838, h1, -⟩ := (σ.w956886 C).1 hp
  obtain ⟨-, w860464, -⟩ := (σ.w956886 C).1 hp'
  have hc : p.2 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 w357838).2)
  have : p.1 = p'.1 := by
    rw [← e] at w860464
    exact mul_right_cancel₀ hc (h1.trans w860464.symm)
  exact Prod.ext this e

private lemma w736603 (h0 : (0 : K) ∉ C) (y : K × K) : #(σ.w479701 C y) = #(σ.v500975 C y) :=
  card_image_of_injOn (σ.v304991 C h0 y)

private lemma w878462 (h0 : (0 : K) ∉ C) (y : K × K) (g : K → ℝ) :
    ∑ c ∈ σ.w479701 C y, g c = ∑ p ∈ σ.v500975 C y, g p.2 :=
  sum_image (σ.v304991 C h0 y)

private lemma w966394 {y p : K × K} (hp : p ∈ σ.v500975 C y) : σ.w479701 C p = σ.w479701 C y := by
  rw [w479701, w479701, σ.w890947 C hp]

private lemma w360002 {y : K × K} {c : K} (hc : c ∈ σ.w479701 C y) : c ∈ C ∧ σ.mu.r y.2 c := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  obtain ⟨w357838, -, -, h⟩ := (σ.w956886 C).1 hp
  exact ⟨(mem_product.1 w357838).2, h⟩

private lemma w438814 (h : K × K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.v500975 C y, h p) / #(σ.v500975 C y) = ∑ y ∈ σ.A' ×ˢ C, h y := by
  calc ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.v500975 C y, h p) / #(σ.v500975 C y)
      = ∑ y ∈ σ.A' ×ˢ C, ∑ p ∈ σ.A' ×ˢ C, if p ∈ σ.v500975 C y then h p / #(σ.v500975 C p) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (σ.w592271 C y)]
        exact sum_congr rfl fun p hp => by rw [σ.w890947 C hp]
    _ = ∑ p ∈ σ.A' ×ˢ C, ∑ y ∈ σ.A' ×ˢ C, if y ∈ σ.v500975 C p then h p / #(σ.v500975 C p) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun y hy => ?_
        by_cases hpy : p ∈ σ.v500975 C y
        · simp only [hpy, σ.w222109 C hy hpy, ↓reduceIte]
        · have hyp : y ∉ σ.v500975 C p := fun h => hpy (σ.w222109 C hp h)
          simp only [hpy, hyp, ↓reduceIte]
    _ = ∑ p ∈ σ.A' ×ˢ C, h p := by
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 (σ.w592271 C p), nsmul_eq_mul]
        have : (0 : ℝ) < #(σ.v500975 C p) := by exact_mod_cast card_pos.2 ⟨p, σ.w956153 C hp⟩
        field_simp

private lemma w793846 (h0 : (0 : K) ∉ C) (G : Finset K → K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ c ∈ σ.w479701 C y, G (σ.w479701 C y) c) / #(σ.w479701 C y) =
      ∑ y ∈ σ.A' ×ˢ C, G (σ.w479701 C y) y.2 := by
  rw [← σ.w438814 C (fun p => G (σ.w479701 C p) p.2)]
  refine sum_congr rfl fun y _ => ?_
  rw [σ.w878462 C h0, σ.w736603 C h0]
  congr 1
  exact sum_congr rfl fun p hp => by rw [σ.w966394 C hp]

private lemma w457654 (B : Finset K) (F : K → K → ℝ) :
    ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, F ω.1 ω.2.2 = #B * ∑ y ∈ σ.A' ×ˢ C, F y.1 y.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]

private lemma w427265 {B : Finset K} {ω w644953 : K × K × K} (hω : ω ∈ σ.A' ×ˢ B ×ˢ C) :
    σ.w355409 ω = σ.w355409 w644953 ↔ (ω.1, ω.2.2) ∈ σ.v500975 C (w644953.1, w644953.2.2) := by
  rw [σ.w956886 C]
  obtain ⟨ha, hbc⟩ := mem_product.1 hω
  have hc := (mem_product.1 hbc).2
  simp only [v750023.w355409, Prod.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e, l, m⟩
    exact ⟨mem_product.2 ⟨ha, hc⟩, e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
  · rintro ⟨-, e, l, m⟩
    exact ⟨e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩

private lemma w864235 {B : Finset K} (hB : B.Nonempty) (f : K → K → ℝ) :
    (σ.v008408 B C).v359787 (fun ω => f ω.1 ω.2.2) = (∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / #(σ.A' ×ˢ C) := by
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  show ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, 1 / (#(σ.A' ×ˢ B ×ˢ C) : ℝ) * f ω.1 ω.2.2 = _
  rw [← mul_sum, σ.w457654 C B f, card_product, card_product, card_product]
  push_cast
  calc 1 / ((#σ.A' : ℝ) * (#B * #C)) * (#B * ∑ y ∈ σ.A' ×ˢ C, f y.1 y.2)
      = #B * (((#B : ℕ) : ℝ)⁻¹ * ((∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / (#σ.A' * #C))) := by ring
    _ = _ := by rw [mul_inv_cancel_left₀ hb]

private lemma w594931 {B : Finset K} (hB : B.Nonempty) (h0 : (0 : K) ∉ C) (E : K → K → K → Prop) :
    ((σ.v008408 B C).v003468 σ.w355409).w987722 (fun p => E p.1.1 p.1.2.2 p.2.2.2) =
      (∑ y ∈ σ.A' ×ˢ C, (#((σ.w479701 C y).filter (E y.1 y.2)) : ℝ) / #(σ.w479701 C y)) / #(σ.A' ×ˢ C) := by
  set X := σ.A' ×ˢ B ×ˢ C with hX
  set Y := σ.A' ×ˢ C with hY
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hXY : (#X : ℝ) = #B * #Y := by simp only [hX, hY, card_product]; push_cast; ring
  have hpr : ∀ w644953 ∈ X, (σ.v008408 B C).w987722 (fun ω => σ.w355409 ω = σ.w355409 w644953) =
      #B * #(σ.v500975 C (w644953.1, w644953.2.2)) / #X := by
    intro w644953 _
    rw [w403676.w987722, sum_filter]
    refine Eq.trans (b := ∑ ω ∈ X, if (ω.1, ω.2.2) ∈ σ.v500975 C (w644953.1, w644953.2.2) then 1 / (#X : ℝ) else 0)
      (sum_congr rfl fun ω hω => ?_) ?_
    · by_cases h : (ω.1, ω.2.2) ∈ σ.v500975 C (w644953.1, w644953.2.2) <;> simp [h, σ.w427265 C hω, v750023.v008408, w403676.v656763, hX]
    rw [σ.w457654 C B (fun a c => if (a, c) ∈ σ.v500975 C (w644953.1, w644953.2.2) then 1 / (#X : ℝ) else 0)]
    rw [sum_ite_mem, inter_eq_right.2 (σ.w592271 C _), sum_const, nsmul_eq_mul]
    ring
  rw [w403676.w987722, sum_filter]
  have hsupp : ((σ.v008408 B C).v003468 σ.w355409).supp = (X ×ˢ X).filter (fun p => σ.w355409 p.1 = σ.w355409 p.2) := by
    ext p; simp [w403676.v003468, v750023.v008408, w403676.v656763, hX]
  rw [hsupp, sum_filter, sum_product]
  refine Eq.trans (b := ∑ ω ∈ X, (#((σ.w479701 C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) : ℝ) /
    #(σ.w479701 C (ω.1, ω.2.2)) / #Y / #B) (sum_congr rfl fun ω hω => ?_) ?_
  · set v : ℝ := 1 / (#X : ℝ) * (1 / #X) / (#B * #(σ.v500975 C (ω.1, ω.2.2)) / #X) with w573381
    have hy : (ω.1, ω.2.2) ∈ Y :=
      mem_product.2 ⟨(mem_product.1 hω).1, (mem_product.1 (mem_product.1 hω).2).2⟩
    have hcpos : (0 : ℝ) < #(σ.v500975 C (ω.1, ω.2.2)) := by
      exact_mod_cast (card_pos.2 ⟨_, σ.w956153 C hy⟩)
    refine Eq.trans (b := ∑ ω' ∈ X, if (ω'.1, ω'.2.2) ∈ σ.v500975 C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 ω'.2.2 then v else 0)
      (sum_congr rfl fun ω' w399353 => ?_) ?_
    · have hw : ((σ.v008408 B C).v003468 σ.w355409).w (ω, ω') = v := by
        show (σ.v008408 B C).w ω * (σ.v008408 B C).w ω' / (σ.v008408 B C).w987722 (fun x => σ.w355409 x = σ.w355409 ω) = v
        rw [hpr ω hω]; rfl
      have e1 : σ.w355409 ω = σ.w355409 ω' ↔ (ω'.1, ω'.2.2) ∈ σ.v500975 C (ω.1, ω.2.2) := eq_comm.trans (σ.w427265 C w399353)
      by_cases h1 : (ω'.1, ω'.2.2) ∈ σ.v500975 C (ω.1, ω.2.2) <;> by_cases h2 : E ω.1 ω.2.2 ω'.2.2 <;>
        simp [h1, h2, hw, e1]
    rw [σ.w457654 C B (fun a c => if (a, c) ∈ σ.v500975 C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 c then v else 0)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : Y.filter (fun y => y ∈ σ.v500975 C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 y.2) =
        (σ.v500975 C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨σ.w592271 C _ h.1, h.1, h.2⟩⟩
    have hvf : #((σ.w479701 C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) =
        #((σ.v500975 C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2)) := by
      rw [v750023.w479701, filter_image]
      exact card_image_of_injOn ((σ.v304991 C h0 _).mono (by intro p hp; exact (mem_filter.1 hp).1))
    rw [hf, hvf, σ.w736603 C h0, w573381, hXY]
    field_simp
  rw [σ.w457654 C B (fun a c => (#((σ.w479701 C (a, c)).filter (E a c)) : ℝ) / #(σ.w479701 C (a, c)) / #Y / #B)]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  field_simp

private lemma w820793 {B : Finset K} (hB : B.Nonempty) {κ : ℝ} (hκ : κ ≤ 1 / 2) {R₀ : ℕ}
    (w373821 : (#(σ.w757149 B C R₀) : ℝ) < κ / 2 * #σ.A') :
    (#(σ.A' ×ˢ C) : ℝ) ≤ 4 * #((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.v500975 C y)) := by
  have w633376 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have key : ∀ a ∈ σ.A', (#(C.filter fun c => #(σ.v500975 C (a, c)) < R₀) : ℝ) ≤
      #C / 2 + (if a ∈ σ.w757149 B C R₀ then (#C : ℝ) / 2 else 0) := by
    intro a ha
    by_cases hb : a ∈ σ.w757149 B C R₀
    · simp only [hb, ↓reduceIte]
      have : (#(C.filter fun c => #(σ.v500975 C (a, c)) < R₀) : ℝ) ≤ #C := by
        exact_mod_cast card_filter_le _ _
      linarith
    · simp only [hb, ↓reduceIte]
      have hnb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.w949345 C a p.2 < R₀)) :=
        fun h => hb (mem_filter.2 ⟨ha, h⟩)
      have e2 : #((B ×ˢ C).filter fun p => σ.w949345 C a p.2 < R₀) =
          #B * #(C.filter fun c => σ.w949345 C a c < R₀) := by
        rw [card_filter, sum_product, card_filter]; simp
      rw [e2] at hnb
      have h2 : (2 * (#B * #(C.filter fun c => σ.w949345 C a c < R₀)) : ℝ) < #B * #C := by
        exact_mod_cast not_le.1 hnb
      have e : #(C.filter fun c => #(σ.v500975 C (a, c)) < R₀) = #(C.filter fun c => σ.w949345 C a c < R₀) := rfl
      rw [e]
      nlinarith
  have w133564 : #((σ.A' ×ˢ C).filter fun y => #(σ.v500975 C y) < R₀) =
      ∑ a ∈ σ.A', #(C.filter fun c => #(σ.v500975 C (a, c)) < R₀) := by
    simp only [card_filter]
    rw [sum_product]
  have hsum : (#((σ.A' ×ˢ C).filter fun y => #(σ.v500975 C y) < R₀) : ℝ) ≤
      #σ.A' * #C / 2 + #(σ.w757149 B C R₀) * #C / 2 := by
    rw [w133564, Nat.cast_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    have hsub : σ.w757149 B C R₀ ⊆ σ.A' := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have w446516 := card_filter_add_card_filter_not (s := σ.A' ×ˢ C) (fun y => R₀ ≤ #(σ.v500975 C y))
  simp_rw [not_le] at w446516
  have w475648 : (#((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.v500975 C y)) : ℝ) +
      #((σ.A' ×ˢ C).filter fun y => #(σ.v500975 C y) < R₀) = #σ.A' * #C := by
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast w446516
  rw [card_product, Nat.cast_mul]
  have hC : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ #σ.A' := Nat.cast_nonneg _
  nlinarith

end v750023

private noncomputable def v918387 (Γ : Finset K) : K := if h : Γ.Nonempty then h.choose else 0

omit [NumberField K] in
private lemma w668783 {Γ : Finset K} (h : Γ.Nonempty) : v918387 Γ ∈ Γ := by
  simp only [v918387, h, ↓reduceDIte]
  exact h.choose_spec

omit [Field K] [NumberField K] in
private lemma w861787 (Γ : Finset K) (r : K → K → Prop) :
    (#((Γ ×ˢ Γ).filter fun p => r p.1 p.2) : ℝ) = ∑ c ∈ Γ, (#(Γ.filter (r c)) : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter]
  push_cast
  rfl

omit [NumberField K] in
private lemma w364530 {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : (v447657 K).r c c')
    (w : InfinitePlace K) : w c < 2 * w c' := by
  have e : ⌊Real.logb 2 (w c)⌋ = ⌊Real.logb 2 (w c')⌋ := congrFun h w
  have p : 0 < w c := w.pos_iff.2 hc
  have p' : 0 < w c' := w.pos_iff.2 hc'
  have h1 : Real.logb 2 (w c) < (⌊Real.logb 2 (w c')⌋ : ℝ) + 1 := e ▸ Int.lt_floor_add_one _
  have h2 : (⌊Real.logb 2 (w c')⌋ : ℝ) ≤ Real.logb 2 (w c') := Int.floor_le _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) p] at h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) p'] at h2
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  linarith

theorem w016657 : w098921 := by
  intro ε κ κ₁ K₁ κ₃ R₀ K _ _ P A B C σ hκ w690720 hR₀ hB hC w372906 w547986 hP w952903 hst w890153
  obtain ⟨w107972, -, w373821, -⟩ := hst
  choose! Δ m w890153 using w890153
  have w569949 : (σ.A' ×ˢ C).Nonempty := w107972.2.1.product hC
  have w853981 : (0 : ℝ) < #(σ.A' ×ˢ C) := by exact_mod_cast w569949.card_pos
  have key : ∀ F : Finset K → ℝ, ∑ Γ ∈ (σ.A' ×ˢ C).image (σ.w479701 C),
      (#((σ.A' ×ˢ C).filter fun y => σ.w479701 C y = Γ) : ℝ) / #(σ.A' ×ˢ C) * F Γ =
      (∑ y ∈ σ.A' ×ˢ C, F (σ.w479701 C y)) / #(σ.A' ×ˢ C) := by
    intro F
    rw [sum_comp F (σ.w479701 C), sum_div]
    refine sum_congr rfl fun Γ _ => ?_
    rw [nsmul_eq_mul]
    ring
  have w713276 : ∀ y ∈ σ.A' ×ˢ C, (σ.w479701 C y).Nonempty := fun y hy =>
    ⟨y.2, mem_image_of_mem _ (σ.w956153 C hy)⟩
  refine ⟨(σ.A' ×ˢ C).image (σ.w479701 C), fun Γ => #((σ.A' ×ˢ C).filter fun y => σ.w479701 C y = Γ) / #(σ.A' ×ˢ C),
    σ.v761862 P C, Δ, fun q Γ => m q (v918387 Γ), ?_, fun Γ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    exact ⟨w713276 y hy, fun h => w547986 (σ.w360002 C h).1⟩
  · have e := key fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    rw [e]
    field_simp
  · intro Γ hΓ c hc c' hc'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    obtain ⟨w772902, h1⟩ := σ.w360002 C hc
    obtain ⟨w365863, h2⟩ := σ.w360002 C hc'
    have hr : σ.mu.r c c' := σ.mu.iseqv.trans (σ.mu.iseqv.symm h1) h2
    refine ⟨fun q hq => ?_, w364530 (ne_of_mem_of_not_mem w772902 w547986) (ne_of_mem_of_not_mem w365863 w547986)
      (w952903 hr)⟩
    by_cases w681560 : q ∈ P
    · simp only [v750023.v761862, mem_filter, not_and, not_or, not_not] at hq
      exact (hq w681560).2 c w772902 c' w365863 hr
    · rw [hP q w681560 c (mem_union_right _ w772902), hP q w681560 c' (mem_union_right _ w365863)]
  · rw [sum_filter]
    have e := key fun Γ => if R₀ ≤ #Γ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, sum_boole, le_div_iff₀ w853981]
    have h4 := σ.w820793 C hB w690720 w373821
    have : ((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.w479701 C y)) =
        (σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.v500975 C y) :=
      filter_congr fun y _ => by rw [σ.w736603 C w547986]
    rw [this]
    linarith
  · intro q hq
    obtain ⟨⟨hΔ, hm, w354342, -⟩, w159470⟩ := w890153 q hq
    refine ⟨hΔ, ?_, ?_⟩
    · have e := key fun Γ => (∑ c ∈ Γ, |(v121985 q c : ℝ) - m q (v918387 Γ)|) / #Γ
      simp only [mul_div_assoc]
      rw [e, σ.w793846 C w547986 fun Γ c => |(v121985 q c : ℝ) - m q (v918387 Γ)|]
      rw [σ.w864235 C hB fun _ c => |(v121985 q c : ℝ) - m q c|] at w354342
      refine le_trans (le_of_eq ?_) w354342
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨w357838, h1⟩ := σ.w360002 C (w668783 (w713276 y hy))
      rw [← hm _ (mem_product.1 hy).2 _ w357838 h1]
    · rw [sum_filter]
      have e := key fun Γ => if R₀ ≤ #Γ then
        (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * v121985 q (p.2 / p.1 - 1)) : ℝ) / (#Γ : ℝ) ^ 2 else 0
      simp only [mul_ite, mul_zero, ← mul_div_assoc] at e
      rw [e]
      refine w159470.trans (le_of_eq ?_)
      rw [v750023.w062294, σ.w594931 C hB w547986 fun a c c' =>
        R₀ ≤ σ.w949345 C a c ∧ (c = c' ∨ (Δ q : ℤ) ≤ 3 * v121985 q (c' / c - 1))]
      congr 1
      let G : Finset K → K → ℝ := fun Γ c =>
        if R₀ ≤ #Γ then (#(Γ.filter fun c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * v121985 q (c' / c - 1)) : ℝ) / #Γ else 0
      refine Eq.trans (b := ∑ y ∈ σ.A' ×ˢ C, G (σ.w479701 C y) y.2) (sum_congr rfl fun y _ => ?_)
        (Eq.trans (σ.w793846 C w547986 G).symm (sum_congr rfl fun y _ => ?_))
      · have hrx : σ.w949345 C y.1 y.2 = #(σ.w479701 C y) := (σ.w736603 C w547986 y).symm
        simp only [G, hrx]
        split_ifs with h
        · simp only [h, true_and]
        · simp [h]
      · simp only [G]
        split_ifs with h
        · have hc := w861787 (σ.w479701 C y) fun c c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * v121985 q (c' / c - 1)
          beta_reduce at hc
          rw [← sum_div, div_div, ← sq]
          congr 1
          convert hc.symm
        · simp

end w387988.w898504
