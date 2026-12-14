module

public import P.M11194
public import P.M42182
import P.M55175
import P.M81484

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w856741 w808979

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}

private theorem w072574 (g : w921064 p) (x y : M.F) : w530770 (a.w392085 g x) y = w530770 x (a.w392085 g⁻¹ y) := by
  conv_rhs => rw [← w175292 g, ← w696799.w444935, mul_inv_cancel, w696799.w312175]

private theorem w112494 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨v, w, w573381, hw, hvw⟩ := w329652 s
  exact (em (t = v)).elim (fun h => ⟨w, hw, by rwa [h]⟩) fun h => ⟨v, w573381, h⟩

private theorem w084310 (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_smul]

namespace w882689
open v287062
variable [IsAlgClosed K] (hM : M.v296260 = 1) {X : v287062 a} (B : w882689 X)
include hM
private theorem w466202 (l : ℝ≥0) (s) : X.star l (v343061 p s) =
    (2 : ℝ≥0) • (B.w740982 ((w354910.const l).w929785.add (w354910.const l).w359030)).w803705 s := by
  rw [v287062.v816117 hM, ((B.w721083 l).star hM 1 _).symm, w107455 hM B, w789660]

theorem w158826 {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a : w696799 (w921064 p) M}
    {b : w696799 (w921064 p) N} (hN : N.v296260 = 1) {X : v287062 a} {X' : v287062 b} (B : w882689 X)
    (B' : w882689 X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.w803705 s, X'.w803705 s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (v343061 p s), X'.star l (v343061 p s)) ∈ 𝒦) (γ s) :
    ((B.w740982 γ).w803705 s, (B'.w740982 γ).w803705 s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  have hm : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [Measure.add_apply, B.supp, B'.supp]
  obtain ⟨u, w905690, -⟩ := w112494 s s
  rw [← B.w879030 γ s u, ← B'.w879030 γ s u]
  refine w404252 (B.m + B'.m) hm (fun γ γ' => ∀ s t, s ≠ t →
    (B.w164234 γ γ' s t, B'.w164234 γ γ' s t) ∈ 𝒦) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ (.const 0) s u w905690
  · intro γ γ' δ δ' e h s t hst
    rw [← B.w989869 hst e, ← B'.w989869 hst e]; exact h s t hst
  · intro γ γ' δ δ' h₁ h₂ s t hst
    rw [B.w266905 hst, B'.w266905 hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
  · intro c γ γ' h s t hst; rw [B.w074981, B'.w074981]; exact hs c (_, _) (h s t hst)
  · intro γ γ' h s t hst; rw [B.w268092, B'.w268092]; exact h t s hst.symm
  · intro γ γ' h s t hst
    obtain ⟨u, w905690, htu⟩ := w112494 s t
    have := hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u w905690))
    rw [B.w879030, B'.w879030]
    rwa [B.w631221 hst w905690 htu, B'.w631221 hst w905690 htu, w084310, w084310] at this
  · intro γ γ' h s t hst
    rw [← hc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, δ', hδ, w305471⟩ := h (ε ^ 2) (by positivity)
    refine ⟨_, hδ s t hst, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨B.w929681 hst hm (Measure.le_add_right le_rfl) hε w305471,
      B'.w929681 hst hm (Measure.le_add_left le_rfl) hε w305471⟩
  · intro s t _; rw [B.w879030, B'.w879030, B.one.w803705, B'.one.w803705]; exact hl s
  · intro l _ s t _
    have := hs (1 / 2) _ (hf l s)
    rw [B.w879030, B'.w879030]
    rwa [w466202 hM B, w466202 hN B', w084310, w084310] at this

theorem v439092 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.w803705 s ∈ 𝒦)
    (hf : ∀ l s, X.star l (v343061 p s) ∈ 𝒦) (γ s) : (B.w740982 γ).w803705 s ∈ 𝒦 :=
  w158826 hM hM B B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x hx => hs c x.1 hx)
    (fun _ hx _ hy => hb _ hx _ hy) hl hf γ s

private theorem w903658 {u : M.F} (h : ∀ s, 0 ≤ w530770 (X.w803705 s) u) (γ s) :
    0 ≤ w530770 ((B.w740982 γ).w803705 s) u := by
  refine v439092 hM B {z | 0 ≤ w530770 z u} (w400106 u).1 (w420023 u) (w775586 u) h
    (fun l t => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (w269580 (u := u) ..)
  simp only [w126598]; exact mul_nonneg l.2 (h _)

theorem w975877 (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, w736061 p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      w560912.w911999 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : w736061 p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    w530770 (w560912.v777704 S) ((B.w740982 γ).F d) = 0 ∧ w530770 (w560912.v777704 S) ((B.w740982 γ).H φ) = 0 := by
  obtain ⟨g, hg₁, hg₂⟩ := w810109 hφ hd
  obtain ⟨N, hN⟩ := w084357 g (n := n) (hg₂ ▸ hn)
  have w933840 : ∀ l > N, ∀ s, w530770 (w560912.v777704 S) (a.w392085 (g * w825630 p 1 l) (X.w803705 s)) = 0 :=
    fun l hl => w069370 X _ fun s t hst =>
      h _ _ ((w155416 t).w246182 _) (hN l hl t) (by
        change w953457 t ((g * w825630 p 1 l).1.symm ((g * w825630 p 1 l).1 (w924615 s))) ≠ 0
        rw [LinearEquiv.symm_apply_apply]; exact mt w559240.1 (Ne.symm hst))
  obtain ⟨hF, hH⟩ := w240713 (B.w740982 γ) (w400106 (a.w392085 g⁻¹ (w560912.v777704 S))).1 (w420023 _)
    (w775586 _) N fun l hl s => by
      change 0 ≤ w530770 _ _
      rw [w072574, ← w696799.w444935, ← mul_inv_rev]
      refine w903658 hM B (fun s => ?_) γ s
      rw [← w072574, w044525]; exact (w933840 l hl s).ge
  have w772004 : a.w392085 g ((B.w740982 γ).f 0) = (B.w740982 γ).F d := by
    rw [← (B.w740982 γ).w306921 _ d (inv_ne_zero hd), ← hg₁]; exact (B.w740982 γ).w062493 g _ (v107074 0)
  have w239445 : a.w392085 g ((B.w740982 γ).h 0) = (B.w740982 γ).H φ := by
    rw [← hg₂]; exact (B.w740982 γ).w985462 g _ (w689043 0)
  have := ((B.w740982 γ).w066619 hφ hd).w572674 (w560912.v777704 S)
  rw [← w772004, ← w239445] at this ⊢
  simp only [w044525 (w560912.v777704 S), w072574] at this ⊢
  constructor <;> linarith [hF.out, hH.out]

theorem w990904 (S : M.Sub Unit)
    (h : ∀ d φ, w736061 p φ → φ d ≠ 0 → w560912.w911999 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : w736061 p φ) (hd : φ d ≠ 0) :
    w530770 (w560912.v777704 S) ((B.w740982 γ).F d) = 0 ∧ w530770 (w560912.v777704 S) ((B.w740982 γ).H φ) = 0 :=
  w975877 hM B 0 S (fun d φ hφ _ hd => h d φ hφ hd) γ d φ hφ (by simp) hd

end w882689
theorem w882689.v478784 [IsAlgClosed K] (hM : M.v296260 = 1) (i : w024512 a b) (X : v287062 a)
    (B : w882689 (X.w386463 i)) : Nonempty (w882689 X) := by
  have hN : N.v296260 = 1 := (w322504.w289513.v296260 (φ := i.hom) i.w553964).trans hM
  have w803705 : ∀ γ s, (B.w740982 γ).w803705 s ∈ Set.range i.w392085 := fun γ s =>
    w882689.v439092 hN B _ (v749095 i) (w258335 i) (w585364 i)
      (fun s => ⟨_, (v287062.w576645 i X s).symm⟩)
      (fun l s => ⟨_, (v287062.w790861 hM i X l _).symm⟩) γ s
  choose P hP using fun γ => w770977 i (w803705 γ)
  have inj : ∀ {Y Z : v287062 a}, (Y.w386463 i).Eqv (Z.w386463 i) → Y.Eqv Z := fun h =>
    ⟨w221301 i h.1, w221301 i h.2⟩
  have w085608 : ∀ γ, i.w392085 ((P γ).f 0) = (B.w740982 γ).f 0 := fun γ => (hP γ).1
  have h0 : ∀ γ, i.w392085 ((P γ).h 0) = (B.w740982 γ).h 0 := fun γ => (hP γ).2
  have hP' : ∀ γ, (B.w740982 γ).Eqv ((P γ).w386463 i) := fun γ => ⟨(w085608 γ).symm, (h0 γ).symm⟩
  have w087324 : ∀ γ γ', (P γ).w087324 (P γ') = (B.w740982 γ).w087324 (B.w740982 γ') := fun γ γ' => by
    rw [v287062.w087324, ← w314965 _ (i.w553964 Unit) ((P γ).f 0)]; exact congrArg₂ w530770 (w085608 γ) (w085608 γ')
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' w570956 e => ?_, fun c γ γ' e => inj ?_,
    fun γ γ' => (w087324 γ γ').trans (B.w360990 γ γ'),
    inj ⟨(w085608 _).trans B.one.1, (h0 _).trans B.one.2⟩,
    fun I γ e => (v287062.w525410 hM i).1 ((B.w190132 I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' w570956 e
    have box : ∀ x y : M.F, i.w392085 (x ⊞₂ y) = i.w392085 x ⊞₂ i.w392085 y := w127528 _ (i.w553964 Unit)
    refine ⟨(v287062.w592739 i).1 (s.1.congr (hP' γ) (hP' γ')), w221301 i ?_,
      w221301 i ?_⟩
    · rw [box, w085608, w085608, w085608]; exact s.2.1
    · rw [box, h0, h0, h0]; exact s.2.2
  · rw [v287062.w946453]
    exact ⟨(w085608 γ').trans ((B.smul c γ γ' e).1.trans (congrArg (c • ·) (w085608 γ).symm)),
      (h0 γ').trans ((B.smul c γ γ' e).2.trans (congrArg (c • ·) (h0 γ).symm))⟩

end w357961.w080701
