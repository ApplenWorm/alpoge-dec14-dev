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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
namespace w882689
open v287062
variable [IsAlgClosed K] (hM : M.v296260 = 1) {X : v287062 a} (B : w882689 X)
include hM
private theorem w466202 (l : ℝ≥0) (s) : X.star l (v343061 p s) =
    (2 : ℝ≥0) • (B.w740982 ((w354910.const l).w929785.add (w354910.const l).w359030)).w803705 s := by
  rw [v816117 hM, ← (B.w721083 l).star hM, B.w107455 hM, B.w789660]
theorem w158826 {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : w696799 (w921064 p) M}
    {b : w696799 (w921064 p) N} (hN : N.v296260 = 1) {X : v287062 a} {X' : v287062 b} (B : w882689 X) (B' : w882689 X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.w803705 s, X'.w803705 s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (v343061 p s), X'.star l (v343061 p s)) ∈ 𝒦) (γ s) :
    ((B.w740982 γ).w803705 s, (B'.w740982 γ).w803705 s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have w755921 : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := w404252 (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.w164234 γ γ' s t, B'.w164234 γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.w989869 hst e).symm (B'.w989869 hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.w266905 hst ..) (B'.w266905 hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.w074981 ..) (B'.w074981 ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.w268092 ..) (B'.w268092 ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.w879030 ..) (B'.w879030 ..) (w755921 ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.w879030 ..).trans (B.one.w803705 s)) ((B'.w879030 ..).trans (B'.one.w803705 s)) (hl s))
    (fun l _ s t _ => mem (B.w879030 ..) (B'.w879030 ..)
      (w755921 (mem (B.w466202 hM l s).symm (B'.w466202 hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := w329652 s
    exact mem (B.w879030 ..).symm (B'.w879030 ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := w329652 s
    exact mem (B.w631221 h₁ h₂ h₃ ..).symm (B'.w631221 h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, w305471⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.w929681 hst supp (Measure.le_add_right le_rfl) hε w305471,
      B'.w929681 hst supp (Measure.le_add_left le_rfl) hε w305471⟩⟩
theorem v439092 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.w803705 s ∈ 𝒦) (hf : ∀ l s, X.star l (v343061 p s) ∈ 𝒦) (γ s) :
    (B.w740982 γ).w803705 s ∈ 𝒦 :=
  B.w158826 hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem w903658 {u : M.F} (h : ∀ s, 0 ≤ w530770 (X.w803705 s) u) (γ s) : 0 ≤ w530770 ((B.w740982 γ).w803705 s) u := by
  refine B.v439092 hM {z | 0 ≤ w530770 z u} (w400106 u).1 (w420023 u) (w775586 u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (w269580 p _ _ _ u)
  exact w420023 u l _ (h _)
theorem w975877 (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, w736061 p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → w560912.w911999 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : w736061 p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    w530770 (w560912.v777704 S) ((B.w740982 γ).F d) = 0 ∧ w530770 (w560912.v777704 S) ((B.w740982 γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := w810109 hφ hd
  obtain ⟨N, hN⟩ := w084357 g (hg' ▸ hn)
  have move : ∀ g z, w530770 z (a.w392085 g⁻¹ (w560912.v777704 S)) = w530770 (w560912.v777704 S) (a.w392085 g z) := fun g z => by
    rw [← w175292 (a := a) g, ← w696799.w444935, mul_inv_cancel, w696799.w312175, w044525]
  have w933840 : ∀ l > N, ∀ s, 0 ≤ w530770 (a.w392085 (w825630 p 1 l) ((B.w740982 γ).w803705 s)) (a.w392085 g⁻¹ (w560912.v777704 S)) := by
    intro l hl s
    rw [move, ← w696799.w444935, ← move]
    refine B.w903658 hM (fun s => ?_) γ s
    rw [move, w069370 X _ fun s t hst => h _ _ ((w155416 t).w246182 _) (hN l hl t) ?_]
    rw [w246182, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact w559240.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := w240713 (B.w740982 γ) (w400106 _).1 (w420023 _) (w775586 _) N w933840
  rw [Set.mem_ofPred_eq, move, (B.w740982 γ).w062493 _ _ (v107074 0), hg, (B.w740982 γ).w306921 _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.w740982 γ).w985462 _ _ (w689043 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.w740982 γ).w066619 hφ hd).w572674 (w560912.v777704 S)
  constructor <;> linarith
theorem w990904 (S : M.Sub Unit) (h : ∀ d φ, w736061 p φ → φ d ≠ 0 → w560912.w911999 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : w736061 p φ) (hd : φ d ≠ 0) :
    w530770 (w560912.v777704 S) ((B.w740982 γ).F d) = 0 ∧ w530770 (w560912.v777704 S) ((B.w740982 γ).H φ) = 0 :=
  B.w975877 hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end w882689
theorem w882689.v478784 [IsAlgClosed K] (hM : M.v296260 = 1) (i : w024512 a b) (X : v287062 a)
    (B : w882689 (X.w386463 i)) : Nonempty (w882689 X) := by
  have w933840 := B.v439092 ((w794493 i.w954380.tow976979).trans hM) _ (v749095 i) (w258335 i)
    (w585364 i) (fun s => ⟨_, (v287062.w576645 i X s).symm⟩) fun l s => ⟨_, (v287062.w790861 hM i X l _).symm⟩
  choose Z w512847 using fun γ => w770977 i (w933840 γ)
  have hf : ∀ γ, i.w392085 ((Z γ).f 0) = (B.w740982 γ).f 0 := fun γ => (w512847 γ).1
  have hh : ∀ γ, i.w392085 ((Z γ).h 0) = (B.w740982 γ).h 0 := fun γ => (w512847 γ).2
  have back : ∀ γ, (B.w740982 γ).Eqv ((Z γ).w386463 i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.w392085 (x ⊞₂ y) = i.w392085 x ⊞₂ i.w392085 y := w127528 _ _
  have smul : ∀ (c : ℝ≥0) x, i.w392085 (c • x) = c • i.w392085 x := w919229 _ _
  have inj := w221301 i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' w570956 e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' w570956 e
    exact ⟨(v287062.w592739 i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [v287062.f, v287062.w532822, v287062.f, v287062.w532822, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [v287062.h, v287062.w093968, v287062.h, v287062.w093968, smul, hh])))⟩
  · rw [← B.w360990, v287062.w087324, v287062.w087324, ← hf, ← hf]
    exact (w314965 _ _ _ _).symm
  · exact (v287062.w525410 hM i).1
      ((B.w190132 I γ e).congr ((w794493 i.w954380.tow976979).trans hM) (back γ))

end w357961.w080701
