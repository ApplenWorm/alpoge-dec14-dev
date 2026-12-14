import P.M47699
import P.M80580

section

noncomputable section
namespace w439130.V.v756704
open w357961 w357961.w560388.w846893 NumberField Module w351061 Height
open w439130.w966260.Core (v827334)
open w439130.w966260.w738162 (w875186)

structure v943885 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev v298554 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace v943885
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (κ : v943885 Φ B s)

def w719260 {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : v298554 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def w464261 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.w353116 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def w042895 (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p))
    (Q : v129527 (w080701.w702044 p) fun _ : Fin s => n)
    (R : v129527 (w080701.w702044 p) fun _ : v298554 Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (T : w300491 p (Fin s) S) (Θ : WittVector p S)
      (v : w300491 p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g =>
                                          WittVector.map (algebraMap (w080701.w702044 p) S) (c g)
    IsUnit (w021680 c' T 𝓜.dl) → w930919 c' T Θ 𝓜.W = 0 →
    (∀ f, w021680 c' T 𝓜.dl * v f = w930919 c' T Θ (𝓜.el f)) →
    ev (w080701.w702044 p) _ T Q =
      (κ.w464261 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (w080701.w702044 p) _ (κ.w719260 𝓜 v u) R
end v943885

def w124178 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F,
        Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def w839990 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def w970938 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def w037438 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

end w439130.V.v756704

end

end

section

noncomputable section
namespace w439130.V.v756704
open NumberField Height

theorem w335020 {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine Set.Finite.subset (s := Function.mulSupport fun w : FinitePlace F => w x)
      (FinitePlace.hasFiniteMulSupport hx) fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by rw [h1, Real.posLog_one])

theorem w952560 {Φ : Type} [Fintype Φ] (r : Φ → ℝ) (f : Φ) :
    Real.posLog (r f) ≤ ∑ g, Real.posLog (r g) :=
  Finset.single_le_sum (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ f)

theorem w099184 : w124178 := by
  intro F _ _ Φ _ v a b
  classical
  have hfin : ∀ f, (Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    fun f => w335020 (v f)
  have hTfin : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    Set.finite_iUnion hfin
  have hsub : (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))) ⊆
      ⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f)) :=
    fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hs : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))) ⊆
      (hTfin.toFinset : Set (FinitePlace F)) := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hTfin.subset hsub, ?_⟩
  have hh : ∀ f, logHeight₁ (v f) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v f)) +
      ∑ w ∈ hTfin.toFinset, Real.posLog (w (v f)) := by
    intro f
    rw [NumberField.logHeight₁_eq, finsum_eq_finsetSum_of_support_subset _
      ((Set.subset_iUnion (fun f => Function.support fun w : FinitePlace F => Real.posLog (w (v f)))
          f).trans hs)]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub.trans hs), Finset.sum_congr rfl fun f _ => hh f,
    Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (w952560 (fun g => w (v g)) (a w))
        (Nat.cast_nonneg _)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => w952560 (fun g => w (v g)) (b w)

end w439130.V.v756704

end

end

section

noncomputable section
namespace w439130.V.v756704
open NumberField Module

theorem w556068 (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    Height.logHeight₁ (m : F) ≤ finrank ℚ F * Real.log m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (m : F)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace F, Real.posLog (w (m : F)) = Real.log m := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg m)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem w782458 : w037438 := by
  intro F _ _ m hm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := w556068 F m hm
  refine ⟨?_, ?_⟩ <;> simp only [w351061.ht, Height.logHeight₁_inv] <;> rw [div_le_iff₀ hd] <;>
      linarith

end w439130.V.v756704

end

end
