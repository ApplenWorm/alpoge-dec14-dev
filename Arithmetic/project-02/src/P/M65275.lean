import P.M49036
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K Y : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup Y] [Module Ω Y]
  {t : Ω} {Λ : ValuationSubring K → Set Y}

theorem v556251.v078602 (h : v556251 Ω Λ) {V : ValuationSubring K} {b : Valuation Ω ℝ≥0} (hV : w974681 b V) {S : Finset Y}
    {c : Y → Ω} (hc : ∀ s ∈ S, b (c s) ≤ 1) (hS : ∀ s ∈ S, s ∈ Λ V) : ∑ s ∈ S, c s • s ∈ Λ V :=
  Finset.sum_induction _ (· ∈ Λ V) (fun a b ha hb => (h V).2.1 a ha b hb) (h V).1 fun s hs =>
    (h V).2.2 _ (hV _ (hc s hs)) _ (hS s hs)

theorem w818761 (hG : v100803) (ht : v696127 L t) (h : v556251 Ω Λ) (S : Finset Y)
    (hS : ∀ V, Over L Ω V → ∀ s ∈ S, s ∈ Λ V) :
    v061018 Λ (fun b : w267866 L t => v386819 b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
      w165908 (fun b : w267866 L t => v386819 b.1 (S : Set Y)) (.span Ω (S : Set Y)) S := by
  obtain ⟨g1, g2⟩ := hG L Ω t ht Y S
  refine ⟨⟨g1, fun b V hV φ hφ hn => ?_⟩, fun s hs => ⟨Submodule.subset_span hs, fun b => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (g2 b φ hφ 1).mp hn
    exact h.v078602 hV hc (hS V hV.over)
  · refine (g2 b s (Submodule.subset_span hs) 1).mpr ⟨fun z => if z = s then 1 else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = s <;> simp [h]
    · simp [ite_smul, Finset.mem_coe.mp hs]

theorem w147245 (hG : v100803) (ht : v696127 L t) (S : Finset Y) (f : Y →ₗ[Ω] Y) {ν : w267866 L t → Y → ℝ≥0}
    {U : Submodule Ω Y} (hU : w092911 ν U) (hS : ∀ s ∈ S, f s ∈ U ∧ ∀ b, ν b (f s) ≤ 1) :
    ∀ φ ∈ Submodule.span Ω (S : Set Y), f φ ∈ U ∧ ∀ b, ν b (f φ) ≤ v386819 b.1 (S : Set Y) φ := fun φ hφ => by
  refine ⟨(Submodule.span_le (p := U.comap f)).mpr (fun s hs => (hS s hs).1) hφ, fun b => ?_⟩
  obtain ⟨c, hc, e⟩ := ((hG L Ω t ht Y S).2 b φ hφ _).mp le_rfl
  generalize v386819 b.1 (S : Set Y) φ = r at hc
  rw [e, map_sum]
  refine w437064 (hU.1 b) _ fun s hs => ?_
  rw [map_smul, w586524 (hU.1 b) _ (hS s hs).1]
  exact ⟨U.smul_mem _ (hS s hs).1, (mul_le_of_le_one_right' ((hS s hs).2 b)).trans (hc s hs)⟩

theorem v159485 (b : w267866 L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end

theorem w994450 : w563436 := by
  intro ⟨hC, hA⟩ hG w399071 w422377 w178182 w060429 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := w422377 L Ω K t x ht hx B hB F y hy
  have hD := w178182 L Ω K t x ht hx B hB F y hy E l hL
  have w253057 : ∀ j, w534867 (S j) := fun j => (hW j).2.1
  have n0 := (hW j₀).1
  obtain ⟨C, w144644⟩ := w060429 L Ω K t x ht hx B hB F y hy J S₀ S hW
  refine ⟨max C (v580090 Ω y B (v510590 K S₀) (v510590 K S₀) / 2 -
    w180682 (fun b : w267866 L t => v386819 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F))), fun α => ?_⟩
  induction α using w875300 with
  | h0 =>
    intro ν U hI hH
    have hP := w861371 w399071 hL hW j₀ 0
    have e0 : w499190 K S₀ S 0 = v510590 K S₀ := by simp [w499190, mono]
    have e1 : v347419 S₀ S 0 = S₀ := by simp [v347419]
    rw [e0] at hP hI ⊢
    rw [e1] at hH
    obtain ⟨d1, d2⟩ := hD _ hP
    rw [(hL.cl _ n0).1, ← (hW j₀).2.2.1] at d1 d2
    have k := w147245 hG ht S₀ LinearMap.id hI.1 hH
    have w094317 : U = Submodule.span Ω (S₀ : Set F) := le_antisymm (d2 ν U hI).1 fun φ h => (k φ h).1
    have w475049 := w296584 hA ht (ν' := ν) LinearMap.id (hG L Ω t ht F S₀).1 (by rw [Submodule.map_id, ← w094317]; exact hI.1)
      (fun b v w573381 => (k v w573381).2 b) fun _ _ h => h
    rw [Submodule.map_id] at w475049
    refine ⟨w094317 ▸ d1, ?_⟩
    simp only [Finsupp.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [w094317]
    linarith [le_max_right C (v580090 Ω y B (v510590 K S₀) (v510590 K S₀) / 2 -
      w180682 (fun b : w267866 L t => v386819 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]
  | h α j ih =>
    intro ν U hI hH
    obtain ⟨c, a, ha, h⟩ := w144644 j
    obtain ⟨g1, g2⟩ := w818761 hG ht (w389409 (w499190 K S₀ S α)) (v347419 S₀ S α) fun V hV s hs =>
      w468160 n0 w253057 α hV hs
    obtain ⟨w674330, w399631⟩ := ih _ _ g1 g2
    obtain ⟨w456038, w475049⟩ := h α _ rfl _ ν _ U g1 w674330 hI (w147245 hG ht _ (LinearMap.mulLeft Ω a) hI.1 fun s hs => by
      have q : ∀ r : S j, algebraMap L Ω (c r) • (s * r) ∈ U ∧ ∀ b, ν b (algebraMap L Ω (c r) • (s * r)) ≤ 1 := fun r => by
        obtain ⟨w087246, w105579⟩ := hH (s * r) (by rw [w961655]; exact Finset.mul_mem_mul hs r.2)
        exact ⟨U.smul_mem _ w087246, fun b => by
          rw [w586524 (hI.1.1 b) _ w087246]; exact mul_le_one' (v159485 b _) (w105579 b)⟩
      have e : LinearMap.mulLeft Ω a s = ∑ r : S j, algebraMap L Ω (c r) • (s * r) := by
        rw [LinearMap.mulLeft_apply, ha, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by rw [Algebra.smul_def]; ring
      rw [e]
      exact ⟨sum_mem fun r _ => (q r).1, fun b => w437064 (hI.1.1 b) _ fun r _ => ⟨(q r).1, (q r).2 b⟩⟩) hH
    refine ⟨w456038, ?_⟩
    have e : ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    rw [e]
    linarith [le_max_left C (v580090 Ω y B (v510590 K S₀) (v510590 K S₀) / 2 -
      w180682 (fun b : w267866 L t => v386819 b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]

end w439130.w893729.w657597
