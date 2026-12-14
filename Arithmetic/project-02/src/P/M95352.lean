import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w385903

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w628972 {k K : Type} [Field k] [Field K] [Algebra k K] (D : v211053 k K) :
    ∑ᶠ P, D P = D.v957260 := by
  rw [finsum_eq_sum_of_support_subset (s := D.support) _ (by intro P hP; simpa using hP)]
  rfl

theorem w005820 {b : Valuation Ω ℝ≥0} {S : w753444 L} {V : w815563 F S} (hK : V.w032377 b) (β : S.w931005)
    {a g : F} (ha : a ≠ 0) (hg : g ≠ 0) : V.v276258 Ω β (a / g) = V.v276258 Ω β a - V.v276258 Ω β g := by
  have h1 : V.v276258 Ω β (1 : F) = 0 := by
    simpa using hK.w461952 β 1 one_ne_zero
  have h2 := hK.w681958 β g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, h1] at h2
  rw [div_eq_mul_inv, hK.w681958 β a g⁻¹ ha (inv_ne_zero hg)]
  omega

end w385903

theorem w385903 : w798452 := by
  intro k w760422 w313416 L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  obtain ⟨w594065, w087399, w499744, -⟩ := w313416 L Ω F t ht X b S M hM G hG
  have hK : M.tow815563.w032377 b.1 := k.v508934 ht hM
  have hC := k.w482450
  have two : ∀ φ, φ ≠ 0 → ∀ i, {P | M.v276258 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧
      ∑ᶠ P, M.v276258 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = w246623 M G i := by
    intro φ hφ i
    obtain ⟨c, hc⟩ := hK.scale i φ hφ
    have hg : M.red i (c • φ) ≠ 0 := by
      intro h0
      have := (hM.w156057 i (c • φ) hc.le).mp h0
      rw [hc] at this
      exact lt_irrefl _ this
    have e : (fun P => M.v276258 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩)) = ⇑(v964276 L (M.red i (c • φ)) + w203214 M G i) := by
      funext P
      rw [w385903.w005820 hK _ hφ (hG.ne _), hK.w697669 ⟨i, P⟩ φ c hc, Finsupp.add_apply,
        v432712 hC.w907986 hg, (w087399 ⟨i, P⟩).1]
      simp only
      ring
    refine ⟨?_, ?_⟩
    · have := (v964276 L (M.red i (c • φ)) + w203214 M G i).finite_support
      refine this.subset fun P hP => ?_
      have h' := congrFun e P
      simp only [Set.mem_setOf_eq] at hP
      simp only [Function.mem_support]
      rw [← h']
      exact hP
    · rw [e, w385903.w628972, v211053.w763942, hC.w962636 L _ _ hg, zero_add]
      rfl
  have star : ∀ β : S.w931005,
      M.v892529 β (w157548 M G) + (if β ∈ S.v259673 then M.v892529 (S.w224517 β) (w157548 M G) else 0) =
      w203214 M G β.1 β.2 + (if β ∈ S.v259673 then w203214 M G (S.w224517 β).1 (S.w224517 β).2 else 0) := by
    intro β
    rw [← M.w923945 (w157548 M G) β]
    have e1 : ∑ᶠ (x) (_ : M.Over x β), w157548 M G x = ∑ᶠ (x) (_ : M.Over x β), -x.v121985 (G β) :=
      finsum_congr fun x => finsum_congr fun hx => w594065 x β hx
    rw [e1]
    simp_rw [finsum_neg_distrib]
    rw [k.v739766 ht hM β (hG.ne β), (w087399 β).1, (w087399 β).2.1]
    split_ifs <;> ring
  have one : (w157548 M G).v957260 = ∑ i, w246623 M G i := by
    set T : Finset S.w931005 := S.v259673 ∪ (w157548 M G).support.image M.sp ∪
      Finset.univ.sigma fun i => (w203214 M G i).support with hT
    have h1 : (w157548 M G).v957260 = ∑ β ∈ T, M.v892529 β (w157548 M G) :=
      M.w349237 _ T fun x hx => by
        rw [hT]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have h2 : ∑ i, w246623 M G i = ∑ β ∈ T, w203214 M G β.1 β.2 :=
      S.w231806 (w203214 M G) T fun i P hP => by
        rw [hT]
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mpr hP⟩)
    have hsub : S.v259673 ⊆ T := by
      rw [hT]; exact Finset.subset_union_left.trans Finset.subset_union_left
    rw [h1, h2, ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun β => w203214 M G β.1 β.2)]
    have ho : ∑ β ∈ T \ S.v259673, M.v892529 β (w157548 M G) = ∑ β ∈ T \ S.v259673, w203214 M G β.1 β.2 := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_neg (Finset.mem_sdiff.mp hβ).2, add_zero] at this
      exact this
    have hn : ∑ β ∈ S.v259673, (M.v892529 β (w157548 M G) + M.v892529 (S.w224517 β) (w157548 M G)) =
        ∑ β ∈ S.v259673, (w203214 M G β.1 β.2 + w203214 M G (S.w224517 β).1 (S.w224517 β).2) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_pos hβ] at this
      exact this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      S.w153700 (fun β => M.v892529 β (w157548 M G)),
      S.w153700 (fun β => w203214 M G β.1 β.2)] at hn
    rw [ho]
    simp only at hn ⊢
    omega
  refine ⟨one, two, ?_⟩
  intro φ hφ i w573381
  have w018247 : φ ≠ 0 := by
    rintro rfl
    rw [map_zero] at w573381
    exact w499744 i w573381.symm
  rw [← (two φ w018247 i).2]
  refine finsum_nonneg fun P => ?_
  set β : S.w931005 := ⟨i, P⟩ with hβ
  have hO : φ / G β ∈ M.v129527 β := hφ β
  have hv1 : M.v β.1 (φ / G β) = 1 := by
    rw [map_div₀, ← (w087399 β).2.2.1]
    simp only [hβ]
    rw [w573381]
    exact div_self (w499744 i)
  have w721173 : M.v276258 Ω β (φ / G β) = β.2.v121985 (M.red β.1 (φ / G β)) := by
    have := hK.w697669 β (φ / G β) 1 (by rw [one_smul]; exact hv1)
    rwa [one_smul] at this
  have hR := (w760422 L Ω F t ht X b S M hM).2 β
  have hreg : β.2.v494659 0 (M.red β.1 (φ / G β)) := ((hR.1 _).mp (hR.2.2.2 _ hO).1).2
  have w713276 : M.red β.1 (φ / G β) ≠ 0 := by
    intro h0
    have := (hM.w156057 β.1 _ hv1.le).mp h0
    rw [hv1] at this
    exact lt_irrefl _ this
  show 0 ≤ M.v276258 Ω β (φ / G β)
  rw [w721173]
  rcases hreg with h | h
  · exact absurd h w713276
  · exact h

end w439130.w893729.v084879
