import P.M36406

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace w507089

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : w753444 L} [w030724 Ω F] {t : Ω}

theorem w737646 (k : w032377) (l : w606030) (ht : v696127 L t) (X : Frame Ω F) {b : w267866 L t} {M : w289150 Ω F S}
    (hM : w690427 b.1 M) {β : S.w931005} {x : w877358 Ω F} (hx : M.Over x β) {u : F} (h0 : u ≠ 0) (hu : u ∈ M.v129527 β)
    (hu' : u⁻¹ ∈ M.v129527 β) : x.v121985 u = 0 ∧ b.1 (x.val u) = 1 := by
  obtain ⟨r1, -, -, r2⟩ := (l.rings L Ω F t ht X b S M hM).1 x
  obtain ⟨h1, h2⟩ := (r1 _).1 (r2 β hx u hu).1
  obtain ⟨h3, h4⟩ := (r1 _).1 (r2 β hx _ hu').1
  rw [x.w428718 (inv_ne_zero h0), x.w926864 k.w482450.w633397 h0] at h3
  have h5 : x.v121985 u = 0 := by
    rw [x.w428718 h0] at h1
    omega
  rw [x.v122144 k.w482450 h0 h5, map_inv₀] at h4
  have w911673 : b.1 (x.val u) ≠ 0 := (map_ne_zero _).2 ((x.v385516 k.w482450 h0 h1).2 h5)
  exact ⟨h5, le_antisymm h2 ((inv_le_one₀ (pos_iff_ne_zero.2 w911673)).1 h4)⟩

def v467792 (M : w289150 Ω F S) (b : Valuation Ω ℝ≥0) (G G' : S.w931005 → F) (σ σ' : F) (β : S.w931005) : ℝ :=
  ∑ x ∈ (v964276 Ω σ + w157548 M G).support with M.sp x = β,
    (v964276 Ω σ + w157548 M G) x * w553964 (b (x.val (σ' / G' (M.sp x)))) -
      w553964 (M.v β.1 σ' / w422934 M G' β.1) * M.v276258 Ω β (σ / G β)

variable (k : w032377) (l : w606030) (ht : v696127 L t) (X : Frame Ω F) {b : w267866 L t} {M : w289150 Ω F S}
  (hM : w690427 b.1 M) {G G' : S.w931005 → F} {σ σ' : F} (hG : w076709 M G) (hG' : w076709 M G') (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
include k l ht X hM hG hσ

theorem v323729 {β : S.w931005} {x : w877358 Ω F} (hx : M.Over x β) : x.v121985 (σ / G β) = (v964276 Ω σ + w157548 M G) x := by
  rw [x.w620740 k.w482450.w633397 hσ (hG.ne β), Finsupp.add_apply, v432712 k.w482450.w907986 hσ,
    (l.one L Ω F t ht X b S M hM G hG).1 x β hx, sub_eq_add_neg]

theorem v333875 (T : ∀ i, Finset (w877358 L (S.K i)))
    (h1 : ∀ x ∈ (v964276 Ω σ + w157548 M G).support, M.sp x ∈ Finset.univ.sigma T)
    (h2 : ∀ i P, M.v276258 Ω ⟨i, P⟩ (σ / G ⟨i, P⟩) ≠ 0 → P ∈ T i) :
    ∑ β ∈ Finset.univ.sigma T, v467792 M b.1 G G' σ σ' β =
      (v964276 Ω σ + w157548 M G).sum (fun x j => j * w553964 (b.1 (x.val (σ' / G' (M.sp x))))) -
        ∑ i, w553964 (M.v i σ' / w422934 M G' i) * w246623 M G i := by
  unfold v467792
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to h1, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).2), finsum_eq_sum_of_support_subset (s := T i) _
    fun P hP => h2 i P hP]
  simp [Finset.mul_sum]

include hG' hσ'

theorem w809240 (hd : ∀ x, (v964276 Ω σ + w157548 M G) x = 0 ∨ (v964276 Ω σ' + w157548 M G') x = 0) (β : S.w931005) :
    w748775 M b.1 β (σ / G β) (σ' / G' β) =
      v467792 M b.1 G G' σ σ' β + if β ∈ S.v259673 then v467792 M b.1 G G' σ σ' (S.w224517 β) else 0 := by
  have hV := k.v508934 ht hM
  obtain ⟨-, g2, -⟩ := l.one L Ω F t ht X b S M hM G hG
  obtain ⟨-, w972280, -⟩ := l.one L Ω F t ht X b S M hM G' hG'
  have h1 : ∑ᶠ (x) (_ : M.Over x β), (x.v121985 (σ / G β) : ℝ) * w553964 (b.1 (x.val (σ' / G' β))) =
      ∑ x ∈ (v964276 Ω σ + w157548 M G).support with M.Over x β,
        (v964276 Ω σ + w157548 M G) x * w553964 (b.1 (x.val (σ' / G' (M.sp x)))) := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (p := fun x => M.Over x β)
      (t := (v964276 Ω σ + w157548 M G).support.filter fun x => M.Over x β)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx⟩ := Finset.mem_filter.1 hx
      have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx1)
      rw [v323729 k l ht X hM hG hσ hx]
      rcases hx with h | h
      · rw [h]
      · have hx : M.Over x β := Or.inr h
        have hA := w902728 k.w482450 b.1 x
        obtain ⟨u1, w780697⟩ := w737646 k l ht X hM hx (div_ne_zero (hG'.ne _) (hG'.ne _)) (hG'.w224517 β) (by
          have := hG'.w224517 (S.w224517 β)
          rwa [S.w460929, M.w873980, ← inv_div] at this)
        have w991243 := hA.v964276 (hG'.ne (S.w224517 β)) (hG'.ne β)
        rw [w418042 _ u1, w780697, w094607] at w991243
        rw [← w418042 _ ((v323729 k l ht X hM hG' hσ' hx).trans h0),
          ← w418042 _ ((v323729 k l ht X hM hG' hσ' (M.w827493 x)).trans h0), hA.v964276 hσ' (hG'.ne _),
          hA.v964276 hσ' (hG'.ne _), h]
        congr 1
        linarith
    · intro x hx
      refine ⟨fun h => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hx ?_, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩
      simp [v323729 k l ht X hM hG hσ h, h0]
  unfold w748775 v467792
  rw [h1, map_div₀, map_div₀, ← (w972280 β).2.2.1, ← (w972280 β).2.2.2]
  by_cases hβ : β ∈ S.v259673
  · have w721173 : w687055 fun a => (M.v276258 Ω (S.w224517 β) a : ℝ) := fun a a' ha ha' => by simp [hV.w681958 _ a a' ha ha']
    have h2 : (M.v276258 Ω (S.w224517 β) (σ / G β) : ℝ) = M.v276258 Ω (S.w224517 β) (σ / G (S.w224517 β)) := by
      have e1 := w721173.v964276 hσ (hG.ne β)
      have e2 := w721173.v964276 hσ (hG.ne (S.w224517 β))
      have w694113 := neg_injective ((g2 β).2.1.symm.trans (g2 (S.w224517 β)).1)
      rw [e1, e2, w694113]
    rw [if_pos hβ, if_pos hβ, h2]
    rw [show ((v964276 Ω σ + w157548 M G).support.filter fun x => M.Over x β) =
      ((v964276 Ω σ + w157548 M G).support.filter fun x => M.sp x = β) ∪
        (v964276 Ω σ + w157548 M G).support.filter fun x => M.sp x = S.w224517 β by
          ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact and_or_left,
      Finset.sum_union (Finset.disjoint_filter.2 fun x _ h h' => S.w842525.1 hβ                 (h'.symm.trans h))]
    ring
  · rw [if_neg hβ, if_neg hβ]
    simp only [w289150.Over, S.w104225.1 hβ, or_self]
    ring

end w507089

theorem w529875 : w153843 := by
  intro k l hS L Ω F _ _ _ _ _ _ t ht X b S M hM G G' σ σ' hG hG' hσ hσ' hd
  let T₀ : Finset S.w931005 := S.v259673 ∪ ((v964276 Ω σ + w157548 M G).support ∪ (v964276 Ω σ' + w157548 M G').support).image M.sp
  let T : ∀ i, Finset (w877358 L (S.K i)) := fun i => T₀.preimage (fun P => (⟨i, P⟩ : S.w931005))
    (sigma_mk_injective (β := fun i => w877358 L (S.K i))).injOn ∪
    (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).1.toFinset ∪
      ((l.deg L Ω F t ht X b S M hM G' hG').2.1 σ' hσ' i).1.toFinset)
  have hT : T₀ ⊆ Finset.univ.sigma T := fun β hβ =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_preimage.2 hβ)⟩
  have e1 := w507089.v333875 (G' := G') (σ' := σ') k l ht X hM hG hσ T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))
  have e2 := w507089.v333875 (G' := G) (σ' := σ) k l ht X hM hG' hσ' T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have w694113 : ∀ β, _ := fun β => ((w507089.w809240 k l ht X hM hG hG' hσ hσ' hd β).symm.trans
    (hS L Ω F t ht X b S M hM β _ _ (div_ne_zero hσ (hG.ne β)) (div_ne_zero hσ' (hG'.ne β)) fun x hx => by
      rw [w507089.v323729 k l ht X hM hG hσ hx, w507089.v323729 k l ht X hM hG' hσ' hx]
      exact hd x)).trans (w507089.w809240 k l ht X hM hG' hG hσ' hσ (fun x => (hd x).symm) β)
  have w033666 : ∑ β ∈ Finset.univ.sigma T, (w507089.v467792 M b.1 G G' σ σ' β - w507089.v467792 M b.1 G' G σ' σ β) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_union_left.trans hT) fun β _ hβ => by
      have := w694113 β
      rw [if_neg hβ, if_neg hβ] at this
      linarith]
    have h1 := S.w153700 fun β => w507089.v467792 M b.1 G G' σ σ' β - w507089.v467792 M b.1 G' G σ' σ β
    have h2 : ∑ β ∈ S.v259673, ((w507089.v467792 M b.1 G G' σ σ' β - w507089.v467792 M b.1 G' G σ' σ β) +
        (w507089.v467792 M b.1 G G' σ σ' (S.w224517 β) - w507089.v467792 M b.1 G' G σ' σ (S.w224517 β))) = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have := w694113 β
        rw [if_pos hβ, if_pos hβ] at this
        linarith
    rw [Finset.sum_add_distrib, h1] at h2
    linarith
  rw [Finset.sum_sub_distrib, e1, e2] at w033666
  unfold v629579
  linarith

end w439130.w893729.Inter
