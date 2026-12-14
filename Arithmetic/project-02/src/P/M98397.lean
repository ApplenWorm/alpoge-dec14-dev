import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w134329

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w632169 (hM : w458836) (P : w877358 k F) {a g : F} (hg : g ≠ 0) :
    P.v494659 0 (a / g) ↔ P.v494659 (P.v121985 g) a := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_div]
    exact ⟨fun _ => P.w919951 _, fun _ => P.w919951 _⟩
  · rw [P.w428718 (div_ne_zero ha hg), P.w428718 ha, P.w620740 hM ha hg]
    constructor <;> intro h <;> linarith

end w134329

theorem w134329 : w225793 := by
  intro k hR w417284 hO L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hT h w339905 w240261 hfin
  have cl := k.w482450
  have w174694 := cl.w633397
  have w896754 := cl.w252861
  have w392221 := k.v508934 ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := w417284 L Ω F t ht X b S M hM G hG
  obtain ⟨w542829, hon⟩ := hO L Ω F t ht X b S M hM G T hG hT
  have := S.pos
  have hs0 : ∀ i, w422934 M G i ≠ 0 := g1.2.2.1
  have w533691 : ∀ i, 0 < w422934 M G i := fun i => pos_iff_ne_zero.mpr (hs0 i)
  have w462811 : ∀ (β : S.w931005) j, (j = β.1 ∨ j = (S.w224517 β).1) → M.v j (G β) = w422934 M G j := by
    rintro β j (rfl | rfl)
    · exact ((g1.2.1 β).2.2.1).symm
    · exact ((g1.2.1 β).2.2.2).symm
  have hdx : ∀ x : w877358 Ω F, w157548 M G x = -x.v121985 (G (M.sp x)) := fun x =>
    g1.1 x (M.sp x) (Or.inl rfl)
  have hP : ∀ i, Nonempty (w877358 L (S.K i)) := fun i => by
    have := cl.w807625 L (S.K i)
    infer_instance
  let P0 : ∀ i, w877358 L (S.K i) := fun i => (hP i).some
  obtain ⟨i0⟩ := S.pos
  set m : ℝ≥0 := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ (w422934 M G) with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => w533691 i
  obtain ⟨w085608, w029106⟩ := k.approx L Ω F b.1 (k.v830802 ht b) S.ι M.v hM.inj
    (fun i => w392221.w321506 i) (fun i => h ⟨i, P0 i⟩) m hm0
  have w260546 : ∀ i, M.v i (w085608 - h ⟨i, P0 i⟩) ≤ w422934 M G i := fun i =>
    (w029106 i).le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hB1 : ∀ β : S.w931005, M.v β.1 (h β - w085608) ≤ w422934 M G β.1 := by
    intro β
    have e : h β - w085608 = (h β - h ⟨β.1, P0 β.1⟩) - (w085608 - h ⟨β.1, P0 β.1⟩) := by ring
    rw [e]
    exact ((M.v β.1).map_sub _ _).trans (max_le (w240261 β.1 β.2 (P0 β.1)) (w260546 β.1))
  have hB : ∀ (β : S.w931005) j, (j = β.1 ∨ j = (S.w224517 β).1) →
      M.v j (h β - w085608) ≤ w422934 M G j := by
    rintro β j (rfl | rfl)
    · exact hB1 β
    · have h1 := (w339905 β).2.2
      have hpos : 0 < M.v (S.w224517 β).1 (G β) := by
        rw [w462811 β _ (Or.inr rfl)]
        exact w533691 _
      rw [map_div₀, div_le_one hpos, w462811 β _ (Or.inr rfl)] at h1
      have e : h β - w085608 = -(h (S.w224517 β) - h β) + (h (S.w224517 β) - w085608) := by ring
      rw [e]
      refine ((M.v _).map_add _ _).trans (max_le ?_ (hB1 (S.w224517 β)))
      rw [Valuation.map_neg]
      exact h1
  have w512847 := hfin.union hG.fin
  obtain ⟨f1, w952520, w240887⟩ := (cl.w055158 Ω F X (w157548 M G) w512847.toFinset
      (fun x => h (M.sp x))).mpr (by
    intro q hq
    have w190203 : q = 0 := by
      have h' : q ∈ w169090 Ω ((1 : ℤ) • X.K + -w157548 M G) := hq
      rw [one_smul, ← sub_eq_add_neg, w542829] at h'
      exact (Submodule.mem_bot Ω).mp h'
    subst w190203
    apply Finset.sum_eq_zero
    intro P _
    have h3 := (cl.w848692 Ω F X P 0 0 0).1
    simp only [mul_zero, add_zero] at h3 ⊢
    linear_combination -h3)
  have w926297 : ∀ x : w877358 Ω F, x.v494659 (-(w157548 M G x)) (f1 - h (M.sp x)) := by
    intro x
    by_cases hx : x ∈ w512847.toFinset
    · exact w952520 x hx
    · have hx' := hx
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at hx'
      have h0 : w157548 M G x = 0 := by rw [hdx x, hx'.2, neg_zero]
      have h1 := w240887 x hx
      rw [h0, neg_zero] at h1 ⊢
      exact x.w305260 w174694 w896754 h1 hx'.1
  have w257914 : ∀ ℓ ∈ w169090 Ω (w157548 M G), ∀ x : w877358 Ω F, x.v494659 (-(w157548 M G x)) ℓ :=
    fun ℓ hℓ => (cl.w335429 Ω F (w157548 M G) ℓ).mp hℓ
  set E := w169090 Ω (w157548 M G) with hE
  set g := f1 - w085608 with hg
  have : FiniteDimensional Ω E := cl.w581873 Ω F (w157548 M G)
  set W : Submodule Ω F := E ⊔ Submodule.span Ω {g} with hW
  have w198414 : g ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self g)
  have w493687 := g1.2.2.2.2.2 W inferInstance
  obtain ⟨v, w002246, w008990, w865778⟩ := ((k.w246212.norm Ω F (F ⧸ E) b.1).w799526 (w901410 M G) E.mkQ W
    w493687).2 (E.mkQ g) (Submodule.mem_map_of_mem w198414)
  have w159613 : ∀ ℓ ∈ E, w901410 M G v ≤ w901410 M G (g + ℓ) := by
    intro ℓ hℓ
    rw [w865778]
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨g + ℓ, W.add_mem w198414 (Submodule.mem_sup_left hℓ), ?_, rfl⟩
    simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hℓ, add_zero]
  have w308160 : v - g ∈ E := by
    have := w008990
    simp only [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.eq E).mp this
  have hvm : ∀ (ψ : F) j, M.v j ψ ≤ w901410 M G ψ * w422934 M G j := fun ψ j => by
    have h1 : M.v j ψ / w422934 M G j ≤ w901410 M G ψ :=
      Finset.le_sup (f := fun i => M.v i ψ / w422934 M G i) (Finset.mem_univ j)
    rwa [div_le_iff₀ (w533691 j)] at h1
  have hA : ∀ r : Ω, b.1 r ≤ 1 → b.1 r * w901410 M G v ≤ 1 → ∀ β : S.w931005,
      r • ((v + w085608 - h β) / G β) ∈ M.v129527 β := by
    intro r hr1 hrm β
    have w361038 : ∀ j, (j = β.1 ∨ j = (S.w224517 β).1) →
        M.v j (r • ((v + w085608 - h β) / G β)) ≤ 1 := by
      intro j hj
      have hpos : 0 < M.v j (G β) := by
        rw [w462811 β j hj]
        exact w533691 j
      rw [w392221.smul, map_div₀, mul_div_assoc', div_le_one hpos, w462811 β j hj]
      have e : v + w085608 - h β = v + -(h β - w085608) := by ring
      have h1 : M.v j (v + w085608 - h β) ≤ max (M.v j v) (M.v j (h β - w085608)) := by
        rw [e]
        exact ((M.v j).map_add _ _).trans (by rw [Valuation.map_neg])
      calc b.1 r * M.v j (v + w085608 - h β) ≤ b.1 r * max (M.v j v) (M.v j (h β - w085608)) :=
            mul_le_mul' le_rfl h1
        _ ≤ w422934 M G j := by
            rcases max_cases (M.v j v) (M.v j (h β - w085608)) with ⟨w978027, -⟩ | ⟨w978027, -⟩ <;>
              rw [w978027]
            · calc b.1 r * M.v j v ≤ b.1 r * (w901410 M G v * w422934 M G j) :=
                    mul_le_mul' le_rfl (hvm v j)
                _ = (b.1 r * w901410 M G v) * w422934 M G j := (mul_assoc _ _ _).symm
                _ ≤ 1 * w422934 M G j := mul_le_mul' hrm le_rfl
                _ = w422934 M G j := one_mul _
            · calc b.1 r * M.v j (h β - w085608) ≤ 1 * w422934 M G j := mul_le_mul' hr1 (hB β j hj)
                _ = w422934 M G j := one_mul _
    refine ⟨fun x hx => ?_, w361038 β.1 (Or.inl rfl), w361038 _ (Or.inr rfl)⟩
    have e1 : x.v121985 (G β) = -(w157548 M G x) := by rw [g1.1 x β hx, neg_neg]
    have h3 : x.v494659 (-(w157548 M G x)) (h (M.sp x) - h β) := by
      rcases hx with hx | hx
      · rw [hx, sub_self]
        exact x.w919951 _
      · rw [hx, ← e1]
        exact (w134329.w632169 w174694 x (hG.ne β)).mp ((w339905 β).1 x (Or.inr hx))
    have e2 : v + w085608 - h β = (f1 - h (M.sp x)) + (v - g) + (h (M.sp x) - h β) := by
      rw [hg]
      ring
    have h4 : x.v494659 (x.v121985 (G β)) (v + w085608 - h β) := by
      rw [e2, e1]
      exact w896754 _ _ x _ _ _ (w896754 _ _ x _ _ _ (w926297 x) (w257914 _ w308160 x)) h3
    have h5 := x.w058150 w174694 (x.w133803 cl.w041664 r)
      ((w134329.w632169 w174694 x (hG.ne β)).mpr h4)
    rw [zero_add, ← Algebra.smul_def] at h5
    exact h5
  have hle : w901410 M G v ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨w674330, -, hi1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => M.v i v / w422934 M G i)
    have w750101 : w901410 M G v = M.v w674330 v / w422934 M G w674330 := hi1
    obtain ⟨c1, hc1⟩ := (w392221.w321506 w674330).2 v
    obtain ⟨c2, w009678⟩ := (w392221.w321506 w674330).2 (G ⟨w674330, P0 w674330⟩)
    have w344415 : w422934 M G w674330 = b.1 c2 := by
      rw [← w009678]
      exact (w462811 ⟨w674330, P0 w674330⟩ w674330 (Or.inl rfl)).symm
    have hb1 : b.1 c1 ≠ 0 := by
      intro h0
      rw [w750101, hc1, h0, zero_div] at hlt
      simp at hlt
    have hb2 : b.1 c2 ≠ 0 := by
      rw [← w344415]
      exact hs0 w674330
    obtain ⟨c, hc⟩ : ∃ c : Ω, c = c2 / c1 := ⟨_, rfl⟩
    have w672386 : b.1 c * w901410 M G v = 1 := by
      rw [w750101, hc1, w344415, hc, map_div₀, div_mul_div_comm, mul_comm (b.1 c2),
        div_self (mul_ne_zero hb1 hb2)]
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at w672386
      exact zero_ne_one w672386
    have w151901 : b.1 c < 1 := by
      by_contra h0
      push Not at h0
      have := one_lt_mul_of_le_of_lt h0 hlt
      rw [w672386] at this
      exact lt_irrefl _ this
    set u : S.w931005 → F := fun β => c • ((v + w085608 - h β) / G β) with hu
    set e : S.w931005 → F := fun β => c • ((h β - w085608) / G β) with he
    have w219420 : ∀ β, c • v / G β = u β + e β := fun β => by
      simp only [hu, he, Algebra.smul_def, div_eq_mul_inv]
      ring
    have w204069 : ∀ β, u β ∈ M.v129527 β := fun β => hA c w151901.le w672386.le β
    have w000881 : ∀ (β : S.w931005) j, (j = β.1 ∨ j = (S.w224517 β).1) → M.v j (e β) < 1 := by
      intro β j hj
      have hpos : 0 < M.v j (G β) := by
        rw [w462811 β j hj]
        exact w533691 j
      simp only [he]
      rw [w392221.smul, map_div₀]
      calc b.1 c * (M.v j (h β - w085608) / M.v j (G β)) ≤ b.1 c * 1 :=
            mul_le_mul' le_rfl ((div_le_one hpos).mpr (by rw [w462811 β j hj]; exact hB β j hj))
        _ < 1 := by rw [mul_one]; exact w151901
    have huv : ∀ (β : S.w931005) j, (j = β.1 ∨ j = (S.w224517 β).1) → M.v j (u β) ≤ 1 := by
      rintro β j (rfl | rfl)
      · exact (w204069 β).2.1
      · exact (w204069 β).2.2
    have w418967 : ∀ (β : S.w931005) j, (j = β.1 ∨ j = (S.w224517 β).1) →
        M.v j (c • v / G β) ≤ 1 ∧ M.red j (c • v / G β) = M.red j (u β) := by
      intro β j hj
      rw [w219420]
      refine ⟨((M.v j).map_add _ _).trans (max_le (huv β j hj) (w000881 β j hj).le), ?_⟩
      rw [hM.w315292 _ _ _ (huv β j hj) (w000881 β j hj).le,
        (hM.w156057 _ _ (w000881 β j hj).le).mpr (w000881 β j hj), add_zero]
    have w751357 : ∀ β : S.w931005, (fun _ : S.ι => c • v) β.1 / G β ∈ w143334 M β := by
      intro β
      show c • v / G β ∈ w143334 M β
      rw [(hRb β).1]
      obtain ⟨h1, h2⟩ := w418967 β β.1 (Or.inl rfl)
      refine ⟨h1, ?_⟩
      rw [h2]
      exact (((hRb β).1 (u β)).mp ((hRb β).2.2.2 (u β) (w204069 β)).1).2
    have w925635 : ∀ β ∈ S.v259673, M.ev β ((fun _ : S.ι => c • v) β.1 / G β) =
        M.ev (S.w224517 β) ((fun _ : S.ι => c • v) (S.w224517 β).1 / G β) := by
      intro β _
      show β.2.val (M.red β.1 (c • v / G β)) =
        (S.w224517 β).2.val (M.red (S.w224517 β).1 (c • v / G β))
      rw [(w418967 β β.1 (Or.inl rfl)).2, (w418967 β _ (Or.inr rfl)).2]
      exact ((hRb β).2.2.2 (u β) (w204069 β)).2.1.symm
    obtain ⟨φ', hφ', w103759⟩ := hon (fun _ => c • v) w751357 w925635
    have w330347 : φ' ∈ E := ((g1.2.2.2.1 φ').mp hφ').1
    have w501449 : w901410 M G (c • v - φ') < 1 := by
      show Finset.univ.sup (fun i => M.v i (c • v - φ') / w422934 M G i) < 1
      rw [Finset.sup_lt_iff (by simp)]
      intro i _
      rw [div_lt_one (w533691 i), Valuation.map_sub_swap]
      exact w103759 i
    have w304552 := w159613 (v - g - c⁻¹ • φ') (E.sub_mem w308160 (E.smul_mem _ w330347))
    have w694113 : g + (v - g - c⁻¹ • φ') = c⁻¹ • (c • v - φ') := by
      rw [smul_sub, inv_smul_smul₀ hc0]
      abel
    rw [w694113, g1.2.2.2.2.1, map_inv₀, inv_eq_of_mul_eq_one_right w672386] at w304552
    exact lt_irrefl _ (w304552.trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans hlt) w501449))
  refine ⟨v + w085608, fun β => ?_⟩
  have := hA 1 (by rw [map_one]) (by rw [map_one, one_mul]; exact hle) β
  rwa [one_smul] at this

end w439130.w893729.v084879
