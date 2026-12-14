import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w830495

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem w873980 {S : w753444 L} (M : w289150 Ω F S) {β : S.w931005} {x : F} (h : x ∈ M.v129527 β) :
    x ∈ M.v129527 (S.w224517 β) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy => h1 y ?_, h3, by rw [S.w460929]; exact h2⟩
  unfold w289150.Over at hy ⊢
  rw [S.w460929] at hy
  exact hy.symm

theorem w532924 {S : w753444 L} {β : S.w931005} (h : β ∈ S.v259673) : S.w224517 β ∈ S.v259673 := by
  unfold w753444.v259673 at h ⊢
  rw [Set.Finite.mem_toFinset] at h ⊢
  intro h'
  rw [S.w460929] at h'
  exact h h'.symm

theorem w029268 {S : w753444 L} (i : S.ι) (P : w877358 L (S.K i)) :
    S.w426872 i P = if (⟨i, P⟩ : S.w931005) ∈ S.v259673 then 1 else 0 := by
  unfold w753444.w426872
  apply v211053.w436091
  refine (Set.Finite.preimage (f := Sigma.mk i) (fun _ _ _ _ h => sigma_mk_injective h)
    S.v259673.finite_toSet).subset ?_
  intro P hP
  by_contra h
  apply hP
  show (if (⟨i, P⟩ : S.w931005) ∈ S.v259673 then (1 : ℤ) else 0) = 0
  rw [ite_eq_right_iff]
  exact fun h' => absurd h' h

theorem w853730 {S : w753444 L} (i : S.ι) (P : w877358 L (S.K i)) : 0 ≤ S.w426872 i P := by
  rw [w029268]
  split_ifs <;> norm_num

theorem w073840 {K : Type} [Field K] [Algebra L K] {D : v211053 L K} (hD : 0 ≤ D) :
    0 ≤ D.v957260 := by
  unfold v211053.v957260 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using hD P

end w830495

theorem w830495 : w565801 := by
  intro k hR w417284 w378007 hO L Ω F _ _ _ _ _ _ t ht X b S M hM G n a hG hn ha
  have cl := k.w482450
  have w174694 := cl.w633397
  have w896754 := cl.w252861
  have w392221 := k.v508934 ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := w417284 L Ω F t ht X b S M hM G hG
  have w069986 := hO L Ω F t ht X b S M hM
  have reg : ∀ β, ∀ x ∈ M.v129527 β, M.v β.1 x ≤ 1 ∧ β.2.v494659 0 (M.red β.1 x) := fun β x hx =>
    ((hRb β).1 x).1 ((hRb β).2.2.2 x hx).1
  have hsub : ∀ i x y, M.v i x ≤ 1 → M.v i y ≤ 1 → M.v i (x - y) ≤ 1 := fun i x y hx hy =>
    ((M.v i).map_sub x y).trans (max_le hx hy)
  have hc : ∀ i, ∃ c : Ω, ∀ P, M.v i (c • G ⟨i, P⟩) = 1 := by
    intro i
    have := cl.w807625 L (S.K i)
    obtain ⟨P0⟩ : Nonempty (w877358 L (S.K i)) := inferInstance
    obtain ⟨c, hc⟩ := w392221.scale i (G ⟨i, P0⟩) (hG.ne _)
    refine ⟨c, fun P => ?_⟩
    rw [w392221.smul] at hc ⊢
    rwa [hG.size i P P0]
  choose c hc using hc
  have w690522 : ∀ β : S.w931005, M.v β.1 (c β.1 • G β) = 1 := fun β => hc β.1 β.2
  have hc0 : ∀ β : S.w931005, algebraMap Ω F (c β.1) ≠ 0 := fun β h0 => by
    have := w690522 β
    rw [Algebra.smul_def, h0, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hW : ∀ β : S.w931005, M.red β.1 (c β.1 • G β) ≠ 0 := fun β h0 => by
    have := ((hM.w156057 β.1 _ (w690522 β).le).mp h0)
    rw [w690522 β] at this
    exact lt_irrefl _ this
  have w624778 : ∀ β : S.w931005, w203214 M G β.1 β.2 = -β.2.v121985 (M.red β.1 (c β.1 • G β)) := fun β => by
    rw [(g1.2.1 β).1, w392221.w697669 β (G β) (c β.1) (w690522 β)]
  have w603770 : ∀ β : S.w931005, β.2.v494659 (-β.2.v121985 (M.red β.1 (c β.1 • G β)))
      (M.red β.1 (c β.1 • G β))⁻¹ := fun β =>
    (β.2.w428718 (inv_ne_zero (hW β))).mpr (by rw [β.2.w926864 w174694 (hW β)])
  have hca : ∀ β : S.w931005, c β.1 • a β = (a β / G β) * (c β.1 • G β) := fun β => by
    rw [Algebra.smul_def, Algebra.smul_def]
    field_simp [hG.ne β]
  have w057364 : ∀ β : S.w931005, M.v β.1 (c β.1 • a β) ≤ 1 := fun β => by
    rw [hca, map_mul, w690522, mul_one]
    exact (reg β _ (ha β).1).1
  have hA : ∀ β : S.w931005, β.2.v494659 (β.2.v121985 (M.red β.1 (c β.1 • G β))) (M.red β.1 (c β.1 • a β)) :=
    fun β => by
      rw [hca, hM.w574632 _ _ _ (reg β _ (ha β).1).1 (w690522 β).le]
      simpa using β.2.w058150 w174694 (reg β _ (ha β).1).2 ((β.2.w428718 (hW β)).mpr le_rfl)
  have hf : ∀ i, ∃ f : S.K i, ∀ P : w877358 L (S.K i),
      P.v494659 (n i P + S.w426872 i P - w203214 M G i P) (f - M.red i (c i • a ⟨i, P⟩)) := by
    intro i
    set E : v211053 L (S.K i) := w203214 M G i - n i - S.w426872 i with hE
    have hbot : w169090 L ((1 : ℤ) • (S.X i).K + -E) = ⊥ := by
      apply cl.w171880
      rw [v211053.w763942, v211053.w276862, v211053.w354840, hE, v211053.w670036,
        v211053.w670036]
      have h1 : S.d i + (n i).v957260 < (w203214 M G i).v957260 := (hn i).2
      have h2 : S.d i = ((S.X i).K + S.w426872 i).v957260 := rfl
      rw [v211053.w763942] at h2
      omega
    obtain ⟨f, hf1, hf2⟩ := (cl.w055158 L (S.K i) (S.X i) E ((n i).support ∪ (S.w426872 i).support)
      fun P => M.red i (c i • a ⟨i, P⟩)).mpr (by
        intro q hq
        have w190203 : q = 0 := by
          have h' : q ∈ w169090 L ((1 : ℤ) • (S.X i).K + -E) := hq
          rw [hbot] at h'
          exact (Submodule.mem_bot L).mp h'
        subst w190203
        apply Finset.sum_eq_zero
        intro P _
        have h3 := (cl.w848692 L (S.K i) (S.X i) P 0 0 0).1
        simp only [mul_zero, add_zero] at h3 ⊢
        linear_combination -h3)
    refine ⟨f, fun P => ?_⟩
    have w203611 : -(E P) = n i P + S.w426872 i P - w203214 M G i P := by
      rw [hE]
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      ring
    by_cases hP : P ∈ (n i).support ∪ (S.w426872 i).support
    · rw [← w203611]
      exact hf1 P hP
    · have w143865 : n i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h0))
      have w697155 : S.w426872 i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h0))
      rw [← w203611]
      apply P.w305260 w174694 w896754 (hf2 P hP)
      rw [w203611, w143865, w697155, zero_add, zero_sub, w624778 ⟨i, P⟩, neg_neg]
      exact hA ⟨i, P⟩
  choose f hf using hf
  have hlift : ∀ i, ∃ y : F, M.v i y ≤ 1 ∧ M.red i y = f i := fun i => hM.w429765 i (f i)
  choose y hyv hyr using hlift
  set h : S.ι → F := fun i => (c i)⁻¹ • y i with hh
  have w157548 : ∀ β : S.w931005, ∀ x, M.v β.1 x ≤ 1 → M.v β.1 (x / (c β.1 • G β)) ≤ 1 ∧
      M.red β.1 (x / (c β.1 • G β)) = M.red β.1 x * (M.red β.1 (c β.1 • G β))⁻¹ := by
    intro β x hx
    have hi : M.v β.1 (c β.1 • G β)⁻¹ = 1 := by rw [map_inv₀, w690522, inv_one]
    refine ⟨by rw [map_div₀, w690522, div_one]; exact hx, ?_⟩
    rw [div_eq_mul_inv, hM.w574632 _ _ _ hx hi.le, w392221.inv _ _ (w690522 β)]
  have w739744 : ∀ β : S.w931005, h β.1 / G β = y β.1 / (c β.1 • G β) := fun β => by
    simp only [hh, Algebra.smul_def, map_inv₀]
    have := hc0 β
    field_simp [hG.ne β]
  have w159819 : ∀ β : S.w931005, (h β.1 - a β) / G β = (y β.1 - c β.1 • a β) / (c β.1 • G β) :=
    fun β => by
      simp only [hh, Algebra.smul_def, map_inv₀]
      have := hc0 β
      field_simp [hG.ne β]
  have w735866 : ∀ β : S.w931005, M.v β.1 (h β.1 / G β) ≤ 1 := fun β => by
    rw [w739744]
    exact (w157548 β _ (hyv β.1)).1
  have w345537 : ∀ β : S.w931005, M.v β.1 ((h β.1 - a β) / G β) ≤ 1 := fun β => by
    rw [sub_div]
    exact hsub _ _ _ (w735866 β) (reg β _ (ha β).1).1
  have key : ∀ β : S.w931005, β.2.v494659 (n β.1 β.2 + S.w426872 β.1 β.2)
      (M.red β.1 ((h β.1 - a β) / G β)) := fun β => by
    have w573381 := hsub _ _ _ (hyv β.1) (w057364 β)
    rw [w159819, (w157548 β _ w573381).2, w392221.sub _ _ _ (hyv β.1) (w057364 β), hyr]
    refine β.2.w826404 (le_of_eq ?_) (β.2.w058150 w174694 (hf β.1 β.2) (w603770 β))
    rw [w624778 β]
    ring
  have w122193 : ∀ (γ : S.w931005) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 → γ.2.v494659 0 (M.red γ.1 z) →
      γ.2.v494659 1 (M.red γ.1 (x - z)) → γ.2.v494659 0 (M.red γ.1 x) ∧ M.ev γ x = M.ev γ z := by
    intro γ x z hx hz w333658 h1
    have hr : M.red γ.1 x = M.red γ.1 (x - z) + M.red γ.1 z := by
      rw [← hM.w315292 _ _ _ (hsub _ _ _ hx hz) hz, sub_add_cancel]
    refine ⟨by rw [hr]; exact w896754 _ _ γ.2 0 _ _ (γ.2.w826404 (by norm_num) h1) w333658, ?_⟩
    show γ.2.val (M.red γ.1 x) = γ.2.val (M.red γ.1 z)
    apply γ.2.v994837 w174694 w896754 cl.w041664 cl.w701526
    rw [hr, add_sub_assoc]
    exact w896754 _ _ γ.2 1 _ _ h1 (γ.2.w086193 cl.w701526 w333658)
  have w777373 : ∀ (γ : S.w931005) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 →
      γ.2.v494659 0 (M.red γ.1 z) → γ.2.v494659 0 (M.red γ.1 (x - z)) → γ.2.v494659 0 (M.red γ.1 x) := by
    intro γ x z hx hz w333658 h0
    rw [← sub_add_cancel x z, hM.w315292 _ _ _ (hsub _ _ _ hx hz) hz]
    exact w896754 _ _ γ.2 0 _ _ h0 w333658
  have w751357 : ∀ β : S.w931005, h β.1 / G β ∈ w143334 M β := fun β => by
    rw [(hRb β).1]
    have hz := reg β _ (ha β).1
    refine ⟨w735866 β, w777373 β _ _ (w735866 β) hz.1 hz.2 ?_⟩
    rw [← sub_div]
    refine β.2.w826404 ?_ (key β)
    have := (hn β.1).1 β.2
    have := w830495.w853730 β.1 β.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  have hnn : ∀ γ : S.w931005, γ ∈ S.v259673 → 1 ≤ n γ.1 γ.2 + S.w426872 γ.1 γ.2 := fun γ hγ => by
    have hc1 : S.w426872 γ.1 γ.2 = 1 := by
      rw [w830495.w029268]
      split_ifs with h'
      · rfl
      · exact absurd hγ h'
    have := (hn γ.1).1 γ.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have w925635 : ∀ β ∈ S.v259673, M.ev β (h β.1 / G β) = M.ev (S.w224517 β) (h (S.w224517 β).1 / G β) := by
    intro β hβ
    have hz := reg β _ (ha β).1
    have e1 := (w122193 β _ _ (w735866 β) hz.1 hz.2 (by
      rw [← sub_div]; exact β.2.w826404 (hnn β hβ) (key β))).2
    have hγ : S.w224517 β ∈ S.v259673 := w830495.w532924 hβ
    have w311397 := reg (S.w224517 β) _ (w830495.w873980 M (ha β).1)
    have w064695 := reg (S.w224517 β) _ (w830495.w873980 M (hG.w224517 β))
    have w626393 : a (S.w224517 β) = a β := (ha β).2
    have w403374 : h (S.w224517 β).1 / G β = (h (S.w224517 β).1 / G (S.w224517 β)) * (G (S.w224517 β) / G β) := by
      field_simp [hG.ne β, hG.ne (S.w224517 β)]
    have w839396 : h (S.w224517 β).1 / G β - a β / G β =
        ((h (S.w224517 β).1 - a (S.w224517 β)) / G (S.w224517 β)) * (G (S.w224517 β) / G β) := by
      rw [w626393]
      field_simp [hG.ne β, hG.ne (S.w224517 β)]
    have hx' : M.v (S.w224517 β).1 (h (S.w224517 β).1 / G β) ≤ 1 := by
      rw [w403374, map_mul]
      exact mul_le_one' (w735866 _) w064695.1
    have e2 := (w122193 (S.w224517 β) _ _ hx' w311397.1 w311397.2 (by
      rw [w839396, hM.w574632 _ _ _ (w345537 _) w064695.1]
      refine (S.w224517 β).2.w826404 ?_ ((S.w224517 β).2.w058150 w174694 (key _) w064695.2)
      have := hnn _ hγ
      omega)).2
    have w694113 := ((hRb β).2.2.2 _ (ha β).1).2.1
    rw [e1, e2, w694113]
  have w028192 : w885911 M G (∅ : Set S.ι) := by
    refine ⟨fun β _ h0 => by simp at h0, fun i h0 => by simp at h0, fun i _ => ?_⟩
    have := w830495.w073840 (hn i).1
    have h1 := (hn i).2
    omega
  obtain ⟨-, hon⟩ := w069986 G ∅ hG w028192
  obtain ⟨φ, hφ, w103759⟩ := hon h w751357 w925635
  refine ⟨φ, hφ, fun β => ?_⟩
  have w240261 : w422934 M G β.1 = M.v β.1 (G β) := (g1.2.1 β).2.2.1
  have w736210 : 0 < M.v β.1 (G β) := by
    rw [pos_iff_ne_zero]
    exact (M.v β.1).ne_zero_iff.mpr (hG.ne β)
  have hlt : M.v β.1 ((φ - h β.1) / G β) < 1 := by
    rw [map_div₀, div_lt_one w736210, ← w240261]
    exact w103759 β.1
  have hsplit : (φ - a β) / G β = (φ - h β.1) / G β + (h β.1 - a β) / G β := by ring
  rw [hsplit, hM.w315292 _ _ _ hlt.le (w345537 β), (hM.w156057 _ _ hlt.le).mpr hlt, zero_add]
  exact key β

end w439130.w893729.v084879
