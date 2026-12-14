import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w557417 (S : Finset (w877358 k F)) (α : w877358 k F → F)
    (hα : ∀ P ∉ S, α P = 0) : α ∈ w165370 k F := by
  apply Submodule.subset_span
  refine (S.finite_toSet).subset fun P hP => ?_
  by_contra hS
  exact hP (by rw [hα P hS]; exact P.w919951 0)

private theorem w102763 (hM : w458836) (hA : w290944) (hC : w620385)
    {E : v211053 k F} {α : w877358 k F → F} (hα : α ∈ w119155 E) (P : w877358 k F) :
    P.v494659 (-(E P)) (α P) := by
  induction hα using Submodule.span_induction with
  | mem x hx => exact hx P
  | zero => exact P.w919951 _
  | add x y _ _ hx hy => exact hA k F P _ _ _ hx hy
  | smul c x _ hx =>
    have h := P.w058150 hM (P.w133803 hC c) hx
    rw [zero_add, ← Algebra.smul_def] at h
    exact h

private theorem w394603 (hI : w312677) (Φ : Frame k F) (E : v211053 k F) (q : F) :
    q ∈ Φ.R 1 (-E) ↔ ∀ P : w877358 k F, P.v494659 (E P - Φ.K P) q := by
  unfold Frame.R
  rw [hI k F]
  refine forall_congr' fun P => ?_
  have : -(((1 : ℤ) • Φ.K + -E) P) = E P - Φ.K P := by
    simp only [one_smul, Finsupp.add_apply, Finsupp.neg_apply]
    ring
  rw [this]

private theorem w486113 (hM : w458836) (hA : w290944) (hP : w478370)
    (hV : w424825) (Φ : Frame k F) (P : w877358 k F) : ∃ z : F, P.v121985 z = 1 ∧ Φ.D z ≠ 0 := by
  by_cases h0 : Φ.D P.v901826 ≠ 0
  · exact ⟨P.v901826, P.w768506 hP, h0⟩
  push Not at h0
  obtain ⟨y, hy1, w215061⟩ : ∃ y : F, P.v494659 1 y ∧ Φ.D y ≠ 0 := by
    by_cases hx : P.v494659 0 Φ.x
    · refine ⟨Φ.x - algebraMap k F (P.val Φ.x), P.w086193 hV hx, ?_⟩
      rw [map_sub, Derivation.map_algebraMap, Φ.hD, sub_zero]
      exact one_ne_zero
    · have hx0 : Φ.x ≠ 0 := fun h => hx (by rw [h]; exact P.w919951 0)
      have w472461 : P.v121985 Φ.x < 0 := by
        by_contra hle
        exact hx (Or.inr (by omega))
      refine ⟨Φ.x⁻¹, Or.inr (by rw [P.w926864 hM hx0]; omega), fun hD0 => ?_⟩
      have h1 := Φ.D.leibniz Φ.x Φ.x⁻¹
      rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero, hD0, Φ.hD, smul_zero, zero_add,
        smul_eq_mul, mul_one] at h1
      exact inv_ne_zero hx0 h1.symm
  have hy0 : y ≠ 0 := fun h => w215061 (by rw [h, map_zero])
  have w281160 : 1 ≤ P.v121985 y := (P.w428718 hy0).mp hy1
  have hu0 : (1 : F) + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this, P.w007814 hM] at w281160
    omega
  have hu : P.v121985 (1 + y) = 0 := by
    have w112245 : P.v494659 0 (1 + y) :=
      hA k F P 0 1 y (Or.inr (by rw [P.v976526 hM])) (P.w826404 (by norm_num) hy1)
    have w614514 : 0 ≤ P.v121985 (1 + y) := (P.w428718 hu0).mp w112245
    by_contra w713276
    have h1 : P.v494659 1 (1 + y) := Or.inr (by omega)
    have h2 := P.w305260 hM hA h1 hy1
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact one_ne_zero h2
    · rw [P.v976526 hM] at h2
      omega
  have w333658 : P.v901826 ≠ 0 := P.w211839 hP
  refine ⟨P.v901826 * (1 + y), ?_, ?_⟩
  · rw [hM k F P _ _ w333658 hu0, P.w768506 hP, hu, add_zero]
  · rw [Derivation.leibniz, h0, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul]
    exact mul_ne_zero w333658 w215061

private theorem w462185 (hM : w458836) (hA : w290944) (hP : w478370) (hV : w424825)
    (hK : w742985) (hS : w185374) (Φ : Frame k F) (P : w877358 k F) {g : F} (hg : g ≠ 0)
    (w472461 : P.v121985 g = -(Φ.K P) - 1) : Φ.v163401 P g ≠ 0 := by
  obtain ⟨z, hz, hDz⟩ := w486113 hM hA hP hV Φ P
  have w333658 : z ≠ 0 := fun h => hDz (by rw [h, map_zero])
  rw [hS k F Φ P z g hz (Or.inr (by omega))]
  have hKP := hK k F Φ P z hz
  have ha0 : g * z / Φ.D z ≠ 0 := div_ne_zero (mul_ne_zero hg w333658) hDz
  have w755047 : P.v121985 (g * z / Φ.D z) = 0 := by
    rw [P.w620740 hM (mul_ne_zero hg w333658) hDz, hM k F P g z hg w333658, w472461, hz]
    omega
  intro w107972
  have h1 := P.w086193 hV (Or.inr (by omega) : P.v494659 0 (g * z / Φ.D z))
  rw [w107972, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha0 h1
  · omega

private noncomputable def w662873 (P : w877358 k F) (g : F) : w877358 k F → F :=
  fun Q => if Q = P then g else 0

private theorem w349819 (P : w877358 k F) (g : F) : w662873 P g ∈ w165370 k F :=
  w557417 {P} _ fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp [w662873, hQ]

private theorem w835488 (Φ : Frame k F) (lam : (w877358 k F → F) →ₗ[k] k)
    (w605702 : ∀ α ∈ w165370 k F, ∀ S : Finset (w877358 k F), (∀ P ∉ S, P.v494659 (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.v163401 P (α P)) (P : w877358 k F) (g : F) :
    lam (w662873 P g) = Φ.v163401 P g := by
  rw [w605702 _ (w349819 P g) {P} fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp only [w662873, hQ, ↓reduceIte]
    exact Q.w919951 _]
  simp [w662873]

theorem w728015 : w579439 := by
  intro hW w511750 _ w333706 w181890 hRS hK hI _ _ hM hA hC _ hP hV k F _ _ _ _ Φ E S h
  obtain ⟨lam, w605702, hdiag⟩ := w511750 k F Φ
  constructor
  · rintro ⟨f, w296595, w888781⟩ q hq
    rw [w394603 hI] at hq
    have hfq : ∀ P ∉ S, P.v494659 (-(Φ.K P)) (f * q) := fun P w572634 => by
      have := P.w058150 hM (w888781 P w572634) (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    have hmem : (fun _ : w877358 k F => f * q) ∈ w165370 k F := by
      apply Submodule.subset_span
      refine ((S ∪ Φ.K.support).finite_toSet).subset fun P hP => ?_
      by_contra w572634
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or,
        Finsupp.mem_support_iff, not_not] at w572634
      have := hfq P w572634.1
      rw [w572634.2, neg_zero] at this
      exact hP this
    have hsum : ∑ P ∈ S, Φ.v163401 P (f * q) = 0 := by
      rw [← w605702 _ hmem S hfq]
      exact hdiag _ ⟨f * q, rfl⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun P w572634 => ?_
    have hsplit : h P * q = (h P - f) * q + f * q := by ring
    rw [hsplit, (w333706 k F Φ P _ _ 1).1]
    have hreg : P.v494659 (-(Φ.K P)) ((h P - f) * q) := by
      have h1 : P.v494659 (-(E P)) (h P - f) := by
        have := P.w621548 hM (w296595 P w572634)
        rwa [neg_sub] at this
      have := P.w058150 hM h1 (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    rw [w181890 k F Φ P _ hreg, zero_add]
  · intro w286148
    by_contra hno
    set β : w877358 k F → F := fun P => if P ∈ S then h P else 0 with hβ
    set W := w119155 E ⊔ v930599 k F with w591657
    have w018990 : β ∉ W := by
      intro hmem
      obtain ⟨a, ha, d, hd, w437290⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨g, rfl⟩ := hd
      apply hno
      refine ⟨g, fun P w572634 => ?_, fun P w572634 => ?_⟩
      · have hPa := congrFun w437290 P
        simp only [hβ, w572634, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g - h P = -(a P) := by rw [← hPa]; ring
        rw [this]
        exact P.w621548 hM (w102763 hM hA hC ha P)
      · have hPa := congrFun w437290 P
        simp only [hβ, w572634, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g = -(a P) := by linear_combination hPa
        rw [this]
        exact P.w621548 hM (w102763 hM hA hC ha P)
    obtain ⟨μ, w296000, hμβ⟩ : ∃ μ : (w877358 k F → F) →ₗ[k] k, (∀ α ∈ W, μ α = 0) ∧ μ β ≠ 0 := by
      have hq : W.mkQ β ≠ 0 := by
        rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      have := mt (Module.forall_dual_apply_eq_zero_iff k (W.mkQ β)).mp hq
      push Not at this
      obtain ⟨φ, hφ⟩ := this
      refine ⟨φ ∘ₗ W.mkQ, fun α hα => ?_, hφ⟩
      simp [(Submodule.Quotient.mk_eq_zero W).mpr hα]
    have w814361 : β ≠ 0 := fun h0 => hμβ (by rw [h0, map_zero])
    obtain ⟨P0, -⟩ := Function.ne_iff.mp w814361
    have w353495 : ∀ α ∈ w119155 Φ.K ⊔ v930599 k F, lam α = 0 := by
      intro α hα
      have hle : w119155 Φ.K ⊔ v930599 k F ≤ LinearMap.ker lam := by
        refine sup_le (Submodule.span_le.mpr fun x hx => ?_) fun x hx => hdiag x hx
        have hxa : x ∈ w165370 k F := by
          apply Submodule.subset_span
          refine (Φ.K.support.finite_toSet).subset fun P hP => ?_
          by_contra hPK
          simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hPK
          have := hx P
          rw [hPK, neg_zero] at this
          exact hP this
        change lam x = 0
        rw [w605702 x hxa ∅ fun P _ => hx P, Finset.sum_empty]
      exact hle hα
    have w728724 : ∃ α ∈ w165370 k F, lam α ≠ 0 := by
      obtain ⟨z, hz, hDz⟩ := w486113 hM hA hP hV Φ P0
      have w333658 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      refine ⟨w662873 P0 (z ^ (-(Φ.K P0) - 1)), w349819 _ _, ?_⟩
      rw [w835488 Φ lam w605702]
      refine w462185 hM hA hP hV hK hRS Φ P0 (zpow_ne_zero _ w333658) ?_
      rw [P0.w674486 hM w333658, hz, mul_one]
    obtain ⟨f, hf⟩ := hW k F lam μ Φ.K E w353495 w296000 w728724
    have hfR : f ∈ Φ.R 1 (-E) := by
      rw [w394603 hI]
      intro P
      by_contra w112245
      have w029106 : f ≠ 0 := fun h0 => w112245 (Or.inl h0)
      have hlt : P.v121985 f < E P - Φ.K P := by
        by_contra hle
        exact w112245 (Or.inr (by omega))
      obtain ⟨z, hz, hDz⟩ := w486113 hM hA hP hV Φ P
      have w333658 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      set v : F := z ^ (-(P.v121985 f) - Φ.K P - 1) with w573381
      have w961853 : v ≠ 0 := zpow_ne_zero _ w333658
      have w880036 : P.v121985 v = -(P.v121985 f) - Φ.K P - 1 := by
        rw [w573381, P.w674486 hM w333658, hz, mul_one]
      have w026671 : w662873 P v ∈ w119155 E := by
        apply Submodule.subset_span
        intro Q
        by_cases hQ : Q = P
        · simp only [w662873, hQ, ↓reduceIte]
          exact Or.inr (by omega)
        · simp only [w662873, hQ, ↓reduceIte]
          exact Q.w919951 _
      have h1 : μ (w662873 P v) = 0 := w296000 _ (Submodule.mem_sup_left w026671)
      rw [hf _ (w349819 P v)] at h1
      have hloc : (fun Q => f * w662873 P v Q) = w662873 P (f * v) := by
        funext Q
        simp only [w662873]
        split_ifs <;> simp
      rw [hloc, w835488 Φ lam w605702] at h1
      refine w462185 hM hA hP hV hK hRS Φ P (mul_ne_zero w029106 w961853) ?_ h1
      rw [hM k F P f v w029106 w961853, w880036]
      ring
    apply hμβ
    have w524668 : β ∈ w165370 k F := w557417 S β fun P hP => by simp [hβ, hP]
    have w364543 : (fun P => f * β P) ∈ w165370 k F :=
      w557417 S _ fun P hP => by simp [hβ, hP]
    rw [hf β w524668, w605702 _ w364543 S fun P hP => by
      simp only [hβ, hP, ↓reduceIte, mul_zero]
      exact P.w919951 _]
    rw [← w286148 f hfR]
    refine Finset.sum_congr rfl fun P hP => ?_
    simp only [hβ, hP, ↓reduceIte, mul_comm]

end w439130.w902588
