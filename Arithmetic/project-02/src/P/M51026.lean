import P.M03498
import P.M92955

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

omit [w030724 Ω F] in
theorem w036789 {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0) (P : w877358 Ω F) :
    (∃ i, s i ≠ 0 ∧ P.v121985 (s i) = low s P) ∧ ∀ i, s i ≠ 0 → low s P ≤ P.v121985 (s i) := by
  have hfin : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.v121985 (s i) = n}.Finite :=
    (Set.finite_range fun i => P.v121985 (s i)).subset fun n ⟨i, _, e⟩ => ⟨i, e⟩
  obtain ⟨i, hi⟩ := h
  have w713276 : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.v121985 (s i) = n}.Nonempty := ⟨_, i, hi, rfl⟩
  refine ⟨Int.csInf_mem w713276 hfin.bddBelow, fun j hj => ?_⟩
  exact csInf_le hfin.bddBelow ⟨j, hj, rfl⟩

theorem w622432 (hC : w325526) {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0)
    (P : w877358 Ω F) : w574403 Ω s P = -low s P := by
  unfold w574403
  apply v211053.w436091
  have hsub : (Function.support fun P : w877358 Ω F => -low s P) ⊆
      ⋃ i : {i // s i ≠ 0}, {P : w877358 Ω F | P.v121985 (s i) ≠ 0} := by
    intro Q hQ
    rw [Function.mem_support] at hQ
    obtain ⟨⟨i, hi, e⟩, -⟩ := w036789 s h Q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [e]
    intro h0
    apply hQ
    simp [h0]
  exact (Set.finite_iUnion fun i => hC.w907986 Ω F _ i.2).subset hsub

omit [w030724 Ω F] in
theorem w647627 {D : v211053 Ω F} (h : ∀ P, 0 ≤ D P) : 0 ≤ D.v957260 :=
  Finsupp.sum_nonneg fun P _ => h P

omit [w030724 Ω F] in
theorem w037590 {D : v211053 Ω F} (h : ∀ P, 0 ≤ D P) {P : w877358 Ω F} (hP : 0 < D P) :
    0 < D.v957260 := by
  have hm : P ∈ D.support := Finsupp.mem_support_iff.mpr hP.ne'
  have := Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) hm
  have e : D.v957260 = ∑ Q ∈ D.support, D Q := rfl
  omega

theorem w537963 (hC : w325526) (S : Finset F) (hS : w534867 S) :
    (∀ s ∈ S, s ∈ w169090 Ω (w269440 Ω S)) ∧ 0 ≤ (w269440 Ω S).v957260 ∧ ∀ P : w877358 Ω F,
      w269440 Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.v121985 s = -w269440 Ω S P := by
  obtain ⟨s0, hs0, w936455⟩ := hS
  have hex : ∃ i : S, (fun s : S => (s : F)) i ≠ 0 := ⟨⟨s0, hs0⟩, w936455⟩
  have w672845 : ∀ P, w269440 Ω S P = -low (fun s : S => (s : F)) P := fun P => w622432 hC _ hex P
  refine ⟨fun s hs => ?_, ?_, fun P => ⟨w672845 P, ?_⟩⟩
  · rw [hC.w335429 Ω F]
    intro P
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      rw [w672845, neg_neg]
      exact (w036789 _ hex P).2 ⟨s, hs⟩ h0
  · have hle : ∀ P, 0 ≤ (w269440 Ω S + v964276 Ω s0) P := by
      intro P
      rw [Finsupp.add_apply, w672845, v432712 hC.w907986 w936455]
      have := (w036789 _ hex P).2 ⟨s0, hs0⟩ w936455
      simp only at this
      omega
    have := w647627 hle
    rwa [v211053.w763942, hC.w962636 Ω F s0 w936455, add_zero] at this
  · obtain ⟨i, hi, e⟩ := (w036789 _ hex P).1
    exact ⟨i, i.2, hi, by rw [w672845, neg_neg]; exact e⟩

theorem w672678 (hC : w325526) (a : F) (E : v211053 Ω F) (ha : a ≠ 0) (φ : F) :
    a * φ ∈ w169090 Ω (E - v964276 Ω a) ↔ φ ∈ w169090 Ω E := by
  rw [hC.w335429 Ω F, hC.w335429 Ω F]
  refine forall_congr' fun P => ?_
  rw [Finsupp.sub_apply, v432712 hC.w907986 ha]
  by_cases hφ : φ = 0
  · simp [hφ, w877358.v494659]
  rw [P.w428718 (mul_ne_zero ha hφ), P.w428718 hφ, hC.w633397 Ω F P a φ ha hφ]
  omega

theorem w051975 (hC : w325526) (u : F) (hu : w345138 Ω [u]) :
    0 < (w269440 Ω ({1, u} : Finset F)).v957260 := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  have hu0 : u ≠ 0 := by simpa using hnc 0
  obtain ⟨P, hP⟩ : ∃ P : w877358 Ω F, ¬P.v494659 0 u := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨c, hc⟩ := hC.w596665 Ω F u h
    exact hnc c hc
  rw [P.w428718 hu0] at hP
  have hm := (w537963 (Ω := Ω) hC ({1, u} : Finset F) (w556082 u)).1
  have h1 : ∀ Q : w877358 Ω F, 0 ≤ w269440 Ω ({1, u} : Finset F) Q := by
    intro Q
    have := (hC.w335429 Ω F _ 1).mp (hm 1 (by simp)) Q
    rw [Q.w428718 one_ne_zero, Q.v976526 hC.w633397] at this
    omega
  have h2 := (hC.w335429 Ω F _ u).mp (hm u (by simp)) P
  rw [P.w428718 hu0] at h2
  exact w037590 h1 (P := P) (by omega)

theorem w499001 (hC : w325526) (u : F) (hu : w345138 Ω [u]) :
    {c : Ω | ∃ P : w877358 Ω F, 2 ≤ P.v121985 (u - algebraMap Ω F c)}.Finite := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  obtain ⟨D, hD⟩ := hC.w348956 Ω F u hnc
  let Φ : Frame Ω F := ⟨u, D, hD⟩
  refine ((Φ.K.support.finite_toSet).image fun P => P.val u).subset ?_
  rintro c ⟨P, hP⟩
  have w713276 : u - algebraMap Ω F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hg : P.v494659 1 (u - algebraMap Ω F c) := (P.w428718 w713276).mpr (by omega)
  refine ⟨P, ?_, P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hg⟩
  have hz := P.w768506 hC.w477299
  have w333658 := P.w211839 hC.w477299
  obtain ⟨hDz, hK⟩ := Φ.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
  set z := P.v901826 with w080598
  have w437432 : D z ≠ 0 := hDz
  have hK' : Φ.K P = -(P.v121985 (D z)) := hK
  let a : Derivation ℤ F F := (D z)⁻¹ • D.restrictScalars ℤ
  have ha : ∀ f, a f = (D z)⁻¹ * D f := fun f => by
    simp only [a, Derivation.smul_apply, Derivation.restrictScalars_apply, smul_eq_mul]
  set h := (u - algebraMap Ω F c) / z with hh
  have hgh : u - algebraMap Ω F c = z * h := by rw [hh, mul_div_cancel₀ _ w333658]
  have w767044 : h ≠ 0 := div_ne_zero w713276 w333658
  have w094721 : 1 ≤ P.v121985 h := by
    rw [hh, P.w620740 hC.w633397 w713276 w333658, hz]
    omega
  have w180800 : h ∈ P.R := (hC.w130204 Ω F P h).mpr ((P.w428718 w767044).mpr (by omega))
  have key := (hC.w078483 Ω F P z a 0 hz (fun c' => by simp [ha])).1.mpr
    (by rw [ha, inv_mul_cancel₀ w437432]; exact P.R.one_mem) h w180800
  have w659569 : P.v494659 0 (a h) := (hC.w130204 Ω F P _).mp key
  have w535100 : a (u - algebraMap Ω F c) = (D z)⁻¹ := by
    rw [ha, map_sub, D.map_algebraMap, hD, sub_zero, mul_one]
  have w873436 : a (u - algebraMap Ω F c) = z * a h + h * 1 := by
    rw [hgh, Derivation.leibniz, ha z, inv_mul_cancel₀ w437432, smul_eq_mul, smul_eq_mul]
  have w112245 : P.v494659 1 ((D z)⁻¹) := by
    rw [← w535100, w873436]
    refine hC.w252861 Ω F P 1 _ _ ?_ ?_
    · simpa using P.w058150 hC.w633397 ((P.w428718 w333658).mpr hz.ge) w659569
    · rw [mul_one]
      exact (P.w428718 w767044).mpr w094721
  rw [P.w428718 (inv_ne_zero w437432), P.w926864 hC.w633397 w437432] at w112245
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hK']
  omega

end

theorem w142935 : w619768 := by
  intro hB Ω F _ _ _ _
  exact ⟨fun S hS => w537963 hB.1 S hS, fun a E ha φ => w672678 hB.1 a E ha φ,
    fun u hu => ⟨w499001 hB.1 u hu, w051975 hB.1 u hu⟩⟩

end w439130.w893729.w657597
