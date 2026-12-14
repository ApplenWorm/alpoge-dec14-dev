import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace w065762

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

theorem v233583 (hC : w325526) (P : w877358 L K) {a b : K} (ha : a ≠ 0) (hb : P.v494659 (P.v121985 a + 1) b) :
    a + b ≠ 0 := by
  intro h
  have hb' : b = -a := eq_neg_of_add_eq_zero_right h
  rcases hb with w055743 | hb1
  · rw [w055743] at hb'
    exact ha (neg_eq_zero.1 hb'.symm)
  · rw [hb', P.v755959 hC.w633397] at hb1
    omega

theorem v255836 (hC : w325526) (P : w877358 L K) {ι : Type} (v : ι → K) (w573381 : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => P.v121985 (v i)) : LinearIndependent L v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have w713276 : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨i0, w802658, w159613⟩ := (s.filter fun j => g j ≠ 0).exists_min_image (fun j => P.v121985 (v j)) w713276
  have h1 : ∑ j ∈ s.filter (fun j => g j ≠ 0), g j • v j = ∑ j ∈ s, g j • v j :=
    Finset.sum_filter_of_ne fun x _ hx h0 => hx (by rw [h0, zero_smul])
  have hmem := Finset.mem_filter.1 w802658
  have ha : g i0 • v i0 ≠ 0 := smul_ne_zero hmem.2 (w573381 i0)
  have w459547 : P.v121985 (g i0 • v i0) = P.v121985 (v i0) := by
    rw [Algebra.smul_def]
    exact P.w107207 hC.w633397 hC.w041664 hmem.2 _
  have w220781 : P.v494659 (P.v121985 (g i0 • v i0) + 1) (∑ j ∈ (s.filter fun j => g j ≠ 0).erase i0, g j • v j) := by
    apply P.w479887 hC.w252861
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    have w163131 := (Finset.mem_filter.1 hjs).2
    right
    rw [w459547, Algebra.smul_def, P.w107207 hC.w633397 hC.w041664 w163131]
    have h2 := w159613 j hjs
    have h3 : P.v121985 (v j) ≠ P.v121985 (v i0) := fun h => hji (hinj h)
    omega
  exact v233583 hC P ha w220781 ((Finset.add_sum_erase _ (fun j => g j • v j) w802658).trans (h1.trans hg))

theorem w308158 (hC : w325526) (P : w877358 L K) (W : Submodule L K) [Module.Finite L W] :
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.v121985 q = j := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set ℤ, S = {j | ∃ q ∈ W, q ≠ 0 ∧ P.v121985 q = j} := ⟨_, rfl⟩
  have w351207 : ∀ j, j ∈ S ↔ ∃ q ∈ W, q ≠ 0 ∧ P.v121985 q = j := by intro j; rw [hS]; rfl
  have w816570 : ∀ j ∈ S, ∃ q, q ∈ W ∧ q ≠ 0 ∧ P.v121985 q = j := fun j hj => by
    obtain ⟨q, hq, h0, ho⟩ := (w351207 j).1 hj
    exact ⟨q, hq, h0, ho⟩
  choose! pick hpW hp0 hpo using w816570
  have hli : ∀ T : Finset ℤ, (↑T ⊆ S) → T.card ≤ finrank L W := by
    intro T hT
    have hind : LinearIndependent L (fun j : T => (⟨pick j, hpW j (hT j.2)⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      apply v255836 hC P
      · intro j
        exact hp0 j (hT j.2)
      · intro a b h
        change P.v121985 (pick a) = P.v121985 (pick b) at h
        rw [hpo a (hT a.2), hpo b (hT b.2)] at h
        exact Subtype.ext h
    have := hind.fintype_card_le_finrank
    simpa using this
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, w236722⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank L W + 1)
    have := hli T hT
    omega
  have w217731 : ∀ j, j ∈ hfin.toFinset ↔ j ∈ S := fun j => hfin.mem_toFinset
  have w477261 : ∀ n : ℕ, ∀ w ∈ W, (hfin.toFinset.filter (fun j => P.v121985 w ≤ j)).card ≤ n →
      w ∈ Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    intro n
    induction n with
    | zero =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · exfalso
        have hm : P.v121985 w ∈ hfin.toFinset.filter (fun j => P.v121985 w ≤ j) :=
          Finset.mem_filter.2 ⟨(w217731 _).2 ((w351207 _).2 ⟨w, hw, hw0, rfl⟩), le_refl _⟩
        have := Finset.card_pos.2 ⟨_, hm⟩
        omega
    | succ n ih =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      have w839087 : P.v121985 w ∈ S := (w351207 _).2 ⟨w, hw, hw0, rfl⟩
      have hb := hpW _ w839087
      have w055743 := hp0 _ w839087
      have hbo := hpo _ w839087
      have hmem : P.val (w / pick (P.v121985 w)) • pick (P.v121985 w) ∈
          Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem pick ((w217731 _).2 w839087))))
      have hw' : w - P.val (w / pick (P.v121985 w)) • pick (P.v121985 w) ∈ W := W.sub_mem hw (W.smul_mem _ hb)
      have w190203 : P.v121985 (w / pick (P.v121985 w)) = 0 := by
        rw [P.w620740 hC.w633397 hw0 w055743, hbo, sub_self]
      have hx := P.w086193 hC.w701526 (Or.inr w190203.ge : P.v494659 0 (w / pick (P.v121985 w)))
      have w759487 : w - P.val (w / pick (P.v121985 w)) • pick (P.v121985 w) =
          pick (P.v121985 w) * (w / pick (P.v121985 w) - algebraMap L K (P.val (w / pick (P.v121985 w)))) := by
        rw [Algebra.smul_def]
        field_simp
        try ring
      have w112245 : P.v494659 (P.v121985 w + 1) (w - P.val (w / pick (P.v121985 w)) • pick (P.v121985 w)) := by
        rw [w759487]
        exact P.w058150 hC.w633397 (Or.inr (le_of_eq hbo.symm)) hx
      by_cases h0 : w - P.val (w / pick (P.v121985 w)) • pick (P.v121985 w) = 0
      · rw [sub_eq_zero.1 h0]; exact hmem
      have hlt : P.v121985 w < P.v121985 (w - P.val (w / pick (P.v121985 w)) • pick (P.v121985 w)) := by
        rcases w112245 with h | h
        · exact absurd h h0
        · omega
      have hsub : hfin.toFinset.filter (fun i => P.v121985 (w - P.val (w / pick (P.v121985 w)) • pick (P.v121985 w)) ≤ i)
          ⊂ hfin.toFinset.filter (fun i => P.v121985 w ≤ i) := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨P.v121985 w, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        · exact Finset.mem_filter.2 ⟨(w217731 _).2 w839087, le_refl _⟩
        · rw [Finset.mem_filter]
          omega
      have hcard := Finset.card_lt_card hsub
      have h2 := ih _ hw' (by omega)
      have h3 : w = (w - P.val (w / pick (P.v121985 w)) • pick (P.v121985 w)) +
          P.val (w / pick (P.v121985 w)) • pick (P.v121985 w) := by abel
      rw [h3]
      exact Submodule.add_mem _ h2 hmem
  have heq : W = Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    apply le_antisymm
    · intro w hw
      exact w477261 _ w hw le_rfl
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hpW j ((w217731 j).1 hj)
  refine ⟨hfin.toFinset, le_antisymm (hli _ (by simp)) ?_, fun j => by rw [w217731, w351207]⟩
  calc finrank L W = finrank L (Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K)) := by
        rw [← heq]
    _ ≤ (hfin.toFinset.image pick).card := finrank_span_finset_le_card _
    _ ≤ hfin.toFinset.card := Finset.card_image_le

end w065762

theorem w594414 : w717329 := by
  intro hC L K _ _ _ _ P
  exact ⟨fun ι v w573381 hinj => w065762.v255836 hC P v w573381 hinj, fun W _ => w065762.w308158 hC P W⟩

end w439130.w902588.w526801
