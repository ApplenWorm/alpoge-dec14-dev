import P.M36406

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section w250663

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] [Fintype ι]
  [Fintype κ] {t : Ω}

theorem w112628 (s : ι → F) (P : w877358 Ω F) : {n | ∃ i, s i ≠ 0 ∧ P.v121985 (s i) = n}.Finite :=
  (Set.finite_range fun i => P.v121985 (s i)).subset fun n ⟨i, _, hi⟩ => ⟨i, hi⟩

theorem w363027 {s : ι → F} (hs : s ≠ 0) (P : w877358 Ω F) : ∃ i, s i ≠ 0 ∧ P.v121985 (s i) = low s P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h := Int.csInf_mem (s := {n | ∃ i, s i ≠ 0 ∧ P.v121985 (s i) = n}) ⟨_, i, hi, rfl⟩ (w112628 s P).bddBelow
  exact h

theorem w750345 {s : ι → F} (P : w877358 Ω F) {i : ι} (hi : s i ≠ 0) : low s P ≤ P.v121985 (s i) :=
  csInf_le (w112628 s P).bddBelow ⟨i, hi, rfl⟩

theorem w275253 (s : ι → F) (P : w877358 Ω F) (i : ι) : P.v494659 (low s P) (s i) := by
  by_cases hi : s i = 0
  · exact Or.inl hi
  · exact Or.inr (w750345 P hi)

theorem w304707 (hC : w325526) {s : ι → F} (hs : s ≠ 0) :
    (Function.support fun P : w877358 Ω F => -low s P).Finite := by
  have hfin : ∀ i, {P : w877358 Ω F | s i ≠ 0 ∧ P.v121985 (s i) ≠ 0}.Finite := by
    intro i
    by_cases hi : s i = 0
    · simp [hi]
    · exact (hC.w907986 Ω F (s i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset ?_
  intro P hP
  rw [Function.mem_support] at hP
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  obtain ⟨i, hi, e⟩ := w363027 hs P
  exact hP (by rw [← e, hn i hi, neg_zero])

theorem w095609 (hC : w325526) {s : ι → F} (hs : s ≠ 0) (P : w877358 Ω F) : w574403 Ω s P = -low s P := by
  unfold w574403
  rw [w902588.v211053.w436091 _ (w304707 hC hs)]

theorem w061981 (hC : w325526) {s : ι → F} (hs : s ≠ 0) (P : w877358 Ω F) (b : Valuation Ω ℝ≥0) :
    v807956 s P b ≠ 0 := by
  obtain ⟨i, hi, e⟩ := w363027 hs P
  obtain ⟨-, -, h3⟩ := w376332 hC P hi
  rw [e] at h3
  have h4 : 0 < b (P.val (s i / P.v901826 ^ low s P)) := pos_iff_ne_zero.2 ((map_ne_zero b).2 h3)
  exact (h4.trans_le (Finset.le_sup (f := fun i => b (P.val (s i / P.v901826 ^ low s P))) (Finset.mem_univ i))).ne'

theorem w231117 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : w553964 (x ⊔ y) = min (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, min_eq_right (w599189 hx h)]
  · rw [sup_eq_left.2 h, min_eq_left (w599189 hy h)]

theorem w186840 (hm : w476863 L t) {J : Type} (c : J → Ω) :
    ∀ T : Finset J, T.Nonempty → (∀ j ∈ T, c j ≠ 0) → v114827 (fun b : w267866 L t => w553964 (T.sup fun j => b.1 (c j))) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a T ha ih =>
    intro _ hc
    have h1 := (hm.product (c a) (hc a (Finset.mem_insert_self a T))).1
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using h1
    · have h2 := ih hT fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have h3 := v114827.map₂ hm.both (fun u v => min u v) (by simp) h1 h2
      refine (congrArg v114827 (funext fun b => ?_)).mpr h3
      obtain ⟨j, hj⟩ := hT
      have hp : 0 < T.sup fun j => b.1 (c j) :=
        (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc j (Finset.mem_insert_of_mem hj)))).trans_le
          (Finset.le_sup (f := fun j => b.1 (c j)) hj)
      rw [Finset.sup_insert]
      exact w231117 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc a (Finset.mem_insert_self a T)))) hp

theorem w658344 {J : Type} [Fintype J] (b : Valuation Ω ℝ≥0) (c : J → Ω) :
    (Finset.univ.sup fun j => b (c j)) = (Finset.univ.filter fun j => c j ≠ 0).sup fun j => b (c j) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => b (c j)) (by simp [hj])
  · exact Finset.sup_mono (Finset.filter_subset _ _)

theorem w586480 (k : w032377) (ht : v696127 L t) {s : ι → F} (hs : s ≠ 0) (P : w877358 Ω F) :
    v114827 (fun b : w267866 L t => w553964 (v807956 s P b.1)) := by
  obtain ⟨i, hi, e⟩ := w363027 hs P
  obtain ⟨-, -, h3⟩ := w376332 k.w482450 P hi
  rw [e] at h3
  have h := w186840 (k.w453110 ht) (fun i => P.val (s i / P.v901826 ^ low s P))
    (Finset.univ.filter fun j => P.val (s j / P.v901826 ^ low s P) ≠ 0) ⟨i, by simp [h3]⟩
    (fun j hj => (Finset.mem_filter.1 hj).2)
  refine (congrArg v114827 (funext fun b => ?_)).mpr h
  exact congrArg w553964 (w658344 b.1 (fun i => P.val (s i / P.v901826 ^ low s P)))

theorem w332831 (k : w032377) (ht : v696127 L t) {s : ι → F} (hs : s ≠ 0) (P : w877358 Ω F) :
    0 ≤ v818239 L s t P := by
  obtain ⟨i, hi, e⟩ := w363027 hs P
  obtain ⟨-, -, h3⟩ := w376332 k.w482450 P hi
  rw [e] at h3
  have hm := k.w453110 ht
  have hp := hm.product _ h3
  have hle := hm.w327158.mono hm.both (w586480 k ht hs P) hp.1 fun b => w599189
    (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h3))
    (Finset.le_sup (f := fun i => b.1 (P.val (s i / P.v901826 ^ low s P))) (Finset.mem_univ i))
  unfold v818239
  linarith [hp.2]

theorem w083189 (k : w032377) {s : ι → F} (hs : s ≠ 0) : 0 ≤ (w574403 Ω s).v957260 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : 0 ≤ (v964276 Ω (s i) + w574403 Ω s).v957260 := Finsupp.sum_nonneg fun P _ => by
    show 0 ≤ (v964276 Ω (s i) + w574403 Ω s) P
    rw [Finsupp.add_apply, w902588.v432712 k.w482450.w907986 hi, w095609 k.w482450 hs]
    linarith [w750345 P hi]
  rw [v211053.w763942, k.w482450.w962636 Ω F (s i) hi] at h
  linarith

theorem w573135 (k : w032377) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : w493449 Ω s l ∈ w169090 Ω (w574403 Ω s) := by
  rw [k.w482450.w335429 Ω F (w574403 Ω s) (w493449 Ω s l)]
  intro P
  rw [w095609 k.w482450 hs, neg_neg]
  unfold w493449
  refine P.w479887 k.w482450.w252861 _ _ _ fun i _ => ?_
  by_cases hl : algebraMap L Ω (l i) = 0
  · exact Or.inl (by simp [w220534, hl])
  · by_cases hi : s i = 0
    · exact Or.inl (by simp [hi])
    · refine Or.inr ?_
      rw [w220534, P.w107207 k.w482450.w633397 k.w482450.w041664 hl (s i)]
      exact w750345 P hi

theorem w194849 (k : w032377) (s : ι → F) {σ : F} (hσ : σ ≠ 0) : (w095070 Ω s σ).v957260 = (w574403 Ω s).v957260 := by
  rw [w095070, v211053.w763942, k.w482450.w962636 Ω F σ hσ, zero_add]

theorem w752296 (k : w032377) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    σ ∈ w169090 Ω (w574403 Ω s) ↔ 0 ≤ w095070 Ω s σ := by
  rw [k.w482450.w335429 Ω F (w574403 Ω s) σ, Finsupp.le_def]
  refine forall_congr' fun P => ?_
  rw [P.w428718 hσ]
  simp only [w095070, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    w902588.v432712 k.w482450.w907986 hσ, w095609 k.w482450 hs]
  constructor <;> intro h <;> linarith

section Range

variable {s : ι → F} {s' : κ → F}

theorem w460729 (h : Set.range s' = Set.range s) (i : κ) : ∃ j, s j = s' i := by
  have : s' i ∈ Set.range s := by rw [← h]; exact Set.mem_range_self i
  exact this

theorem w227243 (h : Set.range s' = Set.range s) (i : ι) : ∃ j, s' j = s i := by
  have : s i ∈ Set.range s' := by rw [h]; exact Set.mem_range_self i
  exact this

theorem w681399 (h : Set.range s' = Set.range s) (P : w877358 Ω F) : low s' P = low s P := by
  unfold low
  congr 1
  ext n
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := w460729 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := w227243 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩

theorem w145839 {M : Type} [SemilatticeSup M] [OrderBot M] (h : Set.range s' = Set.range s) (f : F → M) :
    (Finset.univ.sup fun i => f (s' i)) = Finset.univ.sup fun i => f (s i) := by
  have e : Finset.univ.image s' = Finset.univ.image s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.1 h a
  calc (Finset.univ.sup fun i => f (s' i)) = (Finset.univ.image s').sup f := (Finset.sup_image _ _ _).symm
    _ = (Finset.univ.image s).sup f := by rw [e]
    _ = _ := Finset.sup_image _ _ _

theorem w220173 (h : Set.range s' = Set.range s) : w574403 Ω s' = w574403 Ω s := by
  simp only [w574403, w681399 h]

theorem w228445 (h : Set.range s' = Set.range s) (P : w877358 Ω F) (b : Valuation Ω ℝ≥0) :
    v807956 s' P b = v807956 s P b := by
  unfold v807956
  rw [w681399 h P]
  exact w145839 h fun a => b (P.val (a / P.v901826 ^ low s P))

theorem w762432 (h : Set.range s' = Set.range s) (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) :
    w162444 s' n b φ = w162444 s n b φ := by
  unfold w162444
  have key : ∀ (V : ValuationSubring F) (c : Ω),
      (∃ i, ∃ a ∈ V, φ = c • (a * s' i ^ n)) ↔ ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := by
    intro V c
    constructor
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := w460729 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := w227243 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
  simp only [key]

theorem w165384 (h : Set.range s' = Set.range s) {Φ : Finset F} (hc : v665085 Φ s) : v665085 Φ s' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc.1
  obtain ⟨j, hj⟩ := w227243 h i
  refine ⟨Function.ne_iff.2 ⟨j, by rw [hj]; exact hi⟩, fun a c => ?_⟩
  obtain ⟨a', ha⟩ := w460729 h a
  obtain ⟨c', hc'⟩ := w460729 h c
  rw [← ha, ← hc']
  exact hc.2 a' c'

theorem w078495 (h : Set.range s' = Set.range s) {Φ : Finset F} {σ : F} (hg : w767388 L t Φ s σ) :
    w767388 L t Φ s' σ := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, by rw [w220173 h]; exact h2, fun b => ?_⟩
  obtain ⟨S, M, r, hM, hF, w573381⟩ := h3 b
  refine ⟨S, M, r, hM, hF, fun i => ?_⟩
  rw [w573381 i]
  congr 1
  exact (w145839 h fun a => M.v i a).symm

end Range

end w250663

theorem w870168 : w984768 := by
  intro k L Ω F _ _ _ _ _ _ t ht ι _ s hs
  refine ⟨fun P => ⟨w095609 k.w482450 hs P, w275253 s P, w363027 hs P,
    fun b => w061981 k.w482450 hs P b.1, w586480 k ht hs P, w332831 k ht hs P⟩,
    w083189 k hs, w573135 k hs, fun σ hσ => ⟨w194849 k s hσ, w752296 k hs hσ⟩,
    fun κ _ s' h => ⟨w220173 h, funext fun P => by simp only [v818239, w228445 h],
      fun n b => funext (w762432 h n b), fun Φ => ⟨w165384 h, fun σ hσ => w078495 h hσ⟩⟩⟩

end w439130.w893729.Inter
