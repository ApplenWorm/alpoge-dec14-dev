import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace v156845

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w479987 {k K : Type} [Field k] [Field K] [Algebra k K] (x : w877358 k K) : x.v121985 (0 : K) = 0 := by
  unfold w877358.v121985
  rw [ite_eq_left_of_eq_true _ _ (eq_true x.R.zero_mem)]
  unfold w877358.w600707
  have hs : {n : ℕ | ∃ h : (0 : K) ∈ x.R, (⟨0, h⟩ : x.R) ∈ (IsLocalRing.maximalIdeal x.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨x.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem w649155 (x : w877358 Ω F) {a : F} (ha : a ∈ x.R) : x.v494659 0 a := by
  right
  unfold w877358.v121985
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  exact Nat.cast_nonneg _

omit [Algebra L Ω] in
theorem w370767 {S : w753444 L} (M : w289150 Ω F S) (β : S.w931005) {ω : F} (hω : ω = 1 ∨ ω = -1) : ω ∈ M.v129527 β := by
  have w573381 : ∀ i, M.v i ω ≤ 1 := fun i => by rcases hω with rfl | rfl <;> simp
  have hR : ∀ x : w877358 Ω F, ω ∈ x.R := fun x => by
    rcases hω with rfl | rfl
    · exact x.R.one_mem
    · exact x.R.neg_mem _ x.R.one_mem
  exact ⟨fun x _ => w649155 x (hR x), w573381 _, w573381 _⟩

theorem w895927 {ω : F} (hω : ω = 1 ∨ ω = -1) : ω * ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem w114336 {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} (hM : w690427 b M) (β : S.w931005) :
    M.v β.1 (M.par β) = 1 := by
  have hle : M.v β.1 (M.par β) ≤ 1 := (hM.par β).1.2.1
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h0 : M.red β.1 (M.par β) = 0 := (hM.w156057 β.1 _ hle).mpr hlt
  have h1 := (hM.par β).2.1
  rw [h0, w479987] at h1
  exact absurd h1 zero_ne_one

theorem w573174 {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} (hM : w690427 b M) {β : S.w931005}
    (hβ : β ∈ S.v259673) : M.v β.1 (M.par (S.w224517 β)) < 1 := by
  obtain ⟨c, -, hc, hpc⟩ := (hM.par β).2.2 hβ
  have h := congrArg (M.v β.1) hpc
  rw [map_mul, w114336 hM β, one_mul, hM.ext] at h
  rw [h]
  exact hc

theorem w314426 (w : Valuation F ℝ≥0) {ω : F} (hω : ω = 1 ∨ ω = -1) : w ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem w598172 {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} (hM : w690427 b M) {β : S.w931005}
    (hβ : β ∈ S.v259673) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.v β.1 (M.par β + ω * M.par (S.w224517 β)) = 1 := by
  have hlt : M.v β.1 (ω * M.par (S.w224517 β)) < M.v β.1 (M.par β) := by
    rw [map_mul, w314426 _ hω, one_mul, w114336 hM β]
    exact w573174 hM hβ
  rw [Valuation.map_add_eq_of_lt_left _ hlt, w114336 hM β]

theorem w658348 {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} (hM : w690427 b M) {β : S.w931005}
    (hβ : β ∈ S.v259673) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.red β.1 (M.par β + ω * M.par (S.w224517 β)) = M.red β.1 (M.par β) := by
  have hlt : M.v β.1 (ω * M.par (S.w224517 β)) < 1 := by
    rw [map_mul, w314426 _ hω, one_mul]
    exact w573174 hM hβ
  rw [hM.w315292 β.1 _ _ (w114336 hM β).le hlt.le, (hM.w156057 β.1 _ hlt.le).mpr hlt, add_zero]

def both {S : w753444 L} (P : Finset S.w931005) : Finset S.w931005 := P ∪ P.image S.w224517

theorem w986675 {S : w753444 L} (P : Finset S.w931005) (β : S.w931005) : β ∈ both P ↔ β ∈ P ∨ S.w224517 β ∈ P := by
  unfold both
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun ⟨γ, hγ, h⟩ => ?_, fun h => ⟨S.w224517 β, h, S.w460929 β⟩⟩
  rw [← h, S.w460929]
  exact hγ

theorem w474164 {S : w753444 L} (β : S.w931005) : β ∈ S.v259673 ↔ S.w224517 β ≠ β := by
  unfold w753444.v259673
  rw [Set.Finite.mem_toFinset]
  rfl

theorem w774709 {S : w753444 L} {P : Finset S.w931005} (hP : P ⊆ S.v259673) {β : S.w931005} (h : β ∈ P ∨ S.w224517 β ∈ P) :
    β ∈ S.v259673 := by
  rcases h with h | h
  · exact hP h
  · have h' := (w474164 _).mp (hP h)
    rw [S.w460929] at h'
    exact (w474164 _).mpr fun e => h' e.symm

theorem w011686 {S : w753444 L} {P : Finset S.w931005} {β : S.w931005} :
    (S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P) ↔ (β ∈ P ∨ S.w224517 β ∈ P) := by
  rw [S.w460929, or_comm]

end v156845

open _root_.w439130.w893729.v024315.v156845 in
theorem w492600 : w132177 := by
  intro k w265582 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP ω hω q hq
  have hK := k.v508934 hB hM
  have w573381 : ∀ β, M.v β.1 (q β) = 1 := by
    intro β
    rw [hq]
    split_ifs with h
    · exact w598172 hM (w774709 hP h) hω
    · exact map_one _
  have w713276 : ∀ β, q β ≠ 0 := fun β h0 => by
    have := w573381 β
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have w721173 : ∀ β, M.v276258 Ω β (q β) = if β ∈ both P then 1 else 0 := by
    intro β
    by_cases h : β ∈ P ∨ S.w224517 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((w986675 P β).mpr h))]
      have h1 : M.v β.1 ((1 : Ω) • q β) = 1 := by rw [one_smul]; exact w573381 β
      rw [hK.w697669 β _ 1 h1, one_smul, hq, ite_eq_left_of_eq_true _ _ (eq_true h), w658348 hM (w774709 hP h) hω]
      exact (hM.par β).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((w986675 P β).mp h')), hq,
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      simpa using hK.w461952 β 1 one_ne_zero
  have w065186 : ∀ x : w877358 Ω F, x.v121985 (1 : F) = 0 := fun x => by
    simpa using k.w482450.w041664 Ω F x 1 one_ne_zero
  refine ⟨⟨w713276, fun β => ?_, fun i P₁ P₂ => by rw [w573381 ⟨i, P₁⟩, w573381 ⟨i, P₂⟩], ?_⟩, fun i => ?_⟩
  ·
    rw [hq, hq]
    by_cases h : β ∈ P ∨ S.w224517 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (w011686.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), S.w460929]
      have w190203 : M.par β + ω * M.par (S.w224517 β) ≠ 0 := by
        have := w713276 β
        rwa [hq, ite_eq_left_of_eq_true _ _ (eq_true h)] at this
      have he : M.par (S.w224517 β) + ω * M.par β = ω * (M.par β + ω * M.par (S.w224517 β)) := by
        rw [mul_add, ← mul_assoc, w895927 hω, one_mul, add_comm]
      rw [he, mul_div_assoc, div_self w190203, mul_one]
      exact w370767 M β hω
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (w011686.mp h')), ite_eq_right_of_eq_false _ _ (eq_false h),
        div_one]
      exact w370767 M β (Or.inl rfl)
  ·
    have hfin : ∀ β, {x : w877358 Ω F | x.v121985 (q β) ≠ 0}.Finite := fun β => by
      simpa using ((w265582.mul L Ω F t hB X b S M hM).1 (q β) (w713276 β)).1.fin
    refine (Set.Finite.biUnion (Finset.finite_toSet (both P)) fun β _ => hfin β).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨M.sp x, ?_, hx⟩
    by_contra h
    rw [hq, ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((w986675 P _).mpr h')), w065186] at hx
    exact hx rfl
  ·
    set D := w203214 M q i with hD
    have w758293 : ∀ P' : w877358 L (S.K i), D P' = 0 ∨ (D P' = -1 ∧ (⟨i, P'⟩ : S.w931005) ∈ both P) := by
      intro P'
      rw [hD]
      unfold w203214 v211053.v588356
      split_ifs with hf
      · rw [Finsupp.ofSupportFinite_coe, w721173 ⟨i, P'⟩]
        split_ifs with hm
        · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl (by simp)
      · exact Or.inl rfl
    have w795580 : w246623 M q i = ∑ P' ∈ D.support, D P' := rfl
    have hsum : ∑ P' ∈ D.support, D P' = ∑ P' ∈ D.support, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun P' hP' => ?_
      rcases w758293 P' with h | h
      · exact absurd h (Finsupp.mem_support_iff.mp hP')
      · exact h.1
    have hcard : D.support.card ≤ S.val i := by
      unfold w753444.val
      refine Finset.card_le_card_of_injOn (fun P' => (⟨i, P'⟩ : S.w931005)) ?_ ?_
      · intro P' hP'
        rcases w758293 P' with h | h
        · exact absurd h (Finsupp.mem_support_iff.mp hP')
        · rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨w774709 hP ((w986675 P _).mp h.2), rfl⟩
      · intro P₁ _ P₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [w795580, hsum, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff]
    exact_mod_cast hcard

end w439130.w893729.v024315
