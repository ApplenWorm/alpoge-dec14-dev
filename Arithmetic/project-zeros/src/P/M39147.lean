module
public import P.M18644
public import P.M92575
public import P.M18057
public import P.M12198
public import P.M00706
public import P.M76533

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w047857.w707106

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w103036 (v : w617383 p m) : v642264 v (m + 1) = v657442 v := by
  unfold v642264
  simp

theorem w232462 (v : w617383 p m) : v642264 v 0 = ⊥ := by
  unfold v642264
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

theorem w184679 (l : ℕ) : v265048 (1 : w234091 p m) (v657442 (v663444 l : w617383 p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold v930599
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [w981806, w103036]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, w981806, w103036]
    · simp [h, w232462]

theorem w979758 (l : ℕ) : v265048 (1 : w234091 p m) (hyp 1 l) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then 0 else m + 1, fun i => by dsimp only; split_ifs <;> omega,
    Or.inr ?_⟩
  unfold v930599 w278090 hyp
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have w425870 : i ≠ l := hi
    rcases lt_or_gt_of_ne w425870 with h | h
    · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨i, by omega⟩ ?_)
      simp [w425870, w981806, w103036, Submodule.mem_span_singleton_self]
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, Set.mem_Ici.2 h, rfl⟩)
  · refine sup_le (iSup_le fun i => ?_) (Submodule.span_mono (Set.image_mono fun i hi => ?_))
    · by_cases h : (i : ℕ) = l
      · simp [h, w232462]
      · simp only [h, if_false, w981806, w103036]
        exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨i, h, w981806 i⟩)
    · simp only [Set.mem_Ici] at hi
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega

theorem w632962 (k : ℕ →₀ ℤ) : (X.v945348 k).w807418 = X.C.w499190 (-((X.w486091 k).mem.toLp (w357961.w560388.v957874 k))) := rfl

theorem w961445 (l n : ℕ) :
    (X.v945348 (Finsupp.single l (n : ℤ))).w807418 = (n : ℝ≥0) • X.ζ (hyp 1 l) := by
  have w745081 : w357961.w560388.v957874 (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • w357961.w560388.v957874 (Finsupp.single l 1) := by
    funext x
    unfold w357961.w560388.v957874
    simp [Finsupp.sum_single_index]
  rw [w632962, MemLp.toLp_congr _ ((X.w486091 (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun w745081 x),
    MemLp.toLp_const_smul _ (X.w486091 (Finsupp.single l 1)).mem, ← smul_neg, X.C.w308769, ← w632962,
    show X.v945348 (Finsupp.single l 1) = X.w110838 l from rfl, X.w198644]

theorem w230526 (s : Finset ℕ) (c : ℕ → ℝ≥0) (N : ℕ → w943200 p m) (hN : ∀ l, v265048 (1 : w234091 p m) (N l)) :
    Cone (X.ζ '' {N | v265048 (1 : w234091 p m) N}) (w381257 s fun l => c l • X.ζ (N l)) := by
  unfold w381257
  induction s.toList with
  | nil => exact Cone.zero
  | cons l L ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Cone.box (Cone.smul _ (Cone.gen ⟨N l, hN l, rfl⟩)) ih

theorem w332974 (k : ℕ →₀ ℤ) : Cone (X.ζ '' {N | v265048 (1 : w234091 p m) N}) (X.v945348 k).up := by
  induction k using Finsupp.induction with
  | zero =>
    rw [w702770.w066176 X (k := 0) (fun l => le_refl _)]
    exact w230526 X _ _ _ fun l => w184679 l
  | single_add a b f _ _ ih =>
    rw [w702770.w472317]
    refine Cone.box ?_ ih
    rcases le_or_gt 0 b with hb | hb
    · rw [w702770.w066176 X (k := Finsupp.single a b) fun l => by
        by_cases h : a = l <;> simp [Finsupp.single_apply, h, hb]]
      exact w230526 X _ _ _ fun l => w184679 l
    · have hs : Finsupp.single a b = -Finsupp.single a (((-b).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega), Finsupp.single_neg, neg_neg]
      rw [hs, X.w439379]
      show Cone _ (X.v945348 (Finsupp.single a (((-b).toNat : ℕ) : ℤ))).w807418
      rw [w961445]
      exact Cone.smul _ (Cone.gen ⟨hyp 1 a, w979758 a, rfl⟩)

def w876565 (k : ℕ →₀ ℤ) : Lp ℝ 2 X.C.ν := (X.w486091 k).mem.toLp (w357961.w560388.v957874 k)

theorem w411955 (k k' : ℕ →₀ ℤ) : w357961.w560388.v957874 (k + k') = w357961.w560388.v957874 k + w357961.w560388.v957874 k' := by
  funext x
  unfold w357961.w560388.v957874
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem w533240 (k k' : ℕ →₀ ℤ) : w876565 X (k + k') = w876565 X k + w876565 X k' := by
  unfold w876565
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (w411955 k k') x)

theorem w459901 (a : ℕ) (b : ℤ) : w876565 X (Finsupp.single a b) = (b : ℝ) • w876565 X (Finsupp.single a 1) := by
  have w745081 : w357961.w560388.v957874 (Finsupp.single a b) = (b : ℝ) • w357961.w560388.v957874 (Finsupp.single a 1) := by
    funext x
    unfold w357961.w560388.v957874
    simp [Finsupp.sum_single_index]
  unfold w876565
  rw [MemLp.toLp_congr _ ((X.w486091 (Finsupp.single a 1)).mem.const_smul (b : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun w745081 x), MemLp.toLp_const_smul]

theorem w801080 {a l : ℕ} (w789970 : a ≠ l) : v657442 (v663444 a : w617383 p m) ⊓ v657442 (v663444 l) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have h := congrArg (fun v : w617383 p m => v a) hd
  simp [Finsupp.single_apply, Ne.symm w789970] at h
  simp [← h]

theorem w824824 (l : ℕ) : 0 < w339841 (v657442 (v663444 l : w617383 p m)) ⊥ := by
  rw [← w103036, w573973 (w616397 (l := l) (by simp)) le_rfl]
  positivity

theorem w019784 (a l : ℕ) :
    inner ℝ (w876565 X (Finsupp.single a 1)) (w876565 X (Finsupp.single l 1)) =
      κ * w339841 (v657442 (v663444 a : w617383 p m) ⊓ v657442 (v663444 l)) ⊥ := by
  rw [← X.C.w744208]
  show w530770 (X.w110838 a).up (X.w110838 l).up = _
  rw [X.w778701, X.w778701]
  exact X.w727006.w361286 _ _ (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _)

theorem w717331 (k : ℕ →₀ ℤ) (l : ℕ) :
    inner ℝ (w876565 X k) (w876565 X (Finsupp.single l 1)) = (k l : ℝ) * (κ * w339841 (v657442 (v663444 l : w617383 p m)) ⊥) := by
  induction k using Finsupp.induction with
  | zero =>
    have h0 : w876565 X 0 = 0 := by
      have h := w533240 X 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    simp [h0]
  | single_add a b f _ _ ih =>
    rw [w533240, inner_add_left, w459901, real_inner_smul_left, w019784, ih]
    by_cases w789970 : a = l
    · subst w789970
      simp only [inf_idem, Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    · rw [w801080 w789970, Finsupp.add_apply, Finsupp.single_apply, if_neg w789970]
      have hr : w339841 (⊥ : w943200 p m) ⊥ = 0 := by
        unfold w339841
        simp
      rw [hr]
      push_cast
      ring

theorem w345092 (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.v945348 k).up.v008408 {a} = 0 := by
  have hN : v645707 (X.v945348 k).up := X.w727006.normal 1 _ (w332974 X k)
  have w713276 : (w225675 (X.v945348 k).up ^ 2).toNNReal ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ : ∃ l, k l ≠ 0 := by
      by_contra w264725
      push_neg at w264725
      exact hk (Finsupp.ext w264725)
    have h1 : w225675 (X.v945348 k).up ^ 2 = 0 := le_antisymm (Real.toNNReal_eq_zero.1 h0) (sq_nonneg _)
    have hF : w876565 X k = 0 := by
      have h2 : inner ℝ (w876565 X k) (w876565 X k) = 0 := by
        rw [← X.C.w744208]
        show w530770 (X.v945348 k).up (X.v945348 k).up = 0
        rw [w206583, h1]
      exact inner_self_eq_zero.1 h2
    have h3 := w717331 X k l
    rw [hF, inner_zero_left] at h3
    have hr := w824824 (p := p) (m := m) l
    have w794563 : (k l : ℝ) ≠ 0 := by exact_mod_cast hl
    exact mul_ne_zero w794563 (by positivity) h3.symm
  rw [show (X.v945348 k).up.v008408 = _ from hN]
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 w713276 Real.volume_singleton

end w920300.w047857.w707106
