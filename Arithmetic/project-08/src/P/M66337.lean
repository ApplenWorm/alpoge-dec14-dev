module
public import Mathlib

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w359544

variable {σ : Type} {w : σ → ℝ}

theorem w654992 (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) (v : σ) : (a v : ℝ) * w v ≤ Finsupp.weight w a := by
  by_cases w573381 : v ∈ a.support
  · rw [Finsupp.weight_apply, Finsupp.sum]
    simpa only [nsmul_eq_mul] using
      Finset.single_le_sum (f := fun u => a u • w u) (fun u _ => nsmul_nonneg (hw u).le _) w573381
  · rw [Finsupp.notMem_support_iff.mp w573381, Nat.cast_zero, zero_mul, Finsupp.weight_apply]
    exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

theorem v508280 (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

theorem v598742 [Finite σ] (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈T / w v⌉₊ : σ →₀ ℕ)).subset fun a ha v => ?_
  have h : (a v : ℝ) ≤ T / w v := (le_div_iff₀ (hw v)).mpr ((w654992 hw a v).trans ha)
  have : (a v : ℝ) ≤ (⌈T / w v⌉₊ : ℕ) := h.trans (Nat.le_ceil _)
  simpa using this

variable (w) in
def w715738 (s : Finset σ) (P : ℝ → Prop) : Set (σ →₀ ℕ) := {a | a.support ⊆ s ∧ P (Finsupp.weight w a)}

theorem w181858 [Finite σ] (hw : ∀ v, 0 < w v) (s : Finset σ) {P : ℝ → Prop} {T : ℝ} (hP : ∀ x, P x → x ≤ T) :
    (w715738 w s P).Finite :=
  (v598742 hw T).subset fun _ ha => hP _ ha.2

theorem w412669 [Fintype σ] (P : ℝ → Prop) : w715738 w Finset.univ P = {a | P (Finsupp.weight w a)} := by
  ext a; simp [w715738]

theorem w336655 {P : ℝ → Prop} (h : P 0) : w715738 w ∅ P = {0} := by
  ext a
  constructor
  · intro ha
    simpa using ha.1
  · rintro rfl
    exact ⟨by simp, by simpa using h⟩

theorem w204040 [DecidableEq σ] (s : Finset σ) (v : σ) (P : ℝ → Prop) :
    w715738 w (insert v s) P = w715738 w s P ∪ (· + Finsupp.single v 1) '' w715738 w (insert v s) fun x => P (x + w v) := by
  have hwt : ∀ b : σ →₀ ℕ, Finsupp.weight w (b + Finsupp.single v 1) = Finsupp.weight w b + w v := fun b => by
    rw [map_add, Finsupp.weight_single, one_smul]
  ext a
  constructor
  · rintro ⟨hs, hP⟩
    by_cases w573381 : a v = 0
    · refine Or.inl ⟨fun u hu => (Finset.mem_insert.mp (hs hu)).resolve_left ?_, hP⟩
      rintro rfl
      exact Finsupp.mem_support_iff.mp hu w573381
    · have e := Finsupp.sub_add_single_one_cancel w573381
      refine Or.inr ⟨a - Finsupp.single v 1, ⟨Finsupp.support_tsub.trans hs, ?_⟩, e⟩
      show P _
      rwa [← hwt, e]
  · rintro (⟨hs, hP⟩ | ⟨b, ⟨hs, hP⟩, rfl⟩)
    · exact ⟨hs.trans (Finset.subset_insert _ _), hP⟩
    · refine ⟨Finsupp.support_add.trans (Finset.union_subset hs ?_), by rw [hwt]; exact hP⟩
      exact Finsupp.support_single_subset.trans (by simp)

theorem w498864 [Finite σ] [DecidableEq σ] (hw : ∀ v, 0 < w v) {s : Finset σ} {v : σ} (w573381 : v ∉ s)
    {P : ℝ → Prop} {T : ℝ} (hP : ∀ x, P x → x ≤ T) :
    (w715738 w (insert v s) P).ncard = (w715738 w s P).ncard + (w715738 w (insert v s) fun x => P (x + w v)).ncard := by
  have h₂ : (w715738 w (insert v s) fun x => P (x + w v)).Finite :=
    w181858 hw _ (T := T - w v) fun x hx => le_sub_iff_add_le.mpr (hP _ hx)
  rw [w204040 s v P, Set.ncard_union_eq _ (w181858 hw s hP) (h₂.image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]
  rw [Set.disjoint_left]
  rintro _ ha ⟨b, -, rfl⟩
  exact w573381 (ha.1 (by simp))

theorem w123433 {c : ℝ} (hc : 0 < c) {Q : ℝ → Prop} (h : ∀ T, (0 ≤ T - c → Q (T - c)) → Q T) (T : ℝ) :
    Q T := by
  have key : ∀ m : ℕ, ∀ T : ℝ, T < m * c → Q T := by
    intro m
    induction m with
    | zero => exact fun T hT => h T fun h0 => absurd hT (by rw [Nat.cast_zero, zero_mul]; linarith)
    | succ m ih => exact fun T hT => h T fun _ => ih _ (by rw [Nat.cast_succ] at hT; linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (T / c)
  exact key m T ((div_lt_iff₀ hc).mp hm)

variable [Finite σ]

theorem w206758 (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 < T →
    T ^ s.card ≤ (s.card.factorial * ∏ v ∈ s, w v) * (w715738 w s (· < T)).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [w336655 (w := w) (P := (· < T)) hT]
  | insert v s w573381 ih =>
    have w961853 := hw v
    have hP : 0 < ∏ u ∈ s, w u := Finset.prod_pos fun u _ => hw u
    rw [Finset.card_insert_of_notMem w573381, Finset.prod_insert w573381, Nat.factorial_succ]
    refine w123433 w961853 fun T hrec hT => ?_
    rw [w498864 hw w573381 (T := T) fun _ hx => hx.le]
    simp only [← lt_sub_iff_add_lt]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : T ^ (s.card + 1) - (s.card + 1) * w v * T ^ s.card ≤
        (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) * (w715738 w (insert v s) (· < T - w v)).ncard := by
      rcases lt_or_ge 0 (T - w v) with h | h
      · refine le_trans ?_ (hrec h.le h)
        have := pow_add_mul_le_add_pow hT.le (b := -w v) (by linarith) (s.card + 1)
        rw [← sub_eq_add_neg, Nat.add_sub_cancel, Nat.cast_succ] at this
        linarith
      · refine le_trans ?_ (by positivity)
        have : T ≤ (s.card + 1) * w v := by nlinarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)]
        rw [pow_succ', sub_nonpos]
        exact mul_le_mul_of_nonneg_right this (by positivity)
    push_cast at h₂ ⊢
    linarith

theorem w097610 (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (w715738 w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [w336655 (w := w) (P := (· ≤ T)) hT]
  | insert v s w573381 ih =>
    have w961853 := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem w573381, Finset.prod_insert w573381, Finset.sum_insert w573381, Nat.factorial_succ]
    refine w123433 w961853 fun T hrec hT => ?_
    rw [w498864 hw w573381 (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (w715738 w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : w715738 w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((v508280 hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith

end w357961.w560388.w846893.w359544
