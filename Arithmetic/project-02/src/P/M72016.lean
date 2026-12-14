import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w034125

variable {L : Type} [Field L] {β : ℕ+ → Set L}

theorem v150396 (hβ : w862952 β) {x : L} {A B : ℕ+} (hx : x ∈ β A) (h : A ∣ B) :
    x ∈ β B := by
  obtain ⟨c, rfl⟩ := h
  exact hβ.mono A c hx

theorem v643380 (hβ : w862952 β) : (0 : L) ∈ β 1 := by
  rcases hβ.total 0 with h | h
  · exact h
  · simpa using h

theorem v841465 (hβ : w862952 β) : (1 : L) ∈ β 1 := by
  rcases hβ.total 1 with h | h
  · exact h
  · simpa using h

theorem v918222 (hβ : w862952 β) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → L)
    (K : ℕ+) (hf : ∀ i ∈ s, f i ∈ β K) : ∑ i ∈ s, f i ∈ β ((2 * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using v643380 hβ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact hβ.add K _ (f a) (hf a (Finset.mem_insert_self a s)) (∑ i ∈ s, f i)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem v027533 (hβ : w862952 β) {x : L} {K : ℕ+} (hx : x ∈ β K) :
    ∀ m : ℕ, x ^ m ∈ β (K ^ m)
  | 0 => by simpa using v841465 hβ
  | m + 1 => by
    rw [pow_succ, pow_succ]
    exact hβ.mul _ _ _ (v027533 hβ hx m) _ hx

theorem v305056 (hβ : w862952 β) {ι : Type*} [DecidableEq ι] (e : ι → L) (s : Finset ι)
    (hs : s.Nonempty) (h0 : ∀ i ∈ s, e i ≠ 0) :
    ∃ l ∈ s, ∀ l' ∈ s, e l' / e l ∈ β 1 := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    have w284325 : e a ≠ 0 := h0 a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | w713276
    · refine ⟨a, Finset.mem_insert_self a _, fun l' hl' => ?_⟩
      rcases Finset.mem_insert.1 hl' with rfl | h
      · rw [div_self w284325]; exact v841465 hβ
      · simp at h
    · obtain ⟨l, hl, hmax⟩ := ih w713276 (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have w298783 : e l ≠ 0 := h0 l (Finset.mem_insert_of_mem hl)
      rcases hβ.total (e a / e l) with h | h
      · refine ⟨l, Finset.mem_insert_of_mem hl, fun l' hl' => ?_⟩
        rcases Finset.mem_insert.1 hl' with rfl | h'
        · exact h
        · exact hmax l' h'
      · rw [inv_div] at h
        refine ⟨a, Finset.mem_insert_self a s, fun l' hl' => ?_⟩
        rcases Finset.mem_insert.1 hl' with rfl | h'
        · rw [div_self w284325]; exact v841465 hβ
        · have hm := hβ.mul 1 1 _ (hmax l' h') _ h
          rw [mul_one] at hm
          have hq : e l' / e l * (e l / e a) = e l' / e a := by
            field_simp
          rwa [hq] at hm

end w034125

theorem w034125 : w888008 := by
  intro _ n m N
  refine ⟨(2 * (N * N)) ^ n * ((2 * (N * 1)) ^ n) ^ m, ?_⟩
  intro L _ β e hβ
  classical
  constructor
  · intro γ hγ
    have h := w034125.v918222 hβ Finset.univ (fun l => γ l * e l) (N * N)
      (fun l _ => hβ.mul _ _ _ (hγ l).1 _ (hγ l).2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact w034125.v150396 hβ h (dvd_mul_of_dvd_right (dvd_mul_right _ _) N)
  · intro he
    have w713276 : (Finset.univ.filter fun l => e l ≠ 0).Nonempty := by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 he
      exact ⟨l, by simpa using hl⟩
    obtain ⟨l, hl, hmax⟩ := w034125.v305056 hβ e _ w713276
      (fun i hi => (Finset.mem_filter.1 hi).2)
    have w298783 : e l ≠ 0 := (Finset.mem_filter.1 hl).2
    refine ⟨l, w298783, fun γ w hγ hw => ?_⟩
    have hq : ∀ l', e l' / e l ∈ β 1 := by
      intro l'
      by_cases h : e l' = 0
      · rw [h, zero_div]; exact w034125.v643380 hβ
      · exact hmax l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hs := w034125.v918222 hβ Finset.univ (fun l' => γ l' * (e l' / e l)) (N * 1)
      (fun l' _ => hβ.mul _ _ _ (hγ l') _ (hq l'))
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have heq : (∑ l', γ l' * e l') / e l = ∑ l', γ l' * (e l' / e l) := by
      rw [Finset.sum_div]
      simp only [mul_div_assoc]
    rw [heq]
    have hw' := hβ.mul _ _ w hw _ (w034125.v027533 hβ hs m)
    exact w034125.v150396 hβ hw' (mul_dvd_mul_left N (dvd_mul_left _ _))

end w439130.w285463.v861911
