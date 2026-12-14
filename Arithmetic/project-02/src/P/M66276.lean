import P.M84505

namespace w439130.v240138.w692647
open Module

namespace w533309
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : ValuationSubring K)

theorem v255836 {n : ℕ} (l : Dual K V) (l' : Fin n → Dual K V) (hi : LinearIndependent K l')
    (h : ∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) :
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i := by
  have hl : l ∈ Submodule.span K (Set.range l') := mem_span_of_iInf_ker_le_ker fun v w573381 => by
    rcases h v with e | ⟨i, e⟩
    · exact e
    · have z : l' i v = 0 := (Submodule.mem_iInf _).1 w573381 i
      simpa [z] using e
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hl
  refine ⟨a, fun j => ?_, rfl⟩
  have w887069 : l' j ∉ Submodule.span K (Set.range fun i : {i // i ≠ j} => l' i) := by
    refine fun e => hi.notMem_span_image (s := {i | i ≠ j}) (x := j) (by simp) ?_
    rwa [Set.image_eq_range]
  obtain ⟨v, w573381, hj⟩ := SetLike.not_le_iff_exists.1 fun e => w887069 (mem_span_of_iInf_ker_le_ker e)
  have z : ∀ i ≠ j, l' i v = 0 := fun i hi => (Submodule.mem_iInf _).1 w573381 ⟨i, hi⟩
  have hj' : l' j v ≠ 0 := hj
  have e : (∑ i, a i • l' i) v = a j * l' j v := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single j (fun i _ hi => by simp [z i hi]) (by simp)]
    simp
  have b : W.valuation (a j * l' j v) ≤ W.valuation (l' j v) := by
    rw [← e]
    rcases h v with e' | ⟨i, e'⟩
    · simp [e']
    · by_cases hij : i = j
      · exact hij ▸ e'
      · exact e'.trans (by simp [z i hij])
  rw [map_mul] at b
  rw [← W.valuation_le_one_iff]
  exact (mul_le_iff_le_one_left (zero_lt_iff.2 ((map_ne_zero _).2 hj'))).1 b

theorem all (n : ℕ) (l : Dual K V) : ∀ l' : Fin n → Dual K V,
    (∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) →
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i := by
  induction n with
  | zero => exact fun l' => v255836 W l l' linearIndependent_empty_type
  | succ n ih =>
    intro l' h
    by_cases hi : LinearIndependent K l'
    · exact v255836 W l l' hi h
    obtain ⟨c, hc, i₀, h₀⟩ := Fintype.not_linearIndependent_iff.1 hi
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => W.valuation (c i)
    have pos : 0 < W.valuation (c j) := (zero_lt_iff.2 ((map_ne_zero _).2 h₀)).trans_le (hj i₀)
    obtain ⟨a, ha, e⟩ := ih (fun i => l' (j.succAbove i)) fun v => by
      by_contra hn
      push Not at hn
      obtain ⟨v0, lt⟩ := hn
      have p : 0 < W.valuation (l v) := zero_lt_iff.2 ((map_ne_zero _).2 v0)
      obtain ⟨i, e⟩ := (h v).resolve_left v0
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
      · have s := LinearMap.congr_fun hc v
        rw [LinearMap.sum_apply, Fin.sum_univ_succAbove _ i, LinearMap.zero_apply, add_eq_zero_iff_eq_neg] at s
        have t := congrArg W.valuation s
        rw [Valuation.map_neg, LinearMap.smul_apply, smul_eq_mul, map_mul] at t
        refine (mul_le_mul_right e (W.valuation (c i))).not_gt (t ▸ W.valuation.map_sum_lt (mul_pos pos p).ne' ?_)
        intro b _
        rw [LinearMap.smul_apply, smul_eq_mul, map_mul]
        exact (mul_le_mul_left (hj _) _).trans_lt (mul_lt_mul_of_pos_left (lt b) pos)
      · exact e.not_gt (lt i')
    refine ⟨Fin.insertNth (α := fun _ => K) j 0 a, fun i => ?_, ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
      · simp
      · simpa using ha i'
    · rw [Fin.sum_univ_succAbove _ j, e]
      simp

end w533309

theorem w250340 (_h : w479136) : w692647.v651840 := fun _ _ _ _ _ W n l l' => w533309.all W n l l'

end w439130.v240138.w692647
