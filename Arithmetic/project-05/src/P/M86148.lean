module
public import P.M79652
public import P.M62924
public import P.M55956

@[expose] public section

namespace w439130.v875870

theorem w816490 : w117311 := by
  intro hL k _ _ V D l hl F _ _ _ P hP
  obtain ⟨U, f, s, t, hxU, hf, -, hb⟩ := hl P.pt
  obtain ⟨N, hN⟩ := w117311.w456585 fun j => P.v080867 (t j)
  obtain ⟨N', hN'⟩ := hb N
  have hD : w667230.w784698 P.pt (D.eqn P.pt) := not_not.1 hP
  have hu : w667230.w784698 P.pt f := by
    simpa [div_mul_cancel₀ _ (D.w707000 P.pt)] using (hf P.pt hxU).mul hD
  have w573381 : P.v080867 f ≠ 0 := P.w603097.2 hu
  have w681756 : ((N' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N'.ne_zero
  refine (((hL F).2.2.1 _ w573381).1.union ((hL F).2.2.1 _ w681756).1).subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  have hB : w.bound N' = 1 := by simp [w877358.bound, hc.2]
  have h := hN' F P w hxU hP fun j => hN w j
  rw [hB, Real.log_one, hc.1, Real.log_one, add_zero] at h
  exact hw (abs_nonpos_iff.1 h)

end w439130.v875870
