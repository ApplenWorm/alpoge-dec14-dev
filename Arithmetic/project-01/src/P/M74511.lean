import P.M43977
import P.M81997
import P.M31236
set_option autoImplicit false

open Set w740347.w196953.J

namespace w803620.w734342

theorem w912079 (w769232 : w803620.w762566) (ch : w803620.w831040) : w803620.w390360 := by
  intro F K _ _ _ _ fg κ _ _ y D w357546 m m0 a a0 n g hg
  obtain ⟨Z₀, w512847⟩ := id fg
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := w981769.v130188 (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × (Fin l → ℤ))
    (fun O _ _ _ s => w185610.w804227 O s) (fun u => w151962 (Option.elim · 1 u.2.1) a 1 u.2.1 u.2.2.1 u.2.2.2 ∧ w707046 D u.2.2.1 ≠ 0)
    (fun u => range u.2.1 ∪ range fun j => g j / w553964 D u.2.1 u.2.2.1 ^ m) (fun _ => (finite_range _).union (finite_range _)) (fun O o => by
      obtain ⟨v, w573381, k⟩ := w981769.w814347 O (w707046 D) g fun j => w769232 F K fg κ y D w357546 m m0 _ (w106561.1 (hg j)) O o
      obtain ⟨l, e, h, δ, c, w228463, w271445, q⟩ := ch F K fg κ y D w357546 O o a a0 v w573381
      exact ⟨⟨l, e, h, δ⟩, ⟨c, w271445⟩, union_subset (range_subset_iff.2 w228463) (range_subset_iff.2 (k _ q))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 w694113 using fun i => w981769.v758983 (hL i) (u i).2.1
  choose δ hδ using fun i => w694113 i (u i).2.2.2
  refine ⟨M, x, (insert_subset_insert subset_union_left).trans h1, top_le_iff.1 (w512847.ge.trans (IntermediateField.adjoin.mono _ _ _
    ((subset_union_right.trans (subset_insert _ _)).trans h1))), b, L, X, e, fun i => (u i).2.2.1, δ, fun i => ?_, h3⟩
  obtain ⟨⟨c, w271445⟩, x0, t⟩ := h2 i
  refine ⟨⟨⟨x0, fun j => ?_⟩, ⟨mul_one (X i) ▸ t 1 (.inl rfl), fun j => t _ (insert_subset_insert subset_union_left (e1 i j))⟩,
    c.mon.1.trans (hδ i), fun r => ?_⟩, w271445, fun j => ?_⟩
  · rcases e1 i j with z | ⟨r, z⟩
    · exact z ▸ one_ne_zero
    · exact z ▸ c.ne.2 r
  · obtain ⟨A, hA⟩ := c.mon.2 r
    exact (w694113 i A).imp fun _ z => hA.trans z
  · rw [mul_div_assoc, w553964, e2]
    exact t _ (.inr (.inr ⟨j, rfl⟩))

end w803620.w734342
