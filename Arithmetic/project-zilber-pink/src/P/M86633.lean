module
public import P.M12741
public import P.M44058

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w265864
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] (g : w234091 p m)

abbrev w284285 : w943200 p m := .span _ {w080701.v099498 g 0, w080701.v099498 g 1}
theorem w493156 : (w284285 g).FG := by rw [w284285, w623541]; exact w656289 g _
theorem w548733 : IsCompl (w284285 g) (w278090 g 2) := by
  rw [w284285, w623541]; convert w483624 g 2 using 2; ext i; fin_cases i <;> rfl
theorem w071025 : w339841 (w284285 g) ⊥ = 2 * m + 2 := by
  rw [w284285, w623541, w832138 (by simp [Fin.forall_fin_two])]; simp; ring
omit [Fact p.Prime] in
theorem w041032 (s : ZMod (p ^ (m + 1))) :
    (.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1} : w943200 p m) ≤ w284285 g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 <| add_mem (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
omit [Fact p.Prime] in
theorem w043303 (s) : w788448 g s ≤ w284285 g := by
  refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).1 (w041032 g s)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
theorem w836282 (s) : (w788448 g s).FG := let ⟨g', _, _, e⟩ := w849368 g s; e ▸ w656289 g' _
theorem w621512 (s) : w339841 (w788448 g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := w849368 g s
  rw [e, w832138 (by simp [Fin.forall_fin_two])]; simp; ring
theorem w080881 (s : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1}) (hyp g 0) := by
  obtain ⟨g', zero, off, -⟩ := w849368 g s
  have e : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => off l hl)
  rw [← zero, ← e]; exact w546812 g' 0
omit [Fact p.Prime] in
theorem w641854 : w278090 g 2 ≤ hyp g 0 :=
  Submodule.span_mono <| Set.image_mono fun l (hl : 2 ≤ l) =>
    Set.mem_compl_singleton_iff.2 (by omega)
theorem w725791 : Codisjoint (hyp g 0) (w284285 g) :=
  (Codisjoint.mono_right (w641854 g) (w548733 g).codisjoint).symm
theorem w025503 : hyp g 0 ⊓ w284285 g = .span _ {w080701.v099498 g 1} := by
  have le : (.span _ {w080701.v099498 g 1} : w943200 p m) ≤ hyp g 0 :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨1, one_ne_zero, rfl⟩)
  rw [w284285, Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    (w546812 g 0).inf_eq_bot, sup_bot_eq]

variable {M : w322504.{0} (w702044 p)} {κ : ℝ} {ζ : w943200 p m → M.F} (h : w199202 m κ ζ)
include h
theorem w578028 (s) : w225675 (ζ (w284285 g) ⊞₂ ζ (w788448 g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [w909958, h.w802354 (w493156 g), h.w802354 (w836282 g s), h.w361286 _ _ (w493156 g)
    (w836282 g s), inf_eq_right.2 (w043303 g s), w071025, w621512]; ring
theorem w022235 : ζ (.span _ {w080701.v099498 g 1}) = ζ (hyp g 0) ⊞₂ ζ (w284285 g) := by
  rw [h.w480590 (.inr (w995239 g 0)) (.inl (w493156 g)) (w725791 g),
    w025503]
theorem w718797 : w560912.w880964 (ζ (w284285 g)) (ζ (w278090 g 2)) :=
  h.w224517 (.inl (w493156 g)) (.inr (w810339 g 2)) (w548733 g)
theorem w905175 (s : ZMod (p ^ (m + 1))) :
    w560912.w880964 (ζ (.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1})) (ζ (hyp g 0)) :=
  h.w224517 (.inl (Submodule.fg_span_singleton _)) (.inr (w995239 g 0)) (w080881 g s)
theorem w109709 {N : w943200 p m} (le : N ≤ w284285 g) :
    w560912.w746031 (ζ (w284285 g)) (ζ (w278090 g 2)) (ζ N) :=
  h.w943628 (w493156 g) (w810339 g 2) (w548733 g) (.inl (w938530 (w493156 g) le))
    (.inl le)
theorem w017571 : w560912.w746031 (ζ (w284285 g)) (ζ (w278090 g 2)) (ζ (hyp g 0)) :=
  h.w071880 (w493156 g) (w810339 g 2) (w548733 g) (.inr (w995239 g 0))
    (.inr (w641854 g))
theorem w630698 :
    w225675 (v090231 p (w592841 p) (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1))
      (ζ (.span _ {w080701.v099498 g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [w022235 g h, ← w578028 g h 1]
  refine pow_le_pow_left₀ (w603083 _) (w431690 (w718797 g h)
    (w109709 g h (Submodule.span_mono (by simp))) (w109709 g h (w043303 g 1))
    (w017571 g h) ?_) 2
  simpa using w905175 g h 0
theorem w587979 :
    w225675 (v090231 p (w592841 p) (w741632 (ζ (w788448 g 0)) (ζ (.span _ {w080701.v099498 g 0 + w080701.v099498 g 1}))
      (ζ (.span _ {w080701.v099498 g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [w022235 g h, ← w578028 g h 0]
  refine pow_le_pow_left₀ (w603083 _) (w617113 (w718797 g h)
    (w109709 g h (w043303 g 0)) (w109709 g h ?_) (w017571 g h) ?_) 2
  · simpa using w041032 g 1
  · simpa using w905175 g h 1
end w357961.w560388.w265864
