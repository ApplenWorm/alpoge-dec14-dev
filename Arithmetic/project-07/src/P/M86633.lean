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

theorem w493156 : (w284285 g).FG := by
  rw [w284285, w623541]
  exact w656289 g _
theorem w548733 : IsCompl (w284285 g) (w278090 g 2) := by
  convert w483624 g 2 using 1
  rw [w284285, w623541]
  exact congrArg (v930599 g) (funext fun l => by fin_cases l <;> rfl)
theorem w071025 : w339841 (w284285 g) ⊥ = 2 * m + 2 := by
  rw [w284285, w623541, w832138 (Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
omit [Fact p.Prime] in
theorem w041032 (s : ZMod (p ^ (m + 1))) : (.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1} : w943200 p m) ≤ w284285 g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
omit [Fact p.Prime] in
theorem w043303 (s) : w788448 g s ≤ w284285 g :=
  Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
    (Submodule.mem_span_pair.2 ⟨0, p, by rw [zero_smul, zero_add]⟩))
theorem w836282 (s) : (w788448 g s).FG := w938530 (w493156 g) (w043303 g s)
theorem w621512 (s) : w339841 (w788448 g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := w849368 g s
  rw [e, w832138 (Fin.forall_fin_two.2 ⟨le_rfl, Nat.le_succ m⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
theorem w080881 (s : ZMod (p ^ (m + 1))) : IsCompl (.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1}) (hyp g 0) := by
  obtain ⟨g', e₀, e, -⟩ := w849368 g s
  have w118672 : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => e l hl)
  exact e₀ ▸ w118672 ▸ w546812 g' 0
omit [Fact p.Prime] in
theorem w641854 : w278090 g 2 ≤ hyp g 0 :=
  Submodule.span_mono (Set.image_mono fun l (hl : 2 ≤ l) => show l ≠ 0 by omega)
theorem w725791 : Codisjoint (hyp g 0) (w284285 g) :=
  (w546812 g 0).symm.codisjoint.mono_right (Submodule.span_mono (by simp))
theorem w025503 : hyp g 0 ⊓ w284285 g = .span _ {w080701.v099498 g 1} := by
  have le : (.span _ {w080701.v099498 g 1} : w943200 p m) ≤ hyp g 0 := Submodule.span_mono (by rintro _ rfl; exact ⟨1, by simp, rfl⟩)
  rw [w284285, Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _ le, (w546812 g 0).inf_eq_bot,
    sup_bot_eq]

variable {M : w322504.{0} (w702044 p)} {κ : ℝ} {ζ : w943200 p m → M.F} (h : w199202 m κ ζ)
include h

theorem w578028 (s) : w225675 (ζ (w284285 g) ⊞₂ ζ (w788448 g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [w909958, h.w802354 (w493156 g), h.w802354 (w836282 g s), h.w361286 _ _ (w493156 g) (w836282 g s),
    inf_eq_right.2 (w043303 g s), w071025, w621512]
  ring
theorem w022235 : ζ (.span _ {w080701.v099498 g 1}) = ζ (hyp g 0) ⊞₂ ζ (w284285 g) := by
  rw [h.w480590 (.inr (w995239 g 0)) (.inl (w493156 g)) (w725791 g), w025503]
theorem w718797 : w560912.w880964 (ζ (w284285 g)) (ζ (w278090 g 2)) :=
  h.w224517 (.inl (w493156 g)) (.inr (w810339 g 2)) (w548733 g)
theorem w905175 (s : ZMod (p ^ (m + 1))) : w560912.w880964 (ζ (.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1})) (ζ (hyp g 0)) :=
  h.w224517 (.inl (Submodule.fg_span_singleton _)) (.inr (w995239 g 0)) (w080881 g s)
theorem w109709 {N : w943200 p m} (le : N ≤ w284285 g) : w560912.w746031 (ζ (w284285 g)) (ζ (w278090 g 2)) (ζ N) :=
  h.w943628 (w493156 g) (w810339 g 2) (w548733 g) (.inl (w938530 (w493156 g) le)) (.inl le)
theorem w017571 : w560912.w746031 (ζ (w284285 g)) (ζ (w278090 g 2)) (ζ (hyp g 0)) :=
  h.w071880 (w493156 g) (w810339 g 2) (w548733 g) (.inr (w995239 g 0)) (.inr (w641854 g))

theorem w630698 :
    w225675 (v090231 p (w592841 p) (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have w224517 := w905175 g h 0
  have w990904 := w109709 g h (w041032 g 0)
  rw [zero_smul, add_zero] at w224517 w990904
  rw [w022235 g h, ← w578028 g h 1]
  exact pow_le_pow_left₀ (w603083 _)
    (w431690 (w718797 g h) w990904 (w109709 g h (w043303 g 1)) (w017571 g h) w224517) 2

theorem w587979 :
    w225675 (v090231 p (w592841 p) (w741632 (ζ (w788448 g 0)) (ζ (.span _ {w080701.v099498 g 0 + w080701.v099498 g 1})) (ζ (.span _ {w080701.v099498 g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have w224517 := w905175 g h 1
  have w990904 := w109709 g h (w041032 g 1)
  rw [one_smul] at w224517 w990904
  rw [w022235 g h, ← w578028 g h 0]
  exact pow_le_pow_left₀ (w603083 _)
    (w617113 (w718797 g h) (w109709 g h (w043303 g 0)) w990904 (w017571 g h) w224517) 2

end w357961.w560388.w265864
