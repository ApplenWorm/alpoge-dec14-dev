module

public import P.M30832

@[expose] public section

open Filter
noncomputable section
namespace w357961.w560388.w804277
open w357961.w080701
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : w943200 p m := Finsupp.supported _ _ s

theorem w978653 (a : ℕ) : hyp (1 : w234091 p m) a = co p m {a}ᶜ := by
  rw [co, Finsupp.supported_eq_span_single]; rfl

theorem w414776 (a : ℕ) : Submodule.span _ {(v663444 a : w617383 p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem w528877 {a : ℕ} {v : w617383 p m} : v ∈ hyp (1 : w234091 p m) a ↔ v a = 0 := by
  simp [w978653, Finsupp.mem_supported']

theorem w705636 (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem w014114 {s : Set ℕ} (hs : sᶜ.Finite) : w415338 (co p m s) := by
  rw [w415338, ← Nat.cofinite_eq_atTop]
  exact mem_of_superset hs.compl_mem_cofinite fun l hl =>
    show v663444 l ∈ co p m s from Finsupp.single_mem_supported _ _ (by simpa using hl)

theorem w881579 (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, codisjoint_iff.2 (by
    rw [co, co, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ])⟩

theorem w080881 {a : ℕ} {v : w617383 p m} (h : v a = 1) :
    IsCompl (Submodule.span _ {v}) (hyp (1 : w234091 p m) a) := by
  refine ⟨Submodule.disjoint_def.2 fun w hw hw' => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [(by simpa [h] using w528877.1 hw' : c = 0)]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨w a, rfl⟩, _,
      w528877.2 (by simp [h]), add_sub_cancel _ w⟩

theorem w079863 (a : ℕ) : w415338 (hyp (1 : w234091 p m) a) :=
  w978653 a ▸ w014114 (by simp)

def v777704 (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ :=
  k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem w442990 (k : ℕ →₀ ℤ) : v777704 k 0 = 0 := by
  ext; simp [v777704]

theorem w897848 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) :
    v777704 k c l = if k l = c then 1 else 0 := by
  by_cases h : k l = c <;> simp [v777704, h, hc]

theorem w963056 (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • v777704 k c = k := by
  ext l
  rw [Finsupp.finset_sum_apply]
  by_cases h0 : k l = 0
  · exact (Finset.sum_eq_zero fun c _ => by simp [v777704, h0]).trans h0.symm
  · rw [Finset.sum_eq_single_of_mem (k l) (hs (Finsupp.mem_frange.2 ⟨h0, l, rfl⟩))
      fun c _ hc => by simp [v777704, Ne.symm hc]]
    simp [v777704, h0]

theorem w875545 (k : ℕ →₀ ℤ) (c : ℤ) :
    co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]; congr; ext; simp

theorem w828692 {k : ℕ →₀ ℤ} {N : w943200 p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  conv_lhs => rw [e]
  refine iSup_le fun c' => ?_
  rcases eq_or_ne c' c with rfl | h
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _
      (Finsupp.supported_mono fun _ hl => Eq.trans_ne hl h))

end w357961.w560388.w804277
