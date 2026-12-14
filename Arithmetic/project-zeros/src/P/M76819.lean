module

public import P.M26387
public import P.M21443
public import P.M22305
public import P.M60767

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w560388
open w357961.w080701 (w617383 w234091 v663444)

variable {p m : ℕ}

private lemma w680854 {k l : ℕ} (w794563 : k ≠ l) : (v663444 k : w617383 p m) ∈ hyp (1 : w234091 p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 w794563, rfl⟩

private lemma w662247 {l : ℕ} {x : w617383 p m} (hx : x ∈ hyp (1 : w234091 p m) l) : x l = 0 := by
  have hle : hyp (1 : w234091 p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have w794563 : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [w357961.w080701.v099498, v663444, w794563]
  simpa using hle hx

private lemma w521428 {s : w234091 p m} {i : ℕ} (hs : w151472 s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : w617383 p m) = c • v663444 k := by simp [v663444]
  rw [hk, map_smul, hs k]
  simp [v663444]

private lemma w366682 {s : w234091 p m} {i : ℕ} (hs : w151472 s i) {x : w617383 p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have w532320 : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [w521428 hs, Equiv.swap_apply_of_ne_of_ne w532320 hki]

private lemma w534821 {g s : w234091 p m} {i : ℕ} (hs : w151472 s i) (hg0 : g.1 (v663444 0) = v663444 0)
    (hgi : g.1 (v663444 i) = v663444 i) (w767044 : v481252 g (hyp 1 0) = hyp 1 0) (hhi : v481252 g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (v663444 k)) = g.1 (s.1 (v663444 k)) := by
  by_cases w532320 : k = 0
  · subst w532320
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have w992234 : g.1 (v663444 k) ∈ hyp (1 : w234091 p m) 0 := by
    rw [← w767044]; exact Submodule.mem_map_of_mem (w680854 w532320)
  have w344308 : g.1 (v663444 k) ∈ hyp (1 : w234091 p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (w680854 hki)
  rw [w366682 hs (w662247 w992234) (w662247 w344308), hs k,
    Equiv.swap_apply_of_ne_of_ne w532320 hki]

theorem w467470 : w034603 := by
  intro p _ m g s i hs hg0 hgi w767044 hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : w617383 p m) = c • v663444 k := by simp [v663444]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [w534821 hs hg0 hgi w767044 hhi k]

end w920300.w296662.w565755.v084879
