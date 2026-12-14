module

public import P.M92575
public import P.M00706

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388.w354077
open w357961.w080701

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem w814697 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem w788490 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : w943200 p m} {a : ℕ}

theorem w895972 {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have w069986 : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ w069986, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem w874673 {v : w617383 p m} (h : N ≤ v657442 v) : ∃ j ≤ m + 1, N = v642264 v j := by
  obtain ⟨i, hi, e⟩ := w895972 (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, v642264,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem w803625 (v : w617383 p m) (j : ℕ) : v642264 v j ≤ v657442 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem w170315 {g : w234091 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) : Disjoint N (v642264 (w080701.v099498 g l) j) :=
  (w546812 g l).disjoint.symm.mono h (w803625 _ j)

theorem w113902 (g : w234091 p m) {l l' : ℕ} (h : l' ≠ l) : v657442 (w080701.v099498 g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem w818459 (a : ℕ) : IsCompl (v657442 (v663444 a) : w943200 p m) (hyp 1 a) := w546812 1 a

theorem w843013 (B : w943200 p m) (a : ℕ) : B.map (w314679 a) = (B ⊔ v657442 (v663444 a)) ⊓ hyp 1 a := by
  have w154100 : ∀ v : w617383 p m, w314679 a v = v - v a • v663444 a := fun v => by simp [w314679]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • v663444 a ∈ (v657442 (v663444 a) : w943200 p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, w705900]
  constructor
  · rintro ⟨v, w573381, rfl⟩
    rw [w154100]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left w573381) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, w573381, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, w573381, by rw [w154100, hr, neg_smul, sub_eq_add_neg]⟩

theorem w272689 (h : N ≤ hyp 1 a) (h' : N' ≤ v657442 (v663444 a)) (c : ℤ) : w735106 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v w573381 => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact w705900.1 (h w573381)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem w411773 {l : ℕ} (h : l ≠ a) : w858603 1 a (v657442 (v663444 l) : w943200 p m) ∧ w858603 1 a (hyp 1 l : w943200 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, w113902 1 h⟩, .inr ⟨w995239 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end w357961.w560388.w354077
