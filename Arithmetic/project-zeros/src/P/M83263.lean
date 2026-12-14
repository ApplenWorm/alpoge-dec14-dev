module

public import P.M92575
public import P.M00706

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388.w354077
open w357961.w080701

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A')
  (B : α)
include c

theorem w814697 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem w788490 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, inf_comm A', c.inf_eq_bot,
    inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : w943200 p m} {a : ℕ}

theorem w895972 {n : ℕ} (I : Ideal (ZMod (p ^ n))) :
    ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  let f := Int.castRingHom (ZMod (p ^ n))
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (I.comap f)
  have h0 : f ((p : ℤ) ^ n) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have hmem : (p : ℤ) ^ n ∈ I.comap f := Ideal.mem_comap.2 (by rw [h0]; exact I.zero_mem)
  rw [hd, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hmem)
  refine ⟨i, hi, ?_⟩
  rw [← Ideal.map_comap_of_surjective f ZMod.intCast_surjective I, hd, Ideal.submodule_span_eq,
    Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs d), e, Ideal.map_span,
    Set.image_singleton]
  simp [f]

theorem w874673 {v : w617383 p m} (h : N ≤ v657442 v) : ∃ j ≤ m + 1, N = v642264 v j := by
  let f := LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) (w617383 p m) v
  obtain ⟨i, hi, e⟩ := w895972 (N.comap f)
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (f := f)
    (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, ← Ideal.submodule_span_eq, v642264,
    Nat.sub_sub_self hi, Submodule.map_span, Set.image_singleton]
  simp [f]

theorem w803625 (v : w617383 p m) (j : ℕ) : v642264 v j ≤ v657442 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem w170315 {g : w234091 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) :
    Disjoint N (v642264 (w080701.v099498 g l) j) :=
  (w546812 g l).symm.disjoint.mono h (w803625 _ j)

theorem w113902 (g : w234091 p m) {l l' : ℕ} (h : l' ≠ l) : v657442 (w080701.v099498 g l') ≤ hyp g l :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨l', h, rfl⟩)

theorem w818459 (a : ℕ) : IsCompl (v657442 (v663444 a) : w943200 p m) (hyp 1 a) := w546812 1 a

theorem w843013 (B : w943200 p m) (a : ℕ) : B.map (w314679 a) = (B ⊔ v657442 (v663444 a)) ⊓ hyp 1 a := by
  have hp (v : w617383 p m) : w314679 a v = v - v a • v663444 a := by simp [w314679]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_sup,
    Submodule.mem_span_singleton, w705900, hp]
  refine ⟨?_, fun ⟨⟨b, hb, _, ⟨c, e⟩, hw⟩, h0⟩ => ⟨b, hb, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb, _, ⟨-b a, rfl⟩, by simp [sub_eq_add_neg]⟩, by simp⟩
  · subst e hw
    simp at h0
    simp [eq_neg_of_add_eq_zero_right h0, sub_eq_add_neg]

theorem w272689 (h : N ≤ hyp 1 a) (h' : N' ≤ v657442 (v663444 a)) (c : ℤ) :
    w735106 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le (fun v w573381 => ?_) fun v w573381 => ?_) (iSup_le fun _ => inf_le_left)
  · exact Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_sup_left w573381, (Finsupp.mem_supported' _ _).2
      fun x hx => (Finsupp.single_apply_ne_zero.1 hx).1 ▸ w705900.1 (h w573381)⟩
  · exact Submodule.mem_iSup_of_mem c ⟨Submodule.mem_sup_right w573381,
      (Submodule.span_singleton_le_iff_mem _ _).2
        (Finsupp.single_mem_supported _ _ (by simp)) (h' w573381)⟩

theorem w411773 {l : ℕ} (h : l ≠ a) :
    w858603 1 a (v657442 (v663444 l) : w943200 p m) ∧ w858603 1 a (hyp 1 l : w943200 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, w113902 1 h⟩,
    .inr ⟨w995239 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end w357961.w560388.w354077
