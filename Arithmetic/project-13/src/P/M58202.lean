module

public import P.M12953

@[expose] public section

noncomputable section
namespace w357961.w225091
open w359708
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def w113406 (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem w504068 {n : α} (hn : n ∈ J) : w113406 J f n = f n := ite_eq_left hn

theorem w732737 {n : α} (hn : n ∉ J ∪ J.image f) : w113406 J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [w113406, ite_eq_right hn.1, ite_eq_right hn.2]

theorem w999270 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    w113406 J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [w113406, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem w256906 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (w113406 J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [w504068 hn, w999270 hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [w999270 hf hd hm, w504068 hm]
  · rw [w732737 hn, w732737 hn]

theorem w025008 {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(w256906 hf hd).toPerm, fun n => ?_, Equiv.ext (w256906 hf hd),
    fun n hn => w504068 hn, fun n hn => w732737 hn⟩
  change label (w113406 J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [w504068 hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [w999270 hf hd hm, hl m hm]
  · rw [w732737 hn]

end Swap

section w696799
variable {N : Type} [w855532 N] [DecidableEq N] {σ : Equiv.Perm N}

theorem w149490 (hσ : ∀ n, w855532.size (σ n) = w855532.size n) (n : N) :
    w855532.size (σ.symm n) = w855532.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem w282254 (ω : v257026 N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def w534083 (σ : Equiv.Perm N) (hσ : ∀ n, w855532.size (σ n) = w855532.size n) : Equiv.Perm (v257026 N) where
  toFun ω n := (ω (σ.symm n)).cast (w149490 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (w282254 ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (w282254 ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, w855532.size (σ n) = w855532.size n)

theorem w782639 (ω : v257026 N) (n : N) : (w534083 σ hσ ω (σ n) : ℕ) = ω n :=
  w282254 ω (σ.symm_apply_apply n)

theorem w985219 {a b : v257026 N} {n : N} :
    (w534083 σ hσ).symm a n = (w534083 σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem w345822 {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (w534083 σ hσ) S := by
  refine ⟨fun ω => w741378.2 fun n hn => Fin.ext ?_, fun ω ω' e => w947243.2 fun n hn => ?_⟩
  · exact w282254 ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (w149490 hσ n)) (w947243.1 e _ mem)

theorem w931970 (I : Finset N) : (w253013 I).move (w534083 σ hσ) = w253013 (I.image σ) := by
  ext a b
  simp only [w863001, w947243, w985219, Finset.forall_mem_image]

theorem w440788 (I : Finset N) : (v187697 I).move (w534083 σ hσ) = v187697 (I.image σ) := by
  ext a b
  simp only [w863001, w741378, w985219]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end w696799

instance : Nonempty v642603 := ⟨(0, 0)⟩

theorem v970255 (J A : Finset v642603) : ∃ σ : Equiv.Perm v642603, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : v642603 → v642603 := fun n => (n.1, n.2 + B)
  have w215328 : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : v642603 => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, w236211, w644019, fix⟩ := w025008 (fun n : v642603 => n.1) inj
    (w215328.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr w644019
  exact ⟨σ, keep, w236211, image ▸ w215328, image ▸ fix⟩

theorem w192523 (I : Finset v642603) (f : v642603 → v642603) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm v642603) (S : Finset v642603), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, w236211, w215328, fix⟩ := v970255 I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm v642603 => e n) w236211
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset v642603) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, w987625, -, w644019, fix'⟩ := w025008 (fun n : v642603 => n.1) inj
    (image ▸ (w215328.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (w987625 _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, w644019 _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end w357961.w225091
