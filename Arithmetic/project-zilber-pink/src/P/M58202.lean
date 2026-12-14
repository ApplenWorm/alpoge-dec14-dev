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

theorem w504068 {n : α} (hn : n ∈ J) : w113406 J f n = f n := by
  simp only [w113406, hn, ↓reduceIte]

theorem w732737 {n : α} (hn : n ∉ J ∪ J.image f) : w113406 J f n = n := by
  simp_all [w113406]

theorem w999270 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    w113406 J f (f n) = n := by
  have w588651 := Finset.mem_image_of_mem f hn
  simp only [w113406, Finset.disjoint_left.1 hd w588651, w588651, ↓reduceIte]
  exact hf.leftInvOn_invFunOn hn

theorem w256906 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (w113406 J f) := by
  intro n
  by_cases h₁ : n ∈ J
  · rw [w504068 h₁, w999270 hf hd h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [w999270 hf hd hm, w504068 hm]
  simp [w732737, h₁, h₂]

theorem w025008 {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have hi := w256906 hf hd
  refine ⟨hi.toPerm _, fun n => ?_, Equiv.ext fun n => hi n, fun n hn => w504068 hn,
    fun n hn => w732737 hn⟩
  show label (w113406 J f n) = label n
  by_cases h₁ : n ∈ J
  · rw [w504068 h₁, hl n h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [w999270 hf hd hm, hl m hm]
  simp [w732737, h₁, h₂]

end Swap

section w696799
variable {N : Type} [w855532 N] [DecidableEq N] {σ : Equiv.Perm N}

theorem w149490 (hσ : ∀ n, w855532.size (σ n) = w855532.size n) (n : N) :
    w855532.size (σ.symm n) = w855532.size n :=
  (hσ (σ.symm n)).symm.trans (congrArg w855532.size (σ.apply_symm_apply n))

theorem w282254 (ω : v257026 N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by subst h; rfl

def w534083 (σ : Equiv.Perm N) (hσ : ∀ n, w855532.size (σ n) = w855532.size n) : Equiv.Perm (v257026 N) where
  toFun ω n := (ω (σ.symm n)).cast (w149490 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (w282254 ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (w282254 ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, w855532.size (σ n) = w855532.size n)

theorem w782639 (ω : v257026 N) (n : N) : (w534083 σ hσ ω (σ n) : ℕ) = ω n :=
  w282254 ω (σ.symm_apply_apply n)

theorem w985219 {a b : v257026 N} {n : N} :
    (w534083 σ hσ).symm a n = (w534083 σ hσ).symm b n ↔ a (σ n) = b (σ n) := by
  simp only [Fin.ext_iff]; rfl

theorem w345822 {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (w534083 σ hσ) S := by
  refine ⟨fun ω => w741378.2 fun n hn => Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    w282254 ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e => w947243.2 fun n hn => ?_⟩
  have hm : σ.symm n ∈ S := by_contra fun h => h ((by simpa using hS _ h : n = σ.symm n) ▸ hn)
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [w947243.1 e _ hm])

theorem w931970 (I : Finset N) : (w253013 I).move (w534083 σ hσ) = w253013 (I.image σ) := by
  ext a b
  rw [w863001, w947243, w947243, Finset.forall_mem_image]
  simp only [w985219 hσ]

theorem w440788 (I : Finset N) : (v187697 I).move (w534083 σ hσ) = v187697 (I.image σ) := by
  ext a b
  rw [w863001, w741378, w741378]
  simp only [w985219 hσ, ← σ.forall_congr_right (q := fun m => m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end w696799

instance : Nonempty v642603 := inferInstanceAs (Nonempty (ℕ × ℕ))

theorem v970255 (J A : Finset v642603) : ∃ σ : Equiv.Perm v642603, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, (y : ℕ × ℕ).2 ≤ S :=
    ⟨_, fun y hy => Finset.le_sup (f := fun n : v642603 => (n : ℕ × ℕ).2) hy⟩
  let f : v642603 → v642603 := fun n => ((n : ℕ × ℕ).1, (n : ℕ × ℕ).2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := Finset.disjoint_left.2 fun z hz w552476 => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    simpa [f] using hS _ w552476
  obtain ⟨σ, hl, w466155, w513829, hout⟩ := w025008 (fun n : v642603 => (n : ℕ × ℕ).1)
    fun x _ y _ h => by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by simp only [f] at this; omega)
    (hd.mono_right Finset.subset_union_right) fun _ _ => rfl
  have w102701 : J.image σ = J.image f := Finset.image_congr fun n hn => w513829 n hn
  exact ⟨σ, hl, w466155, w102701 ▸ hd, w102701 ▸ hout⟩

theorem w192523 (I : Finset v642603) (f : v642603 → v642603) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm v642603) (S : Finset v642603), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, w642605, w632879, w060693, w374999⟩ := v970255 I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun w632879
  have hg : Set.InjOn (fun n => f (τ n)) (I.image τ) := by
    simp only [Finset.coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h => congrArg τ (hf ha hb h)
  have w588651 : (I.image τ).image (fun n => f (τ n)) = I.image f := by
    simp [Finset.image_image, Function.comp_def, hτ]
  have hgd := w588651 ▸ (w060693.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
  have hgl : ∀ n ∈ I.image τ, (f (τ n)).1 = n.1 := by
    simpa [Finset.forall_mem_image, hτ, w642605] using hl
  obtain ⟨ρ, w598732, -, w298106, w372495⟩ := w025008 (fun n : v642603 => (n : ℕ × ℕ).1) hg hgd hgl
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n => (w598732 (τ n)).trans (w642605 n), fun n hn => ?_,
    fun n hn => ?_⟩
  · simp [w298106 _ (Finset.mem_image_of_mem τ hn), hτ]
  simp only [Finset.mem_union, not_or] at hn
  rw [Equiv.Perm.mul_apply, w374999 n (by simp [hn]), w372495 n (by simp [w588651, hn])]

end w357961.w225091
