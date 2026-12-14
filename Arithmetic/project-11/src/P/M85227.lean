module

public import P.M64137
import P.M75839
import P.M58202

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section w206673
variable {N : Type} [w855532 N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (v257026 N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := w359708.w880906 h le
theorem Renaming.mul {g h : Equiv.Perm (v257026 N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (v187697 I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.v308409 {g : Equiv.Perm (v257026 N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  w225091.w956492 hg
theorem Renaming.v122109 (I : Finset N) : Renaming (1 : Equiv.Perm (v257026 N)) I :=
  ⟨fun _ => (v187697 I).refl' _, fun _ _ h => h⟩
theorem w663204.mul {g h : Equiv.Perm (v257026 N)} (hg : w663204 g) (hh : w663204 h) :
    w663204 (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, w513829⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (w513829.mono Finset.subset_union_right)⟩

def w250782 (I : Finset N) : Subgroup (Equiv.Perm (v257026 N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.v122109 I
  inv_mem' := Renaming.v308409

def w354531 (N : Type) [w855532 N] [DecidableEq N] : Subgroup (Equiv.Perm (v257026 N)) where
  carrier := {g | w663204 g}
  mul_mem' := w663204.mul
  one_mem' := ⟨∅, Renaming.v122109 ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.v308409⟩

theorem w843063 (I : Finset N) : Finite (w250782 I) :=
  Finite.of_injective (fun g : w250782 I => w225091.v200859 I g.1) fun g g' e =>
    Subtype.ext (w225091.w651518 g.2 g'.2 e)
theorem w354531.w621416 (s : Finset (w354531 N)) : Finite (Subgroup.closure (s : Set (w354531 N))) := by
  choose I hI using fun g : w354531 N => (g.2 : w663204 g.1)
  have le : Subgroup.closure (s : Set (w354531 N)) ≤ (w250782 (s.sup I)).subgroupOf (w354531 N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := w843063 (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (w354531 N)) => (⟨g.1.1, le g.2⟩ : w250782 (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem w707871 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (w855532.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨w225091.w801856 I e, w225091.w458779 e, fun ω n => congrFun (w225091.w836744 e ω) n⟩

theorem v973332.w194015 (Y : v973332 N) : Y.move 1 = Y := rfl
theorem v973332.move_mul (g h : Equiv.Perm (v257026 N)) (Y : v973332 N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem v973332.w005936 (g : Equiv.Perm (v257026 N)) (Y Y' : v973332 N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem v973332.w651894 (g : Equiv.Perm (v257026 N)) (Y Y' : v973332 N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (w359708.w627128 g).map_sup Y Y'
theorem v973332.w529775 (g : Equiv.Perm (v257026 N)) {Y Y' : v973332 N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (w359708.w627128 g).le_iff_le
theorem Renaming.w901088 {g : Equiv.Perm (v257026 N)} {I : Finset N} (h : Renaming g I) :
    (w253013 I).move g = w253013 I ∧ (v187697 I).move g = v187697 I :=
  ⟨w359708.w335101 h h.v308409, w359708.w719336 h.v308409⟩
theorem Renaming.w258253 {g : Equiv.Perm (v257026 N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : v973332 N} (hY : Y.w662836 I') : Y.move g = Y := by
  ext a b
  exact w225091.w381547 hY (w225091.w963656 hd (h.v308409.1 a)) (w225091.w963656 hd (h.v308409.1 b))
theorem Renaming.w351074 {g : Equiv.Perm (v257026 N)} {I : Finset N} (h : Renaming g I) {Y : v973332 N}
    (hY : Y.w662836 I) : (Y.move g).w662836 I ∧ w536605 I (Y.move g) = w536605 I Y :=
  ⟨h.w901088.1.ge.trans ((v973332.w529775 g).2 hY), w225091.w351074 h hY⟩
theorem w142571.w194015 (x : w142571 N) : x.move 1 = x := rfl
theorem w142571.move_mul (g h : Equiv.Perm (v257026 N)) (x : w142571 N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def w515671 {α : Type} (I : Finset N) (f : v257026 N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (w855532.size (n : N)) => f (v973109 I b) = a).card
theorem w855205 {α : Type} (I : Finset N) (f f' : v257026 N → α) (hf : v973332.w662836 (Setoid.ker f) I)
    (hf' : v973332.w662836 (Setoid.ker f') I) (h : ∀ a, w515671 I f a = w515671 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := w225091.w668617 (fun b => f (v973109 I b)) (fun b => f' (v973109 I b)) h
  refine ⟨w225091.w801856 I e, w225091.w458779 e, fun ω => ?_⟩
  have h₁ : f' (v973109 I (w225091.v243971 I (w225091.w801856 I e ω))) = f' (w225091.w801856 I e ω) :=
    hf' (w225091.w503545 _)
  have h₂ : f (v973109 I (w225091.v243971 I ω)) = f ω := hf (w225091.w503545 _)
  rw [← h₁, w225091.w836744, he, h₂]
theorem w820164 (σ : Equiv.Perm N) (hσ : ∀ n, w855532.size (σ n) = w855532.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (w253013 I).move g = w253013 (I.image σ) ∧ (v187697 I).move g = v187697 (I.image σ) :=
  ⟨w225091.w534083 σ hσ, w225091.w345822 hσ hS, w225091.w782639 hσ,
    fun I => ⟨w225091.w931970 hσ I, w225091.w440788 hσ I⟩⟩
end w206673

theorem w817181 (Z : v973332 v642603) {g h : w354531 v642603} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem w881769 (Z : v973332 v642603) {g : w354531 v642603} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def w006465 (Z : v973332 v642603) : Subgroup (w354531 v642603) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => w817181 Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => w881769 Z hg

theorem v970255 (J A : Finset v642603) : ∃ σ : Equiv.Perm v642603, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := w225091.v970255 J A

def v642603.v602423 (c : ℕ) (n : v642603) : v642603 := (n.1, Nat.pair c n.2)
theorem v642603.w613597 {c c' : ℕ} {n n' : v642603} (h : v642603.v602423 c n = v642603.v602423 c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def v642603.v163401 (c : ℕ) (ω : v257026 v642603) : v257026 v642603 := fun n => ω (v642603.v602423 c n)
def v642603.w546186 (c : ℕ) : v973332 v642603 := Setoid.ker fun (ω : v257026 v642603) (n : {n // ∀ m, v642603.v602423 c m ≠ n}) => ω n
def w142571.v003468 (c : ℕ) (x : w142571 v642603) : w142571 v642603 := fun t =>
  if t ≤ 0 then Setoid.comap (v642603.v163401 c) (x t) ⊓ v642603.w546186 c else Setoid.comap (v642603.v163401 c) (x t)
private theorem w096950 (c : ℕ) (I : Finset v642603) :
    Setoid.comap (v642603.v163401 c) (v187697 I) ⊓ v642603.w546186 c = v187697 (I.image (v642603.v602423 c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine w359708.w741378.2 fun n hn => ?_
    by_cases copy : ∃ m, v642603.v602423 c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact w359708.w741378.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨w359708.w741378.2 fun m hm => w359708.w741378.1 h (v642603.v602423 c m) fun mem => ?_,
      funext fun n => w359708.w741378.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((v642603.w613597 e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem w828516 (c : ℕ) (I : Finset v642603) : ∃ g : w354531 v642603,
    (w253013 I).move g.1 = w253013 (I.image (v642603.v602423 c)) ∧ (v187697 I).move g.1 = v187697 (I.image (v642603.v602423 c)) ∧
      ∀ x : w142571 v642603, x.w892331 I → x.v003468 c = x.move g.1 := by
  obtain ⟨σ, S, keep, w996077, fix⟩ :=
    w225091.w192523 I (v642603.v602423 c) (fun _ _ _ _ e => (v642603.w613597 e).2) fun _ _ => rfl
  obtain ⟨g, hg, w223371, w727026⟩ := w820164 σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (v642603.v602423 c) := Finset.image_congr w996077
  have agree (ω : v257026 v642603) : w253013 I (v642603.v163401 c ω) (g.symm ω) :=
    w359708.w947243.2 fun n hn => Fin.ext <| by
      rw [← w223371 (g.symm ω) n, g.apply_symm_apply]
      exact w225091.w282254 ω (w996077 n hn).symm
  have comap_eq {Y : v973332 v642603} (hY : Y.w662836 I) : Setoid.comap (v642603.v163401 c) Y = Y.move g := by
    ext a b
    exact w225091.w381547 hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (w727026 I).1, image ▸ (w727026 I).2, fun x hx => funext fun t => ?_⟩
  change w142571.v003468 c x t = v973332.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [w142571.v003468, ite_eq_left ht, hx.neg t ht, v973332.w005936, (w727026 I).2, image, ← w096950,
      ← comap_eq (Y := x.v377247 I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [w142571.v003468, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end w357961
