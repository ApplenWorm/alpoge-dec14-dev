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
  ⟨fun ω => (v187697 I).refl' ω, fun _ _ e => e⟩
theorem w663204.mul {g h : Equiv.Perm (v257026 N)} (hg : w663204 g) (hh : w663204 h) :
    w663204 (g * h) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨J, w513829⟩ := hh
  exact ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (w513829.mono Finset.subset_union_right)⟩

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
  Finite.of_injective (fun g : w250782 I => w225091.w067841 (g.2 : Renaming g.1 I))
    fun a b h => Subtype.ext (w225091.w651518 a.2 b.2 (congrArg DFunLike.coe h))
theorem w354531.w621416 (s : Finset (w354531 N)) : Finite (Subgroup.closure (s : Set (w354531 N))) := by
  choose J w513829 using fun g : w354531 N => (g.2 : ∃ I : Finset N, Renaming g.1 I)
  let H : Subgroup (w354531 N) := (w250782 (s.biUnion J)).comap (w354531 N).subtype
  have hle : Subgroup.closure (s : Set (w354531 N)) ≤ H :=
    (Subgroup.closure_le H).2 fun g hg => (w513829 g).mono (Finset.subset_biUnion_of_mem J hg)
  have : Finite H := @Finite.of_injective _ _ (w843063 _) (fun g : H => (⟨g.1.1, g.2⟩ : w250782 (s.biUnion J)))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : w250782 (s.biUnion J) => x.1) h))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
theorem w707871 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (w855532.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨w225091.w801856 I e, w225091.w458779 e, fun ω n => congrFun (w225091.w836744 e ω) n⟩

theorem v973332.w194015 (Y : v973332 N) : Y.move 1 = Y := Setoid.ext fun _ _ => Iff.rfl
theorem v973332.move_mul (g h : Equiv.Perm (v257026 N)) (Y : v973332 N) : Y.move (g * h) = (Y.move h).move g :=
  Setoid.ext fun _ _ => Iff.rfl
theorem v973332.w005936 (g : Equiv.Perm (v257026 N)) (Y Y' : v973332 N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  (w359708.w627128 g).map_inf Y Y'
theorem v973332.w651894 (g : Equiv.Perm (v257026 N)) (Y Y' : v973332 N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (w359708.w627128 g).map_sup Y Y'
theorem v973332.w529775 (g : Equiv.Perm (v257026 N)) {Y Y' : v973332 N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (w359708.w627128 g).le_iff_le
theorem Renaming.w901088 {g : Equiv.Perm (v257026 N)} {I : Finset N} (h : Renaming g I) :
    (w253013 I).move g = w253013 I ∧ (v187697 I).move g = v187697 I :=
  ⟨w359708.w335101 h (w225091.w956492 h), w359708.w719336 (w225091.w956492 h)⟩
theorem Renaming.w258253 {g : Equiv.Perm (v257026 N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : v973332 N} (hY : Y.w662836 I') : Y.move g = Y := by
  have k : ∀ a, Y (g.symm a) a := fun a => hY (w225091.w963656 hd ((w225091.w956492 h).1 a))
  exact Setoid.ext fun a b => ⟨fun e => Y.trans (Y.symm (k a)) (Y.trans e (k b)),
    fun e => Y.trans (k a) (Y.trans e (Y.symm (k b)))⟩
theorem Renaming.w351074 {g : Equiv.Perm (v257026 N)} {I : Finset N} (h : Renaming g I) {Y : v973332 N}
    (hY : Y.w662836 I) : (Y.move g).w662836 I ∧ w536605 I (Y.move g) = w536605 I Y :=
  ⟨fun a b e => hY ((w225091.w956492 h).2 a b e), w225091.w351074 h hY⟩
theorem w142571.w194015 (x : w142571 N) : x.move 1 = x := funext fun t => v973332.w194015 (x t)
theorem w142571.move_mul (g h : Equiv.Perm (v257026 N)) (x : w142571 N) : x.move (g * h) = (x.move h).move g :=
  funext fun t => v973332.move_mul g h (x t)

open Classical in
def w515671 {α : Type} (I : Finset N) (f : v257026 N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (w855532.size (n : N)) => f (v973109 I b) = a).card
theorem w855205 {α : Type} (I : Finset N) (f f' : v257026 N → α) (hf : v973332.w662836 (Setoid.ker f) I)
    (hf' : v973332.w662836 (Setoid.ker f') I) (h : ∀ a, w515671 I f a = w515671 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold w515671 at h
  obtain ⟨e, he⟩ := w225091.w668617 (fun b => f (v973109 I b)) (fun b => f' (v973109 I b))
    fun a => by convert h a
  refine ⟨w225091.w801856 I e, w225091.w458779 e, fun ω => ?_⟩
  have h₁ : w253013 I (w225091.w801856 I e ω) (v973109 I (e (w225091.v243971 I ω))) :=
    w225091.w136442.2 (by rw [w225091.w836744, w225091.w641786])
  exact (hf' h₁).trans ((he _).trans (hf (w225091.w503545 ω)))
theorem w820164 (σ : Equiv.Perm N) (hσ : ∀ n, w855532.size (σ n) = w855532.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (w253013 I).move g = w253013 (I.image σ) ∧ (v187697 I).move g = v187697 (I.image σ) :=
  ⟨w225091.w534083 σ hσ, w225091.w345822 hσ hS, w225091.w782639 hσ,
    fun I => ⟨w225091.w931970 hσ I, w225091.w440788 hσ I⟩⟩
end w206673

theorem w817181 (Z : v973332 v642603) {g h : w354531 v642603} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans (hg (h.1 ω)) (hh ω)
theorem w881769 (Z : v973332 v642603) {g : w354531 v642603} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  have k := hg (g.1.symm ω)
  rw [Equiv.apply_symm_apply] at k
  exact Z.symm k
def w006465 (Z : v973332 v642603) : Subgroup (w354531 v642603) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => w817181 Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => w881769 Z hg

theorem v970255 (J A : Finset v642603) : ∃ σ : Equiv.Perm v642603, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := w225091.v970255 J A

def v642603.v602423 (c : ℕ) (n : v642603) : v642603 := (n.1, Nat.pair c n.2)
theorem v642603.w613597 {c c' : ℕ} {n n' : v642603} (h : v642603.v602423 c n = v642603.v602423 c' n') : c = c' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨(Nat.pair_eq_pair.1 h₂).1, Prod.ext h₁ (Nat.pair_eq_pair.1 h₂).2⟩
def v642603.v163401 (c : ℕ) (ω : v257026 v642603) : v257026 v642603 := fun n => ω (v642603.v602423 c n)
def v642603.w546186 (c : ℕ) : v973332 v642603 := Setoid.ker fun (ω : v257026 v642603) (n : {n // ∀ m, v642603.v602423 c m ≠ n}) => ω n
def w142571.v003468 (c : ℕ) (x : w142571 v642603) : w142571 v642603 := fun t =>
  if t ≤ 0 then Setoid.comap (v642603.v163401 c) (x t) ⊓ v642603.w546186 c else Setoid.comap (v642603.v163401 c) (x t)

private theorem w096950 (c : ℕ) (I : Finset v642603) :
    Setoid.comap (v642603.v163401 c) (v187697 I) ⊓ v642603.w546186 c = v187697 (I.image (v642603.v602423 c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ => w359708.w741378.2 fun m hm => ?_, fun h => ⟨w359708.w741378.2 fun n hn => ?_, ?_⟩⟩
  · rcases em (∃ n, v642603.v602423 c n = m) with ⟨n, rfl⟩ | hc
    · exact w359708.w741378.1 h₁ n fun hn => hm (Finset.mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e => hc ⟨n, e⟩⟩
  · refine w359708.w741378.1 h _ fun hm => ?_
    obtain ⟨_, hn', e⟩ := Finset.mem_image.1 hm
    exact hn ((v642603.w613597 e).2 ▸ hn')
  · exact funext fun m => w359708.w741378.1 h m.1 fun hm => by
      obtain ⟨n, -, e⟩ := Finset.mem_image.1 hm
      exact m.2 n e

theorem w828516 (c : ℕ) (I : Finset v642603) : ∃ g : w354531 v642603,
    (w253013 I).move g.1 = w253013 (I.image (v642603.v602423 c)) ∧ (v187697 I).move g.1 = v187697 (I.image (v642603.v602423 c)) ∧
      ∀ x : w142571 v642603, x.w892331 I → x.v003468 c = x.move g.1 := by
  obtain ⟨σ, S, w249129, w097013, w413779⟩ := w225091.w192523 I (v642603.v602423 c)
    (fun a _ b _ e => (v642603.w613597 e).2) fun _ _ => rfl
  have hσ : ∀ n, w855532.size (σ n) = w855532.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [w249129]
  obtain ⟨g, hg, w496416, w249795⟩ := w820164 σ hσ S w413779
  have w588651 : I.image σ = I.image (v642603.v602423 c) := Finset.image_congr fun n hn => w097013 n hn
  obtain ⟨w365556, hoff⟩ := w249795 I
  rw [w588651] at w365556 hoff
  have key : ∀ a, w253013 I (g.symm a) (v642603.v163401 c a) := fun a => w359708.w947243.2 fun n hn => Fin.ext <| by
    have k := w496416 (g.symm a) n
    rw [Equiv.apply_symm_apply, w097013 n hn] at k
    exact k.symm
  have w996077 : ∀ R : v973332 v642603, R.w662836 I → Setoid.comap (v642603.v163401 c) R = R.move g := fun R hR =>
    Setoid.ext fun a b => (w225091.w381547 hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, w365556, hoff, fun x hx => funext fun t => ?_⟩
  show (if t ≤ 0 then _ else _) = v973332.move g (x t)
  split_ifs with ht
  · have hR : (x.v377247 I t).w662836 I := show w253013 I ≤ x t ⊔ w253013 I from le_sup_right
    have hc : ∀ A B : v973332 v642603, Setoid.comap (v642603.v163401 c) (A ⊓ B) =
        Setoid.comap (v642603.v163401 c) A ⊓ Setoid.comap (v642603.v163401 c) B := fun _ _ => Setoid.ext fun _ _ => Iff.rfl
    rw [hx.neg t ht, v973332.w005936, hoff, hc, inf_assoc, w096950, w996077 _ hR]
  · exact w996077 _ (hx.pos t (lt_of_not_ge ht))
end w357961
