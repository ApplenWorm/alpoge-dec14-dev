module

public import P.M82988

import P.M12953

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (v114596 w787614)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w715882 w878789 w042895 w509259 w521195 w964890)
export _root_.w357961.w080701 (Loc w524001 w886509 v724479 w736670 w866599)
export _root_.w357961.w080701 (v489398 w964112 w037283 w700113 w386961 w090610)
export _root_.w357961.w080701 (w188743 w622954 w457746 w841144 v558972 w616543)
export _root_.w357961.w080701 (v908891)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (w658189)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

def w807336 (ι : ℕ ↪ ℕ) (i : ℕ) (φ : w042895 p) : w131897 → ({d : v954643 p // w509259 p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => v489398 p ι d.1 ω

namespace w191077

private theorem w774645 {Γ : Type} {Z : w131897 → Γ} {I : Finset v642603}
    (w512847 : DependsOn Z (I : Set v642603)) : w964890 I (w851296 W Z) :=
  v050344.w658189 (w866599 ⟨I, w512847⟩) w512847

theorem v847862 : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem w050530 [W.IsDense] {Γ : Type} {Z : w131897 → Γ} {I J : Finset v642603}
    (w512847 : DependsOn Z (I : Set v642603)) (hd : Disjoint I J) :
    w851296 W (v908891 Z (w886509 J)) ⊞₂ w457746 W (I ∪ J) = w851296 W Z ⊞₂ w457746 W I := by
  have w697923 := (w736670.2 le_rfl : DependsOn (w886509 J) (J : Set v642603))
  rw [(w878789 (w188743 w512847 w697923 hd)).1, w841144 hd]
  exact w560912.w880964.w184614 (w616543 (W := W) (I ∪ J)).symm
    (w774645 (w512847.mono (Finset.coe_subset.2 Finset.subset_union_left))).w990904.symm
    (w774645 (w697923.mono (Finset.coe_subset.2 Finset.subset_union_right))).w990904.symm

theorem w280359 {g : w328301} {I : Finset v642603} (hg : Renaming g.1 I) : g • w457746 W I = w457746 W I :=
  (w036615.w787614 (B := ⟨g, I⟩) (B' := w036615.v114596 I) hg.w901088.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)

def v114596 (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset v642603 := s.image fun l => v558972 p (ι l)

def w382262 (S : Set (v954643 p)) : w131897 → (S → ZMod p) := fun ω d => v489398 p ι d.1 ω

def hyp (s : Finset ℕ) (φ : w042895 p) : Set (v954643 p) := {d | d.support ⊆ s ∧ φ d = 0}

def v804745 (s : Finset ℕ) (φ : w042895 p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0

def w878558 (W : w630197 p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : w042895 p) : W.M.F :=
  w851296 W (w382262 ι (hyp s φ)) ⊞₂ w457746 W (v114596 p ι s)

theorem w895865 {i : ℕ} {φ : w042895 p} :
    v804745 (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by
  simp only [v804745, Finset.mem_range, not_lt]

omit [Fact p.Prime] in
theorem w988039 (s t : Finset ℕ) : v114596 p ι (s ∪ t) = v114596 p ι s ∪ v114596 p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem w436868 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (v114596 p ι s) (v114596 p ι t) :=
  (Finset.disjoint_image fun _ _ hab => ι.injective (congrArg Prod.snd hab)).2 h

theorem w326862 (d : v954643 p) (ω : w131897) :
    v489398 p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => v724479 p (ι l) ω) d := rfl

theorem w851228 {l : ℕ} {ω ω' : w131897} :
    v724479 p l ω = v724479 p l ω' ↔ ω (v558972 p l) = ω' (v558972 p l) := by
  have hs : w855532.size (v558972 p l) = p := show p - 2 + 2 = p from Nat.sub_add_cancel v847862
  unfold v724479
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω (v558972 p l)).isLt hs),
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω' (v558972 p l)).isLt hs), Fin.val_inj]

theorem w538345 {s : Finset ℕ} {ω ω' : w131897} :
    w886509 (v114596 p ι s) ω = w886509 (v114596 p ι s) ω' ↔ ∀ l ∈ s, v724479 p (ι l) ω = v724479 p (ι l) ω' := by
  refine ⟨fun h l hl => w851228.2 (congrFun h ⟨_, Finset.mem_image_of_mem _ hl⟩), fun h => ?_⟩
  funext ⟨n, hn⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  exact w851228.1 (h l hl)

variable {ι}

theorem w273362 {d : v954643 p} {ω ω' : w131897}
    (h : ∀ l ∈ d.support, v724479 p (ι l) ω = v724479 p (ι l) ω') : v489398 p ι d ω = v489398 p ι d ω' :=
  Finsupp.sum_congr fun l hl => by rw [h l hl]

theorem w486403 {d : v954643 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (v489398 p ι d) (v114596 p ι s : Set v642603) := fun _ _ h' => w273362 fun _ hl =>
  w851228.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem w118172 (d : v954643 p) : Loc (v489398 p ι d) := ⟨_, w486403 (subset_refl _)⟩

theorem w930203 (s : Finset ℕ) (φ : w042895 p) :
    DependsOn (w382262 ι (hyp s φ)) (v114596 p ι s : Set v642603) :=
  fun _ _ h => funext fun d => w486403 d.2.1 h

theorem w349692 {S : Set (v954643 p)} {ω ω' : w131897} (h : ∀ d ∈ S, v489398 p ι d ω = v489398 p ι d ω')
    {d : v954643 p} (hd : d ∈ Submodule.span (ZMod p) S) : v489398 p ι d ω = v489398 p ι d ω' := by
  rw [w326862, w326862]
  exact LinearMap.eqOn_span' (fun x hx => by rw [← w326862, ← w326862]; exact h x hx) hd

theorem w867854 {S : Set (v954643 p)} {d : v954643 p} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : w851296 W (w382262 ι S) = w851296 W (v489398 p ι d) :=
  w715882 (fun _ _ hω => funext fun x => w349692 (S := {d}) (by simpa using hω) (h x.2))
    fun _ _ hω => congrFun hω ⟨d, hd⟩

theorem v639987 {φ : w042895 p} {d : v954643 p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) :
    φ d = 0 := by
  rw [← Finsupp.sum_single d, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  show φ (Finsupp.single l (d l)) = 0
  rw [← Finsupp.smul_single_one, map_smul, h l hl, _root_.smul_zero]

theorem w320828 {s t : Finset ℕ} {φ : w042895 p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    w851296 W (w382262 ι (hyp (s ∪ t) φ)) = w851296 W (v908891 (w382262 ι (hyp s φ)) (w886509 (v114596 p ι t))) := by
  apply w715882
  · intro ω ω' hω
    simp only [v908891, Prod.mk.injEq] at hω
    funext ⟨d, w433349, w759043⟩
    have hsplit := Finsupp.filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l => ¬ l ∈ s).support ⊆ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (w433349 hl.1)).resolve_left hl.2
    have hd₁ : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => by rw [Finsupp.support_filter, Finset.mem_filter] at hl; exact hl.2, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, v639987 fun l hl => h l (hd₂ hl), add_zero, w759043] at this
    show v489398 p ι d ω = v489398 p ι d ω'
    rw [← hsplit, congrFun (w964112 ι _ _) ω, congrFun (w964112 ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, hd₁⟩)
      (w273362 fun l hl => (w538345 ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp only [v908891, Prod.mk.injEq]
    refine ⟨funext fun ⟨d, hds, w759043⟩ => congrFun hω ⟨d, hds.trans Finset.subset_union_left, w759043⟩,
      (w538345 ι).2 fun l hl => ?_⟩
    have := congrFun hω ⟨_, Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩
    simpa only [w382262, w037283] using this

theorem w687141 (g : w328301) (s : Finset ℕ) (φ : w042895 p) :
    g • w878558 W ι s φ = w851296 W (w205776 g (w382262 ι (hyp s φ))) ⊞₂ g • w457746 W (v114596 p ι s) := by
  rw [w878558, w497732, w700113 g ⟨_, w930203 s φ⟩]

theorem w523317 {d : v954643 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    w964890 (v114596 p ι s) (w851296 W (v489398 p ι d)) := w774645 (w486403 h)

theorem w572018 (s : Finset ℕ) (φ : w042895 p) :
    w964890 (v114596 p ι s) (w851296 W (w382262 ι (hyp s φ))) := w774645 (w930203 s φ)

theorem w732726 (I : Finset v642603) : w964890 I (w457746 W I) :=
  w622954 (w142571.w566887 le_top)

theorem w555029 (I : Finset v642603) : w521195 (w457746 W I) := w090610 ⟨I, w142571.w566887 le_top⟩

theorem w913850 (s : Finset ℕ) (φ : w042895 p) : w964890 (v114596 p ι s) (w878558 W ι s φ) := by
  intro g I' hg hdis
  rw [w878558, w497732, w572018 s φ g I' hg hdis, w732726 _ g I' hg hdis]

variable [W.IsDense]

theorem w444905 (s : Finset ℕ) (φ : w042895 p) : w521195 (w878558 W ι s φ) := by
  set I := v114596 p ι s
  have hI := (w736670.2 le_rfl : DependsOn (w886509 I) (I : Set v642603))
  simpa [w878558] using (w524001 (w616543 (W := W) I) ⟨w386961 ⟨I, hI⟩, I, w774645 hI⟩
    ⟨w555029 I, I, w732726 I⟩ (w386961 ⟨_, w930203 s φ⟩)
    (w572018 s φ).w990904 1).2

theorem w206312 {s t : Finset ℕ} {φ : w042895 p} (hs : v804745 s φ) (ht : v804745 t φ) :
    w878558 W ι s φ = w878558 W ι t φ := by
  have key : ∀ {s t : Finset ℕ}, v804745 s φ → w878558 W ι (s ∪ t) φ = w878558 W ι s φ := fun hs => by
    rw [← Finset.union_sdiff_self_eq_union, w878558, w878558,
      w320828 fun l hl => hs l (Finset.mem_sdiff.1 hl).2, w988039,
      w050530 (w930203 _ φ) (w436868 ι Finset.disjoint_sdiff)]
  rw [← key (t := t) hs, Finset.union_comm, key ht]

end w191077

end w357961.w534253.w357961.w080701
