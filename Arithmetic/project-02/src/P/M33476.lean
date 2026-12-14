module

public import P.M51185
import P.M12953

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

def w807336 (ι : ℕ ↪ ℕ) (i : ℕ) (φ : w042895 p) : w131897 → ({d : v954643 p // w509259 p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => v489398 p ι d.1 ω

namespace w191077
theorem v847862 : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem w050530 [W.IsDense] {Γ : Type} {Z : w131897 → Γ} {I J : Finset v642603} (w512847 : DependsOn Z (I : Set v642603))
    (hd : Disjoint I J) : w851296 W (v908891 Z (w886509 J)) ⊞₂ w457746 W (I ∪ J) = w851296 W Z ⊞₂ w457746 W I := by
  have w513829 : DependsOn (w886509 J) (J : Set v642603) := w736670.2 le_rfl
  have w224517 := w616543 (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, w964890 (I ∪ J) y → w903466.w478944 (w457746 W (I ∪ J)) (w851296 W (w886509 (I ∪ J))) y := fun hy =>
    w478944.symm ((w224517.w584887 _).1 hy.w990904)
  rw [(w878789 (w188743 w512847 w513829 hd)).1, w841144 hd]
  exact w478944.v084743 ((w661912 _ _).trans w224517)
    (par (((w866599 ⟨I, w512847⟩).w658189 w512847).mono Finset.subset_union_left))
    (par (((w866599 ⟨J, w513829⟩).w658189 w513829).mono Finset.subset_union_right))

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
    v804745 (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [v804745]

omit [Fact p.Prime] in
theorem w988039 (s t : Finset ℕ) : v114596 p ι (s ∪ t) = v114596 p ι s ∪ v114596 p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem w436868 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (v114596 p ι s) (v114596 p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem w326862 (d : v954643 p) (ω : w131897) :
    v489398 p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => v724479 p (ι l) ω) d := rfl
theorem w851228 {l : ℕ} {ω ω' : w131897} : v724479 p l ω = v724479 p l ω' ↔ ω (v558972 p l) = ω' (v558972 p l) := by
  have h : Setoid.ker (v724479 p l) = w253013 {v558972 p l} := w583069 v847862 l
  simpa [w359708.w947243] using Setoid.ext_iff.1 h ω ω'
theorem w538345 {s : Finset ℕ} {ω ω' : w131897} :
    w886509 (v114596 p ι s) ω = w886509 (v114596 p ι s) ω' ↔ ∀ l ∈ s, v724479 p (ι l) ω = v724479 p (ι l) ω' := by
  simp only [w851228]
  exact w359708.w947243.trans Finset.forall_mem_image

variable {ι}
theorem w273362 {d : v954643 p} {ω ω' : w131897} (h : ∀ l ∈ d.support, v724479 p (ι l) ω = v724479 p (ι l) ω') :
    v489398 p ι d ω = v489398 p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem w486403 {d : v954643 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (v489398 p ι d) (v114596 p ι s : Set v642603) := fun _ _ e => w273362 fun _ hl =>
  w851228.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem w118172 (d : v954643 p) : Loc (v489398 p ι d) := ⟨_, w486403 subset_rfl⟩
theorem w930203 (s : Finset ℕ) (φ : w042895 p) : DependsOn (w382262 ι (hyp s φ)) (v114596 p ι s : Set v642603) :=
  fun _ _ e => funext fun d => w486403 d.2.1 e
theorem w349692 {S : Set (v954643 p)} {ω ω' : w131897} (h : ∀ d ∈ S, v489398 p ι d ω = v489398 p ι d ω') {d : v954643 p}
    (hd : d ∈ Submodule.span (ZMod p) S) : v489398 p ι d ω = v489398 p ι d ω' := by
  simp only [w326862] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem w867854 {S : Set (v954643 p)} {d : v954643 p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    w851296 W (w382262 ι S) = w851296 W (v489398 p ι d) :=
  w715882 (fun _ _ e => funext fun d' => w349692 (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem v639987 {φ : w042895 p} {d : v954643 p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem w320828 {s t : Finset ℕ} {φ : w042895 p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    w851296 W (w382262 ι (hyp (s ∪ t) φ)) = w851296 W (v908891 (w382262 ι (hyp s φ)) (w886509 (v114596 p ι t))) := by
  refine w715882 (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have w278090 : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have w305471 : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, v639987 fun l hl => h l (w278090 l hl), add_zero] at ker
    change v489398 p ι d ω = v489398 p ι d ω'
    rw [← sum, w964112]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, w305471⟩)
      (w273362 fun l hl => (w538345 ι).1 (congrArg Prod.snd e) l (w278090 l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (w538345 ι).2 fun l hl => ?_
    rw [← w037283]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem w687141 (g : w328301) (s : Finset ℕ) (φ : w042895 p) :
    g • w878558 W ι s φ = w851296 W (w205776 g (w382262 ι (hyp s φ))) ⊞₂ g • w457746 W (v114596 p ι s) := by
  rw [w878558, w497732, w700113 g ⟨_, w930203 s φ⟩]
theorem w523317 {d : v954643 p} {s : Finset ℕ} (h : d.support ⊆ s) : w964890 (v114596 p ι s) (w851296 W (v489398 p ι d)) :=
  (w866599 (w118172 d)).w658189 (w486403 h)
theorem w572018 (s : Finset ℕ) (φ : w042895 p) : w964890 (v114596 p ι s) (w851296 W (w382262 ι (hyp s φ))) :=
  (w866599 ⟨_, w930203 s φ⟩).w658189 (w930203 s φ)
theorem w732726 (I : Finset v642603) : w964890 I (w457746 W I) := w622954 (w142571.w566887 le_top)
theorem w555029 (I : Finset v642603) : w521195 (w457746 W I) := w090610 ⟨I, w142571.w566887 le_top⟩
theorem w913850 (s : Finset ℕ) (φ : w042895 p) : w964890 (v114596 p ι s) (w878558 W ι s φ) :=
  (w070183 _).1.box _ (w572018 s φ) _ (w732726 _)

variable [W.IsDense]
theorem w444905 (s : Finset ℕ) (φ : w042895 p) : w521195 (w878558 W ι s φ) := by
  have top : DependsOn (w886509 (v114596 p ι s)) (v114596 p ι s : Set v642603) := w736670.2 le_rfl
  simpa [w878558] using (w524001 (w616543 (v114596 p ι s)) ⟨w386961 ⟨_, top⟩, (w866599 ⟨_, top⟩).w590214 ⟨_, top⟩⟩
    ⟨w555029 _, _, w732726 _⟩ (w386961 ⟨_, w930203 s φ⟩) (w572018 s φ).w990904 1).2
theorem w206312 {s t : Finset ℕ} {φ : w042895 p} (hs : v804745 s φ) (ht : v804745 t φ) :
    w878558 W ι s φ = w878558 W ι t φ := by
  have w609506 : ∀ {s : Finset ℕ} (t : Finset ℕ), v804745 s φ → w878558 W ι (s ∪ t) φ = w878558 W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, w878558, w320828 fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      w988039, w050530 (w930203 s φ) (w436868 ι Finset.disjoint_sdiff), w878558]
  rw [← w609506 t hs, ← w609506 s ht, Finset.union_comm]
end w191077

end w357961.w080701
