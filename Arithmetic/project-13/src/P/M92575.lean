module

public import P.M61352
public import P.M44548
import P.M12741
import P.M28404
import P.M64333

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701

section Modules
variable {p m : ℕ}
abbrev v657442 (v : w617383 p m) : w943200 p m := Submodule.span _ {v}
def w796965 (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : w943200 p m := Finsupp.supported _ _ {l | k l = c}
def w161170 (g : w234091 p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, v481252 g (w796965 p m k c) = w796965 p m k' c
def w735106 (k : ℕ →₀ ℤ) (N : w943200 p m) : Prop := N = ⨆ c, N ⊓ w796965 p m k c
def w425505 (a : ℕ) (u : w617383 p m) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem w965476 (a : ℕ) (u v : w617383 p m) : w425505 a u v = v + v a • u.erase a := rfl
theorem w466190 (a : ℕ) (u v : w617383 p m) : w425505 a (-u) (w425505 a u v) = v := by simp [w965476]
def w519805 (a : ℕ) (u : w617383 p m) : w234091 p m :=
  ⟨{ w425505 a u with
      invFun := w425505 a (-u), left_inv := w466190 a u, right_inv := fun v => by simpa using w466190 a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change w425505 a u _ = _
      simp [w965476, Finsupp.single_eq_of_ne hl.ne]⟩
theorem w892202 (a : ℕ) (u v : w617383 p m) : (w519805 a u).1 v = v + v a • u.erase a := rfl
theorem w030014 (a : ℕ) (u u' : w617383 p m) : w519805 a (u + u') = w519805 a u * w519805 a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (w519805 a u).1 ((w519805 a u').1 v)
  simp only [w892202, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem w222168 (a : ℕ) : w519805 a (0 : w617383 p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [w892202])
theorem w705900 {a : ℕ} {v : w617383 p m} : v ∈ hyp (1 : w234091 p m) a ↔ v a = 0 := w804277.w528877
def w314679 (a : ℕ) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def w353116 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : w943200 p m := v657442 (p ^ i • (v663444 a + s • v663444 b)) ⊔ v657442 (p ^ (i + 1) • v663444 b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
def a : w234091 p m →* w033884 (Ω.Sub Unit) := w886527 X.act
theorem w217645 (g : w234091 p m) {N : w943200 p m} (h : w480725 N) : X.a g • X.ζ N = X.ζ (v481252 g N) := X.w163620 g N h
def w677758 (g : w234091 p m) (N : w816164 Ω) : w816164 Ω := N.map (X.act.w880008 g)
theorem w434651 (g : w234091 p m) (N : w816164 Ω) (D : ℕ) (t : (w702044 p)ˣ) :
    X.a g * w287216 (N.tor p D t) = w287216 ((X.w677758 g N).tor p D t) * X.a g := by
  rw [a, w644171, N.w383202 (X.act.w880008 g)]; rfl
theorem w046511 {g : w234091 p m} {N : w816164 Ω} {y : ℕ → ι → Ω.F} (h : w509634 N p y) :
    w509634 (X.w677758 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (w816164.v286093.v274980 (X.act.w880008 g)).2 (hD i)

theorem w515262 {A A' : w943200 p m} (hA : A.FG) (hA' : w415338 A') (h : IsCompl A A') : w560912.w880964 (X.ζ A) (X.ζ A') :=
  X.w727006.tow199202.w224517 (.inl hA) (.inr hA') h
def w883369 {A A' : w943200 p m} (hA : A.FG) (hA' : w415338 A') (h : IsCompl A A') : w816164 Ω := ⟨_, _, X.w515262 hA hA' h⟩
theorem w635643 {A A' N : w943200 p m} (hA : A.FG) (hA' : w415338 A') (h : IsCompl A A') (hN : w480725 N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.w883369 hA hA' h).w746031 (X.ζ N) := X.w727006.tow199202.w990904 hA hA' h hN e
theorem w470989 {N N' : w943200 p m} (h : w480725 N) (h' : w480725 N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.w727006.tow199202.w161072 h h' d).symm
private theorem w031225 {a : ℕ} {v w : w617383 p m} (w573381 : v a = 1) (hw : w a = 1) :
    (X.ζ (v657442 v)).v008408 = (X.ζ (v657442 w)).v008408 := by
  have w224517 := fun {v : w617383 p m} (h : v a = 1) =>
    X.w515262 (Submodule.fg_span_singleton v) (w804277.w079863 a) (w804277.w080881 h)
  rw [(w224517 w573381).symm.v008408, (w224517 hw).symm.v008408]
theorem w972567 {a : ℕ} {v : w617383 p m} (h : v a = 1) : (X.ζ (v657442 v)).v008408 = (X.ζ (v657442 (v663444 0))).v008408 := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.w031225 h (by simp)
  · exact (X.w031225 (w := v663444 0 + v663444 a) h (by simp [ne])).trans (X.w031225 (a := 0) (by simp [ne]) (by simp))
theorem w523976 (c : ℝ) : (X.ζ (v657442 (v663444 0))).v008408 {c} = 0 := by
  have fg : (v657442 (v663444 0 : w617383 p m)).FG := Submodule.fg_span_singleton _
  refine X.w727006.v570375 (.inl fg) (fun h0 => ?_) c
  have len : w339841 (v657442 (v663444 0 : w617383 p m)) ⊥ = (m + 1 : ℕ) := by
    rw [v657442, ← w103036]
    exact w573973 (w601781 1 0) le_rfl
  have sq := X.w727006.tow199202.w802354 fg
  rw [h0, len, w986523, zero_pow two_ne_zero] at sq
  exact (mul_pos X.w727006.pos (by positivity)).ne sq

theorem w957648 : ∃ C : w420018 (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (v657442 (v663444 l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.w727006.tow199202.w143768 1).w957648.imp fun _ h => h.1
def C : w420018 (ℕ → ℝ) (Ω.Sub Unit) := X.w957648.choose
def _root_.w357961.w560388.v957874 (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem w863860 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (v657442 (v663444 l))).step c :=
  (X.w957648.choose_spec l c).1
private theorem w826471 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.w957648.choose_spec l c).2
private theorem w325211 : v957874 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem w965969 (a : ℕ) : v957874 (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [v957874]
private theorem w411955 (k k' : ℕ →₀ ℤ) : v957874 (k + k') = v957874 k + v957874 k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem w336226 (c : ℤ) (k : ℕ →₀ ℤ) : v957874 (c • k) = fun x => c * v957874 k x := by
  funext x
  rw [v957874, Finsupp.sum_smul_index' (by simp), v957874, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem w661022 (k : ℕ →₀ ℤ) : v957874 (-k) = -v957874 k := by
  funext x
  simpa using congrFun (w336226 (-1) k) x
theorem w486091 (k : ℕ →₀ ℤ) : w509382 X.C (v957874 k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (w960171.w095080 X.C (measurable_pi_apply l) (X.w863860 l)).const_mul _⟩
def v945348 (k : ℕ →₀ ℤ) : w816164 Ω := w094551 (X.w486091 k)
def w110838 (a : ℕ) : w816164 Ω := X.v945348 (Finsupp.single a 1)
private theorem w330332 {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : v957874 k = f) (hf : w509382 X.C f) : X.v945348 k = w094551 hf := by
  subst e
  rfl
private theorem w316189 (a : ℕ) :
    X.w110838 a = X.w883369 (Submodule.fg_span_singleton (v663444 a)) (w804277.w079863 a) (w804277.w080881 (by simp)) :=
  (X.w330332 (w965969 a) (w965969 a ▸ X.w486091 _)).trans (w631184 _ (X.w863860 a) (X.w826471 a))
private theorem w662417 (k k' : ℕ →₀ ℤ) :
    (X.v945348 (k + k')).up = (X.v945348 k).up ⊞₂ (X.v945348 k').up ∧ (X.v945348 (k + k')).w807418 = (X.v945348 k).w807418 ⊞₂ (X.v945348 k').w807418 := by
  rw [X.w330332 (w411955 k k') ((X.w486091 k).add (X.w486091 k'))]
  have e := (X.w486091 k).mem.toLp_add (X.w486091 k').mem
  exact ⟨(congrArg X.C.w499190 e).trans (X.C.w246466 _ _),
    (congrArg (fun f => X.C.w499190 (-f)) e).trans ((congrArg X.C.w499190 (neg_add _ _)).trans (X.C.w246466 _ _))⟩
private theorem w003283 : (X.v945348 0).up = 0 ∧ (X.v945348 0).w807418 = 0 := by
  rw [X.w330332 w325211 ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.w020489, (congrArg X.C.w499190 neg_zero).trans X.C.w020489⟩
theorem w778701 (a : ℕ) : (X.w110838 a).up = X.ζ (v657442 (v663444 a)) := congrArg w816164.up (X.w316189 a)
theorem w198644 (a : ℕ) : (X.w110838 a).w807418 = X.ζ (hyp 1 a) := congrArg w816164.w807418 (X.w316189 a)
private theorem w665844 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.v945348 k).up = X.ζ (w804277.co p m s) ∧ (X.v945348 k).w807418 = X.ζ (w804277.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [w804277.co, X.w727006.bot, X.w727006.top] using X.w003283
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, w807418⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.w662417 _ _).1, (X.w662417 _ _).2, up, w807418, ← w110838, w778701, w198644, v657442, w804277.w414776, w804277.w978653,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [w804277.co, w804277.co, w804277.co, Finsupp.supported_union]
      exact X.w727006.tow199202.w161072 (.inl (by simpa using w804277.w705636 {a})) (.inl (w804277.w705636 s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [w804277.co, w804277.co, w804277.co, Finsupp.supported_inter]
      exact X.w727006.tow199202.w480590 (.inr (w804277.w014114 (by simp))) (.inr (w804277.w014114 (by simp)))
        ((w804277.w881579 {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem w646789 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.v945348 k).up = X.ζ (w796965 p m k 1) ∧ (X.v945348 k).w807418 = X.ζ (w796965 p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [w796965, w796965, one, zero]
  exact X.w665844 s hk
theorem w571133 : X.v836415 0 = X.w110838 0 := w816164.ext (by simp [w778701, v836415]) (X.w198644 0).symm
theorem w439379 (k : ℕ →₀ ℤ) : X.v945348 (-k) = (X.v945348 k).v480196 := by
  rw [X.w330332 (w661022 k) ⟨(X.w486091 k).w766448.neg, (X.w486091 k).mem.neg⟩]
  have e := (X.w486091 k).mem.toLp_neg
  exact w816164.ext (congrArg X.C.w499190 e) ((congrArg (fun f => X.C.w499190 (-f)) e).trans (congrArg X.C.w499190 (neg_neg _)))
theorem w929397 (k k' : ℕ →₀ ℤ) : (X.v945348 k).w746031 (X.v945348 k').up ∧ (X.v945348 k).w746031 (X.v945348 k').w807418 :=
  ⟨X.C.w104392 _ _, X.C.w104392 _ _⟩
private theorem w773455 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((w804277.co p m {l | k l = c}).FG ∧ w415338 (w804277.co p m {l | k l = c}ᶜ)) ∧
    (X.v945348 (w804277.v777704 k c)).up = X.ζ (w804277.co p m {l | k l = c}) ∧
      (X.v945348 (w804277.v777704 k c)).w807418 = X.ζ (w804277.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨w804277.w705636 _, w804277.w014114 (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.w665844 _ fun l => by simp only [w804277.w897848 k hc, mem]⟩
private def w464648 (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.v945348 k).w746031 z}
  zero_mem' := by
    change w560912.w746031 _ _ z
    rw [X.w003283.1, X.w003283.2]
    exact fun a => by simp [w560912.w911999]
  add_mem' {k k'} h h' := by
    change w560912.w746031 _ _ z
    rw [(X.w662417 k k').1, (X.w662417 k k').2]
    exact (X.v945348 k').w224517.w271414 (X.v945348 k).w224517 (X.w929397 k' k).1 (X.w929397 k' k).2 h' h
  neg_mem' {k} h := by
    change (X.v945348 (-k)).w746031 z
    rw [w439379]
    exact w560912.w746031.symm h
theorem w834862 {k : ℕ →₀ ℤ} {N : w943200 p m} (h : w480725 N) (e : w735106 k N) : (X.v945348 k).w746031 (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • w804277.v777704 k c ∈ X.w464648 (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, w807418⟩ := X.w773455 k (Finsupp.mem_frange.1 hc).1
    change w560912.w746031 _ _ _
    rw [up, w807418]
    exact X.w635643 fg cof (w804277.w881579 _) h (w804277.w828692 e c)) c
  rwa [w804277.w963056 k subset_rfl] at mem
theorem w533742 (k k' : ℕ →₀ ℤ) (f : ℝ → w702044 p) : (X.v945348 k).w697109 ((X.v945348 k').v688623 f) :=
  w816164.w961386 (X.w929397 k k').1 (X.w929397 k k').2 f
private def w246775 (g : w234091 p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.w677758 g (X.v945348 q.1) = X.v945348 q.2}
  zero_mem' := w816164.ext ((congrArg (X.act.w392085 g) X.w003283.1).trans ((X.act.w401747 g).trans X.w003283.1.symm))
    ((congrArg (X.act.w392085 g) X.w003283.2).trans ((X.act.w401747 g).trans X.w003283.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.w677758 g N = N' → X.act.w392085 g N.up = N'.up := congrArg w816164.up
    have w807418 : ∀ {N N'}, X.w677758 g N = N' → X.act.w392085 g N.w807418 = N'.w807418 := congrArg w816164.w807418
    refine w816164.ext ?_ ?_
    · change X.act.w392085 g (X.v945348 (q.1 + q'.1)).up = (X.v945348 (q.2 + q'.2)).up
      rw [(X.w662417 _ _).1, (X.w662417 _ _).1, X.act.w939713, up h, up h']
    · change X.act.w392085 g (X.v945348 (q.1 + q'.1)).w807418 = (X.v945348 (q.2 + q'.2)).w807418
      rw [(X.w662417 _ _).2, (X.w662417 _ _).2, X.act.w939713, w807418 h, w807418 h']
  neg_mem' {q} h := by
    change X.w677758 g (X.v945348 (-q.1)) = X.v945348 (-q.2)
    rw [w439379, w439379]
    exact congrArg w816164.v480196 h
private theorem w659082 {g : w234091 p m} {k k' : ℕ →₀ ℤ} (h : w161170 g k k') (c : ℤ) :
    (w804277.v777704 k c, w804277.v777704 k' c) ∈ X.w246775 g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [w804277.w442990, w804277.w442990]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, w807418⟩ := X.w773455 k hc
  obtain ⟨-, up', w573091⟩ := X.w773455 k' hc
  have off : v481252 g (w804277.co p m {l | k l = c}ᶜ) = w804277.co p m {l | k' l = c}ᶜ := by
    rw [w804277.w875545, w804277.w875545, v481252, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine w816164.ext ?_ ?_
  · change X.act.w392085 g (X.v945348 (w804277.v777704 k c)).up = (X.v945348 (w804277.v777704 k' c)).up
    rw [up, up', X.w163620 g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.w392085 g (X.v945348 (w804277.v777704 k c)).w807418 = (X.v945348 (w804277.v777704 k' c)).w807418
    rw [w807418, w573091, X.w163620 g _ (.inr cof), off]
theorem w684678 {g : w234091 p m} {k k' : ℕ →₀ ℤ} (h : w161170 g k k') : X.w677758 g (X.v945348 k) = X.v945348 k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (w804277.v777704 k c, w804277.v777704 k' c) ∈ X.w246775 g :=
    sum_mem fun c _ => zsmul_mem (X.w659082 h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (w804277.v777704 k c, w804277.v777704 k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (w804277.w963056 k Finset.subset_union_left))
      (Prod.snd_sum.trans (w804277.w963056 k' Finset.subset_union_right))
  rwa [e] at mem
theorem w456032 {g : w234091 p m} (h : v481252 g (hyp 1 0) = hyp 1 0) {u : w617383 p m} (hu : g.1 (v663444 0) = v663444 0 + u.erase 0)
    (v : w617383 p m) : X.w677758 g (X.v836415 v) = X.v836415 (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    w705900.1 (h.le (Submodule.mem_map_of_mem (w705900.2 Finsupp.erase_same)))
  have e : g.1 (v663444 0 + v.erase 0) = v663444 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine w816164.ext ?_ ?_
  · refine (X.w163620 g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [v481252, Submodule.map_span, Set.image_singleton]
    exact congrArg v657442 e
  · exact (X.w163620 g _ (.inr (w804277.w079863 0))).trans (congrArg X.ζ h)
theorem w147110 (v : w617383 p m) {N : w943200 p m} (h : w480725 N) (hN : N ≤ hyp 1 0) : (X.v836415 v).w746031 (X.ζ N) :=
  X.w727006.tow199202.w943628 (Submodule.fg_span_singleton _) (w804277.w079863 0) (w804277.w080881 (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem w278568 (h : w509634 (X.v945348 k) p y) (h' : w509634 (X.v945348 k') p y) : w509634 (X.v945348 (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.w330332 (w411955 k k') ((X.w486091 k).add (X.w486091 k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => w561151 _ _ (hD.1 i) (hD.2 i)⟩
theorem w526364 (h : w509634 (X.v945348 k) p y) : w509634 (X.v945348 (-k)) p y := X.w439379 k ▸ h.v480196
theorem w932938 (h : w509634 (X.v945348 k) p y) (h' : w509634 (X.v945348 k') p y) (t : ι → (w702044 p)ˣ) :
    w249114 p (fun D i => w287216 ((X.v945348 (k + k')).tor p D (t i)) • y D i)
      fun D i => w287216 ((X.v945348 k).tor p D (t i) * (X.v945348 k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.w330332 (w411955 k k') ((X.w486091 k).add (X.w486091 k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    w950161 _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem w089411 {y : Ω.F} (e : ℕ) (h : w509634 (X.v945348 ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    w509634 (X.v945348 k) p fun _ (_ : Unit) => y := by
  have w004690 : v957874 ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * v957874 k x := by
    rw [w336226]
    norm_cast
  rw [X.w330332 w004690 ((X.w486091 k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact w546948 _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end w248723

end w357961.w560388
