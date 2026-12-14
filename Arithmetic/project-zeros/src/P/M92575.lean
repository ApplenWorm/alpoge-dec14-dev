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
theorem w466190 (a : ℕ) (u v : w617383 p m) : w425505 a (-u) (w425505 a u v) = v := by
  simp [w965476, Finsupp.erase_neg]
def w519805 (a : ℕ) (u : w617383 p m) : w234091 p m :=
  ⟨{ w425505 a u with
      invFun := w425505 a (-u), left_inv := w466190 a u,
      right_inv := fun v => by simpa using w466190 a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change w425505 a u _ = _
      simp [w965476, Finsupp.single_eq_of_ne hl.ne]⟩
theorem w892202 (a : ℕ) (u v : w617383 p m) : (w519805 a u).1 v = v + v a • u.erase a := rfl
theorem w030014 (a : ℕ) (u u' : w617383 p m) : w519805 a (u + u') = w519805 a u * w519805 a u' :=
  Subtype.ext <| LinearEquiv.ext fun v => by
    simp [w892202, Finsupp.erase_add, smul_add]; abel
theorem w222168 (a : ℕ) : w519805 a (0 : w617383 p m) = 1 :=
  Subtype.ext <| LinearEquiv.ext fun v => by simp [w892202]
theorem w705900 {a : ℕ} {v : w617383 p m} : v ∈ hyp (1 : w234091 p m) a ↔ v a = 0 :=
  w804277.w528877
def w314679 (a : ℕ) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
  LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def w353116 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : w943200 p m :=
  v657442 (p ^ i • (v663444 a + s • v663444 b)) ⊔ v657442 (p ^ (i + 1) • v663444 b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
def a : w234091 p m →* w033884 (Ω.Sub Unit) := w886527 X.act
theorem w217645 (g : w234091 p m) {N : w943200 p m} (h : w480725 N) : X.a g • X.ζ N = X.ζ (v481252 g N) :=
  X.w163620 g N h
def w677758 (g : w234091 p m) (N : w816164 Ω) : w816164 Ω := N.map (X.act.w880008 g)
theorem w434651 (g : w234091 p m) (N : w816164 Ω) (D : ℕ) (t : (w702044 p)ˣ) :
    X.a g * w287216 (N.tor p D t) = w287216 ((X.w677758 g N).tor p D t) * X.a g :=
  (w644171 _ g _).trans (congrArg (w287216 · * X.a g) (Units.ext (N.w196339 _ _)))
theorem w046511 {g : w234091 p m} {N : w816164 Ω} {y : ℕ → ι → Ω.F} (h : w509634 N p y) :
    w509634 (X.w677758 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (w816164.v286093.v274980 _).2 (hD i)
theorem w515262 {A A' : w943200 p m} (hA : A.FG) (hA' : w415338 A') (h : IsCompl A A') :
    w560912.w880964 (X.ζ A) (X.ζ A') :=
  X.w727006.w224517 (.inl hA) (.inr hA') h
def w883369 {A A' : w943200 p m} (hA : A.FG) (hA' : w415338 A') (h : IsCompl A A') : w816164 Ω :=
  ⟨_, _, X.w515262 hA hA' h⟩
theorem w635643 {A A' N : w943200 p m} (hA : A.FG) (hA' : w415338 A') (h : IsCompl A A') (hN : w480725 N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.w883369 hA hA' h).w746031 (X.ζ N) :=
  X.w727006.w990904 hA hA' h hN e
theorem w470989 {N N' : w943200 p m} (h : w480725 N) (h' : w480725 N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' :=
  (X.w727006.w161072 h h' d).symm
private theorem w031225 {a : ℕ} {v w : w617383 p m} (w573381 : v a = 1) (hw : w a = 1) :
    (X.ζ (v657442 v)).v008408 = (X.ζ (v657442 w)).v008408 :=
  (X.w515262 (Submodule.fg_span_singleton v) (w804277.w079863 a)
    (w804277.w080881 w573381)).symm.v008408.trans
    (X.w515262 (Submodule.fg_span_singleton w) (w804277.w079863 a)
      (w804277.w080881 hw)).symm.v008408.symm
theorem w972567 {a : ℕ} {v : w617383 p m} (h : v a = 1) : (X.ζ (v657442 v)).v008408 = (X.ζ (v657442 (v663444 0))).v008408 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact X.w031225 h (by simp)
  exact (X.w031225 h (w := v663444 0 + v663444 a) (by simp [Finsupp.single_apply, ha])).trans
    (X.w031225 (a := 0) (by simp [Finsupp.single_apply, ha, ha.symm]) (by simp))
theorem w523976 (c : ℝ) : (X.ζ (v657442 (v663444 0))).v008408 {c} = 0 :=
  X.w727006.v570375 (.inl (Submodule.fg_span_singleton _)) (fun h0 => by
    have e := X.w727006.w802354 (N := v657442 (v663444 0)) (Submodule.fg_span_singleton _)
    have l : w339841 (v642264 (v663444 0 : w617383 p m) (m + 1)) ⊥ = _ := w573973 (w601781 1 0) le_rfl
    simp [v642264] at l
    simp [h0, l] at e
    exact e.elim X.w727006.pos.ne' (by positivity)) c
theorem w957648 : ∃ C : w420018 (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (v657442 (v663444 l))).step c ∧
      C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c := by
  obtain ⟨C, h, -⟩ := (X.w727006.w143768 1).w957648
  exact ⟨C, h⟩
def C : w420018 (ℕ → ℝ) (Ω.Sub Unit) := X.w957648.choose
def _root_.w357961.w560388.v957874 (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem w863860 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (v657442 (v663444 l))).step c :=
  (X.w957648.choose_spec l c).1
private theorem w826471 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.w957648.choose_spec l c).2
private theorem w835247 (a : ℕ) : w509382 X.C fun x => x a :=
  ⟨measurable_pi_apply a, w960171.w095080 _ (measurable_pi_apply a) (X.w863860 a)⟩
private theorem w325211 : v957874 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem w965969 (a : ℕ) : v957874 (Finsupp.single a 1) = fun x => x a :=
  funext fun x => by simp [v957874]
private theorem w411955 (k k' : ℕ →₀ ℤ) : v957874 (k + k') = v957874 k + v957874 k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring
private theorem w336226 (c : ℤ) (k : ℕ →₀ ℤ) : v957874 (c • k) = fun x => c * v957874 k x :=
  funext fun x => by simp [v957874, Finsupp.sum_smul_index, Finsupp.mul_sum, mul_assoc]
private theorem w661022 (k : ℕ →₀ ℤ) : v957874 (-k) = -v957874 k :=
  funext fun x => by simp [v957874, Finsupp.sum_neg_index, Finsupp.sum]
theorem w486091 (k : ℕ →₀ ℤ) : w509382 X.C (v957874 k) := by
  induction k using Finsupp.induction_linear with
  | zero => rw [w325211]; exact ⟨measurable_zero, .zero⟩
  | add k k' h h' => rw [w411955]; exact h.add h'
  | single a c =>
    rw [← Finsupp.smul_single_one, w336226]; exact (w965969 a ▸ X.w835247 a).mul c
def v945348 (k : ℕ →₀ ℤ) : w816164 Ω := w094551 (X.w486091 k)
def w110838 (a : ℕ) : w816164 Ω := X.v945348 (Finsupp.single a 1)
private theorem w330332 {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : v957874 k = f)
    (hf : w509382 X.C f) : X.v945348 k = w094551 hf := by
  subst e; rfl
private theorem w316189 (a : ℕ) :
    X.w110838 a = X.w883369 (Submodule.fg_span_singleton (v663444 a)) (w804277.w079863 a)
      (w804277.w080881 (by simp)) :=
  (X.w330332 (w965969 a) (X.w835247 a)).trans (w631184 _ (X.w863860 a) (X.w826471 a))
private theorem w662417 (k k' : ℕ →₀ ℤ) :
    (X.v945348 (k + k')).up = (X.v945348 k).up ⊞₂ (X.v945348 k').up ∧
      (X.v945348 (k + k')).w807418 = (X.v945348 k).w807418 ⊞₂ (X.v945348 k').w807418 := by
  have h : (X.w486091 (k + k')).mem.toLp _ =
      (X.w486091 k).mem.toLp _ + (X.w486091 k').mem.toLp _ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, w411955]
  exact ⟨(congrArg X.C.w499190 h).trans (X.C.w246466 _ _),
    (congrArg (X.C.w499190 <| - ·) h).trans ((congrArg X.C.w499190 (neg_add _ _)).trans (X.C.w246466 _ _))⟩
private theorem w003283 : (X.v945348 0).up = 0 ∧ (X.v945348 0).w807418 = 0 := by
  have h : (X.w486091 0).mem.toLp _ = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.2 ((MemLp.coeFn_toLp _).trans (by rw [w325211]))
  exact ⟨(congrArg X.C.w499190 h).trans X.C.w020489,
    (congrArg (X.C.w499190 <| - ·) h).trans ((congrArg X.C.w499190 neg_zero).trans X.C.w020489)⟩
theorem w778701 (a : ℕ) : (X.w110838 a).up = X.ζ (v657442 (v663444 a)) := congrArg w816164.up (X.w316189 a)
theorem w198644 (a : ℕ) : (X.w110838 a).w807418 = X.ζ (hyp 1 a) := congrArg w816164.w807418 (X.w316189 a)
private theorem w665844 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.v945348 k).up = X.ζ (w804277.co p m s) ∧
      (X.v945348 k).w807418 = X.ζ (w804277.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext fun l => by simp [hk]
    simp [X.w003283, X.w727006.bot, X.w727006.top]
  | insert a s ha ih =>
    obtain ⟨u, d⟩ := ih (k := k - Finsupp.single a 1) fun l => by
      simp [hk, Finsupp.single_apply]; split_ifs <;> simp_all
    have w := X.w662417 (k - Finsupp.single a 1) (Finsupp.single a 1)
    have cd :
        Codisjoint (w804277.co p m (s : Set ℕ)ᶜ) (w804277.co p m {a}ᶜ) := by
      rw [codisjoint_iff, ← Finsupp.supported_union, ← Set.compl_inter,
        Set.inter_singleton_eq_empty.2 ha, Set.compl_empty, Finsupp.supported_univ]
    rw [sub_add_cancel, u, d, show X.v945348 (Finsupp.single a 1) = X.w110838 a from rfl, w778701, w198644, v657442,
      w804277.w414776, w804277.w978653,
      X.w727006.w161072 (.inl (w804277.w705636 s))
        (.inl (by simpa using w804277.w705636 {a}))
        (Finsupp.disjoint_supported_supported (Set.disjoint_singleton_right.2 ha)),
      X.w727006.w480590 (.inr (w804277.w014114 (by simp)))
        (.inr (w804277.w014114 (by simp))) cd,
      ← Finsupp.supported_union, ← Finsupp.supported_inter, ← Set.compl_union, Set.union_singleton,
      ← Finset.coe_insert] at w
    exact w
theorem w646789 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.v945348 k).up = X.ζ (w796965 p m k 1) ∧ (X.v945348 k).w807418 = X.ζ (w796965 p m k 0) := by
  have e1 : {l | k l = 1} = (s : Set ℕ) := by ext l; by_cases l ∈ s <;> simp [hk, *]
  have e0 : {l | k l = 0} = (s : Set ℕ)ᶜ := by ext l; by_cases l ∈ s <;> simp [hk, *]
  rw [w796965, w796965, e1, e0]
  exact X.w665844 s hk
theorem w571133 : X.v836415 0 = X.w110838 0 := by
  rw [w316189]; exact w816164.ext (by simp [w248723.v836415, w248723.w883369]) rfl
theorem w439379 (k : ℕ →₀ ℤ) : X.v945348 (-k) = (X.v945348 k).v480196 := by
  have h : (X.w486091 (-k)).mem.toLp _ = -(X.w486091 k).mem.toLp _ := by
    rw [← MemLp.toLp_neg, MemLp.toLp_eq_toLp_iff, w661022]
  exact w816164.ext (congrArg X.C.w499190 h)
    ((congrArg (X.C.w499190 <| - ·) h).trans (congrArg X.C.w499190 (neg_neg _)))
theorem w929397 (k k' : ℕ →₀ ℤ) : (X.v945348 k).w746031 (X.v945348 k').up ∧ (X.v945348 k).w746031 (X.v945348 k').w807418 :=
  ⟨X.C.w104392 _ _, X.C.w104392 _ _⟩
private theorem w773455 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((w804277.co p m {l | k l = c}).FG ∧ w415338 (w804277.co p m {l | k l = c}ᶜ)) ∧
    (X.v945348 (w804277.v777704 k c)).up = X.ζ (w804277.co p m {l | k l = c}) ∧
      (X.v945348 (w804277.v777704 k c)).w807418 = X.ζ (w804277.co p m {l | k l = c}ᶜ) := by
  have fin : {l | k l = c}.Finite :=
    k.finite_support.subset fun l (h : k l = c) => Function.mem_support.2 (h ▸ hc)
  obtain ⟨u, d⟩ := X.w665844 fin.toFinset (k := w804277.v777704 k c) fun l => by
    simp [w804277.w897848 k hc]
  rw [fin.coe_toFinset] at u d
  exact ⟨⟨fin.coe_toFinset ▸ w804277.w705636 _,
    w804277.w014114 (by simpa using fin)⟩, u, d⟩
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
theorem w834862 {k : ℕ →₀ ℤ} {N : w943200 p m} (h : w480725 N) (e : w735106 k N) :
    (X.v945348 k).w746031 (X.ζ N) := by
  have mem : ∀ c, w804277.v777704 k c ∈ X.w464648 (X.ζ N) := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [w804277.w442990]; exact zero_mem _
    obtain ⟨⟨fg, cof⟩, u, d⟩ := X.w773455 k hc
    change w560912.w746031 (X.v945348 _).up (X.v945348 _).w807418 _
    rw [u, d]
    exact X.w727006.w990904 fg cof (w804277.w881579 _) h
      (w804277.w828692 e c)
  rw [← w804277.w963056 k subset_rfl]
  show _ ∈ X.w464648 (X.ζ N)
  exact sum_mem fun c _ => zsmul_mem (mem c) c
theorem w533742 (k k' : ℕ →₀ ℤ) (f : ℝ → w702044 p) : (X.v945348 k).w697109 ((X.v945348 k').v688623 f) :=
  w816164.w961386 (X.w929397 k k').1 (X.w929397 k k').2 f
private def w246775 (g : w234091 p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.w677758 g (X.v945348 q.1) = X.v945348 q.2}
  zero_mem' :=
    w816164.ext ((congrArg (X.act.w392085 g) X.w003283.1).trans ((X.act.w401747 g).trans X.w003283.1.symm))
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
  show X.w677758 g _ = _
  rcases eq_or_ne c 0 with rfl | hc
  · rw [w804277.w442990, w804277.w442990]; exact (X.w246775 g).zero_mem
  obtain ⟨⟨f, cf⟩, u, d⟩ := X.w773455 k hc
  obtain ⟨-, u', d'⟩ := X.w773455 k' hc
  refine w816164.ext ?_ ?_
  · change X.act.w392085 g _ = _
    rw [u, u', X.w163620 g _ (.inl f)]
    exact congrArg X.ζ (h c)
  · change X.act.w392085 g _ = _
    rw [d, d', X.w163620 g _ (.inr cf), w804277.w875545, w804277.w875545]
    simp only [v481252, Submodule.map_iSup]
    exact congrArg X.ζ (iSup_congr fun c' => h c')
theorem w684678 {g : w234091 p m} {k k' : ℕ →₀ ℤ} (h : w161170 g k k') : X.w677758 g (X.v945348 k) = X.v945348 k' := by
  have e : ((k, k') : _ × _) = ∑ c ∈ k.frange ∪ k'.frange,
      c • (w804277.v777704 k c, w804277.v777704 k' c) :=
    Prod.ext (by simp [Prod.fst_sum, w804277.w963056 k Finset.subset_union_left])
      (by simp [Prod.snd_sum, w804277.w963056 k' Finset.subset_union_right])
  have : (k, k') ∈ X.w246775 g := by
    rw [e]; exact sum_mem fun c _ => zsmul_mem (X.w659082 h c) c
  exact this
theorem w456032 {g : w234091 p m} (h : v481252 g (hyp 1 0) = hyp 1 0) {u : w617383 p m}
    (hu : g.1 (v663444 0) = v663444 0 + u.erase 0) (v : w617383 p m) :
    X.w677758 g (X.v836415 v) = X.v836415 (u + g.1 (v.erase 0)) := by
  have m0 : (g.1 (v.erase 0)) 0 = 0 :=
    w705900.1 (h ▸ (Submodule.mem_map_of_mem (w705900.2 (by simp)) :
      g.1 (v.erase 0) ∈ v481252 g (hyp 1 0)))
  refine w816164.ext ?_ ((X.w163620 g _ (.inr (w804277.w079863 0))).trans (congrArg X.ζ h))
  show X.act.w392085 g (X.ζ (.span _ {_})) = X.ζ (.span _ {_})
  rw [X.w163620 g _ (.inl (Submodule.fg_span_singleton _)), v481252, Submodule.map_span,
    Set.image_singleton]
  congr 3
  rw [LinearEquiv.coe_toLinearMap, map_add, hu, Finsupp.erase_add, add_assoc]
  congr 2
  ext l
  rcases eq_or_ne l 0 with rfl | hl <;> simp [*]
theorem w147110 (v : w617383 p m) {N : w943200 p m} (h : w480725 N) (hN : N ≤ hyp 1 0) :
    (X.v836415 v).w746031 (X.ζ N) :=
  X.w727006.w943628 (Submodule.fg_span_singleton _) (w804277.w079863 0)
    (w804277.w080881 (by simp)) h (.inr hN)
variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem w278568 (h : w509634 (X.v945348 k) p y) (h' : w509634 (X.v945348 k') p y) : w509634 (X.v945348 (k + k')) p y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.w330332 (w411955 k k') ((X.w486091 k).add (X.w486091 k')) ▸ w561151 _ _ (hD.1 i) (hD.2 i)⟩
theorem w526364 (h : w509634 (X.v945348 k) p y) : w509634 (X.v945348 (-k)) p y := X.w439379 k ▸ h.v480196
theorem w932938 (h : w509634 (X.v945348 k) p y) (h' : w509634 (X.v945348 k') p y) (t : ι → (w702044 p)ˣ) :
    w249114 p (fun D i => w287216 ((X.v945348 (k + k')).tor p D (t i)) • y D i)
      fun D i => w287216 ((X.v945348 k).tor p D (t i) * (X.v945348 k').tor p D (t i)) • y D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.w330332 (w411955 k k') ((X.w486091 k).add (X.w486091 k')) ▸
      w950161 _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem w089411 {y : Ω.F} (e : ℕ)
    (h : w509634 (X.v945348 ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    w509634 (X.v945348 k) p fun _ (_ : Unit) => y := by
  have he : v957874 ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * v957874 k x := by
    rw [w336226]; push_cast; rfl
  obtain ⟨c, hc⟩ := h
  refine ⟨c * p ^ e, (((tendsto_sub_atTop_nat e).eventually hc).and (eventually_ge_atTop e)).mono
    fun D hD => ?_⟩
  rw [← Nat.sub_add_cancel hD.2]
  exact fun _ => w546948 _ (Fact.out : p.Prime).ne_zero e
    (X.w330332 he ((X.w486091 k).mul _) ▸ hD.1 ())
end w248723

end w357961.w560388
