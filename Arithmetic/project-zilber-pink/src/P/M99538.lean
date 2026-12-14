module

public import P.M05274

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w696799 w246748 w736061 w921064 w666990 H)
export _root_.w357961.w080701 (v287062 w450247 w546029 w864331 w246463 v090231)
export _root_.w357961.w080701 (w687699 w257700 w480470 w063844 w250976)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w666990
export _root_.w357961.w080701.w666990 (w231743 w902114)
end w357961.w534253.w357961.w080701.w666990
namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (comp)
end w357961.w534253.w357961.w080701.w369767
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

namespace w191077

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {ι : ℕ ↪ ℕ}

theorem v804745.mono {s t : Finset ℕ} {φ : w042895 p} (h : v804745 s φ) (hst : s ⊆ t) :
    v804745 t φ := fun l hl => h l fun hls => hl (hst hls)

theorem w081960 {φ : w042895 p} (h : w736061 p φ) :
    ∀ᶠ n in atTop, v804745 (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.2
  exact Filter.eventually_atTop.2 ⟨N, fun n hn l hl => hN l (by simp at hl; omega)⟩

private theorem w428758 {s : Finset ℕ} {φ : w042895 p} (h : v804745 s φ) :
    ∃ n, v804745 (Finset.range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))⟩

theorem v804745.w605775 {s : Finset ℕ} {φ : w042895 p} (h : v804745 s φ) (h₀ : φ ≠ 0) : w736061 p φ :=
  let ⟨n, hn⟩ := w428758 h
  ⟨h₀, Filter.eventually_atTop.2 ⟨n, fun m hm => hn m (by simpa using hm)⟩⟩

theorem w895506 (l : ℕ) : v804745 {l} (w864331 p l) := fun m hm => by
  simp_all [w864331]

def w380459 (W : w630197 p) (ι : ℕ ↪ ℕ) (φ : w042895 p) : W.M.F :=
  w878558 W ι (Finset.range (sInf {n | v804745 (Finset.range n) φ})) φ

theorem w236776 [W.IsDense] {s : Finset ℕ} {φ : w042895 p} (h : v804745 s φ) :
    w380459 W ι φ = w878558 W ι s φ := w206312 (Nat.sInf_mem (w428758 h)) h

theorem w470417 [W.IsDense] (l : ℕ) : w380459 W ι (w864331 p l) = w457746 W (v114596 p ι {l}) := by
  have h0 : w851296 W (w382262 ι (hyp {l} (w864331 p l))) = w851296 W (fun _ : w131897 => ()) := by
    refine w715882 (fun ω ω' _ => funext fun d => ?_) fun _ _ _ => rfl
    have hd : d.1 = 0 := Finsupp.ext fun m => by
      by_cases hm : m = l
      · subst hm; simpa [w864331] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h => hm (by simpa using d.2.1 h)
    simp [w382262, hd, v489398]
  rw [w236776 (w895506 l), w878558, h0, w246748, w305512]

theorem w880172 (l : ℕ) : w851296 W (v489398 p ι (e p l)) = w851296 W (w886509 (v114596 p ι {l})) := by
  refine w715882 (fun ω ω' h => ?_) fun ω ω' h => (w538345 ι).2 fun m hm => ?_
  · simpa [e, w037283] using (w538345 ι (s := {l})).1 h l (Finset.mem_singleton_self l)
  · simpa [Finset.mem_singleton.1 hm, e, w037283] using h

def w876644 (ι : ℕ ↪ ℕ) : w921064 p →* w328301 :=
  (w687699 p ι).comp (Subgroup.inclusion (show w921064 p ≤ w666990 (ZMod p) from fun _ h => h))

theorem w556733 (g : w921064 p) (d : v954643 p) : w205776 (w876644 ι g) (v489398 p ι d) = v489398 p ι (g.1 d) :=
  w257700 ι v847862 _ d

def v089970 (W : w630197 p) (ι : ℕ ↪ ℕ) : w696799 (w921064 p) W.M where
  hom := (W.act.v663963 (w876644 ι)).hom
  one := (W.act.v663963 (w876644 ι)).one
  mul := (W.act.v663963 (w876644 ι)).mul
  w553964 g := W.w610832 (w876644 ι g)

theorem w834028 (g : w921064 p) (y : W.M.F) : (v089970 W ι).w392085 g y = w876644 ι g • y := rfl

theorem w600299 {g : w666990 (ZMod p)} {n : ℕ} (hg : w666990.w231743 g n) {d : v954643 p} (hd : w509259 p n d) :
    w509259 p n (g.1 d) := by
  have hle : Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ)).comap
        ((g : v954643 p ≃ₗ[ZMod p] v954643 p) : v954643 p →ₗ[ZMod p] v954643 p) := by
    nth_rw 1 [Finsupp.supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ =>
      e ▸ Finset.coe_subset.2 (hg.2 l (Finset.mem_range.1 hl))
  exact Finset.coe_subset.1 (hle ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 hd)))

theorem w426725 [W.IsDense] (g : w921064 p) {φ : w042895 p} (hφ : w736061 p φ) :
    w876644 ι g • w380459 W ι φ = w380459 W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show w921064 p ≤ w666990 (ZMod p) from fun _ h => h)
  obtain ⟨n, hg, hg', hn⟩ := ((w666990.w902114 (inc g)).and
    ((w666990.w902114 (inc g⁻¹)).and (w081960 hφ))).exists
  have hn' : v804745 (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl => by
    have hfix : g.1.symm (Finsupp.single l 1) = Finsupp.single l 1 := hg'.1 l (by simpa using hl)
    simpa [hfix] using hn l hl
  rw [w236776 hn, w236776 hn', w687141, w878558,
    w280359 (g := w876644 ι g) (I := v114596 p ι (Finset.range n)) (w480470 ι v847862 hg)]
  congr 1
  refine w715882 (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun d => ?_)
  · have key := congrFun h ⟨g.1 d.1, w600299 hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (w556733 (ι := ι) g d.1)
    simp only [w382262, w205776, Function.comp] at key e ⊢
    rwa [e, e]
  · have key := congrFun h ⟨g.1.symm d.1, w600299 hg' d.2.1, d.2.2⟩
    have e := congrFun (w556733 (ι := ι) g (g.1.symm d.1))
    simp only [w382262, w205776, Function.comp, LinearEquiv.apply_symm_apply] at key e ⊢
    rwa [← e, ← e]

theorem w421762 {c : ZMod p} (hc : c ≠ 0) (φ : w042895 p) : w380459 W ι (c • φ) = w380459 W ι φ := by
  have hs : {n | v804745 (Finset.range n) (c • φ)} = {n | v804745 (Finset.range n) φ} := by
    ext n; simp [v804745, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by ext d; simp [hyp, hc]
  rw [w380459, w380459, hs, w878558, w878558, hh]

theorem w651216 {d : v954643 p} (hd : d ≠ 0) : w369767 (v489398 p ι d) :=
  w369767.comp (w063844 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))
    (w546029 (Equiv.funUnique Unit _))

theorem w291054 {d d' : v954643 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    w369767 (v908891 (v489398 p ι d) (v489398 p ι d')) :=
  w369767.comp (w063844 ι ![d, d'] h) (w546029 (finTwoArrowEquiv _))

theorem w103506 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    simpa [e] using And.intro (congrArg (· 0) hst) (congrArg (· 1) hst)

theorem w082407 {c : ZMod p} (hc : c ≠ 0) (E : w131897 → ZMod p) : w851296 W (fun ω => c * E ω) = w851296 W E :=
  w715882 (fun _ _ h => by simp only [h]) fun _ _ h => mul_left_cancel₀ hc h

theorem w044011 {d d' : v954643 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    w851296 W (v489398 p ι (d + d')) ⊞₂ w851296 W (v489398 p ι d') =
      w851296 W (v489398 p ι d) ⊞₂ w851296 W (v489398 p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (w878789 (w250976.1 (w291054 (ι := ι) h')).2.2).1,
    ← (w878789 (w250976.1 (w291054 (ι := ι) h)).2.2).1]
  refine w715882 (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
    simp only [v908891, Prod.mk.injEq, w964112] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩

variable [W.IsDense]

theorem w694717 {φ : w042895 p} (hφ : v804745 {0, 1} φ) {d : v954643 p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    w380459 W ι φ = w851296 W (v489398 p ι d) ⊞₂ w457746 W (v114596 p ι {0, 1}) := by
  have hsub : hyp {0, 1} φ ⊆ Submodule.span (ZMod p) {d} := by
    intro d' hd'
    have w554030 : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h => by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← w554030]; exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans w554030.symm⟩
  rw [w236776 hφ, w878558, w867854 hd hsub]

omit [W.IsDense] in
private theorem w703333 {n n' x y : W.M.F} (h : n ⊞₂ n' = 0) (hx : w903466.w478944 n n' x)
    (hy : w903466.w478944 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n) = ((x ⊞₂ y) ⊞₂ n) ⊞₂ n := by
  rw [← w903466.w478944.v084743 h (hx.box h (w216329 h)) hy, w661912 (x ⊞₂ n) y,
    ← w903466.w478944.v084743 h hy hx, w661912 y x]

theorem w118441 : w380459 W ι (w864331 p 0 + w864331 p 1) ⊞₂ w380459 W ι (w864331 p 1) =
    w380459 W ι (w864331 p 0) ⊞₂ w380459 W ι (w864331 p 1) := by
  have s0 : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s1 : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have w975141 : ((-1 : ZMod p) • e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_smul.trans s1) s0)
  have hA := w694717 (W := W) (ι := ι) (φ := w864331 p 0 + w864331 p 1) (fun l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [w864331, Ne.symm hl.1, Ne.symm hl.2]) ⟨w975141, by simp [w864331, e]⟩ fun a b h => ⟨a, by
      simp [w864331, e] at h
      rw [show b = -a by linear_combination h]
      module⟩
  have hB := w694717 (W := W) (ι := ι) (d := e p 0) ((w895506 1).mono (by simp))
    ⟨s0, by simp [w864331, e]⟩ fun a b h => ⟨a, by simp [w864331, e] at h; simp [h]⟩
  have hC := w694717 (W := W) (ι := ι) (d := e p 1) ((w895506 0).mono (by simp))
    ⟨s1, by simp [w864331, e]⟩ fun a b h => ⟨b, by simp [w864331, e] at h; simp [h]⟩
  have hi : LinearIndependent (ZMod p) ![(-1 : ZMod p) • e p 1, e p 0] := by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 w103506
  have w224517 := w616543 (W := W) (v114596 p ι {0, 1})
  have h := (w661912 _ _).trans w224517
  have par := fun {y : W.M.F} (hy : w964890 (v114596 p ι {0, 1}) y) =>
    w903466.w478944.symm ((w224517.w584887 _).1 hy.w990904)
  rw [hA, hB, hC, w703333 h (par (w523317 w975141)) (par (w523317 s0)),
    w703333 h (par (w523317 s1)) (par (w523317 s0)),
    w044011 hi, w246463, w082407 (neg_ne_zero.2 one_ne_zero)]

def w688782 (W : w630197 p) [W.IsDense] (ι : ℕ ↪ ℕ) : v287062 (v089970 W ι) where
  F d := w851296 W (v489398 p ι d)
  H := w380459 W ι
  w062493 g d _ := by rw [w834028, w700113 _ (w118172 d), w556733]
  w985462 g _ hφ := w426725 g hφ
  w306921 c d hc := by rw [w246463, w082407 hc]
  w524043 _ φ hc := w421762 hc φ
  mean := (w386961 (w118172 _)).v463997
  w224517 := by
    rw [w880172, w470417]
    exact w616543 _
  w365569 := (w878789 (w250976.1 (w291054 w103506)).2.2).2
  w748445 := by
    rw [w470417]
    exact w450247 (w436868 ι (by simp)) (w386961 (w118172 _))
      (w523317 Finsupp.support_single_subset) (w732726 _)
  w332361 := by
    rw [w470417, w470417]
    exact w450247 (w436868 ι (by simp)) (w555029 _) (w732726 _) (w732726 _)
  w357752 := w044011 w103506
  w958428 := w118441

end w191077

end w357961.w534253.w357961.w080701
