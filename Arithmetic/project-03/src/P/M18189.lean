module

public import P.M33476

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w080701
open w903466 v767560
namespace w191077
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {ι : ℕ ↪ ℕ}

theorem v804745.mono {s t : Finset ℕ} {φ : w042895 p} (h : v804745 s φ) (hst : s ⊆ t) : v804745 t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem w081960 {φ : w042895 p} (h : w736061 p φ) : ∀ᶠ n in atTop, v804745 (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => w895865.2
theorem v804745.w605775 {s : Finset ℕ} {φ : w042895 p} (h : v804745 s φ) (h₀ : φ ≠ 0) : w736061 p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem w895506 (l : ℕ) : v804745 {l} (w864331 p l) := fun m hm => by
  simp [w864331, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def w380459 (W : w630197 p) (ι : ℕ ↪ ℕ) (φ : w042895 p) : W.M.F :=
  w878558 W ι (Finset.range (sInf {n | v804745 (Finset.range n) φ})) φ
theorem w236776 [W.IsDense] {s : Finset ℕ} {φ : w042895 p} (h : v804745 s φ) : w380459 W ι φ = w878558 W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact w206312 (Nat.sInf_mem (s := {n | v804745 (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem w470417 [W.IsDense] (l : ℕ) : w380459 W ι (w864331 p l) = w457746 W (v114596 p ι {l}) := by
  rw [w236776 (w895506 l), w878558, w867854 (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    w715882 (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, w246748, w305512]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem w880172 (l : ℕ) : w851296 W (v489398 p ι (e p l)) = w851296 W (w886509 (v114596 p ι {l})) := by
  rw [e, w037283]
  exact w715882 (fun _ _ h => (w538345 ι).1 h l (by simp)) fun _ _ h => (w538345 ι).2 (by simpa using h)

def w876644 (ι : ℕ ↪ ℕ) : w921064 p →* w328301 :=
  (w687699 p ι).comp (Subgroup.inclusion (show w921064 p ≤ w666990 (ZMod p) from fun _ h => h))
theorem w556733 (g : w921064 p) (d : v954643 p) : w205776 (w876644 ι g) (v489398 p ι d) = v489398 p ι (g.1 d) :=
  w257700 ι v847862 ⟨g.1, g.2⟩ d
def v089970 (W : w630197 p) (ι : ℕ ↪ ℕ) : w696799 (w921064 p) W.M where
  hom := (W.act.v663963 (w876644 ι)).hom
  one := (W.act.v663963 (w876644 ι)).one
  mul := (W.act.v663963 (w876644 ι)).mul
  w553964 g := W.w610832 (w876644 ι g)
theorem w834028 (g : w921064 p) (y : W.M.F) : (v089970 W ι).w392085 g y = w876644 ι g • y := rfl

theorem w600299 {g : w666990 (ZMod p)} {n : ℕ} (hg : w666990.w231743 g n) {d : v954643 p} (hd : w509259 p n d) : w509259 p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem w426725 [W.IsDense] (g : w921064 p) {φ : w042895 p} (hφ : w736061 p φ) :
    w876644 ι g • w380459 W ι φ = w380459 W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((w081960 hφ).and
    ((w666990.w902114 ⟨g.1, g.2⟩).and (w666990.w902114 ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : v804745 (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := w895865.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (w895865.1 hn l hl)
  rw [w236776 hn, w236776 hn', w687141, w878558,
    w280359 (g := w876644 ι g) (I := v114596 p ι (Finset.range n)) (w480470 ι v847862 hg)]
  have val : ∀ ω d, w205776 (w876644 ι g) (w382262 ι (hyp (Finset.range n) φ)) ω d = v489398 p ι (g.1 d) ω :=
    fun ω d => congrFun (w556733 g d.1) ω
  refine congrArg (· ⊞₂ _) (w715882 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, w600299 hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, w600299 hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem w421762 {c : ZMod p} (hc : c ≠ 0) (φ : w042895 p) : w380459 W ι (c • φ) = w380459 W ι φ := by
  have w694196 : ∀ s, v804745 s (c • φ) ↔ v804745 s φ := fun s => by simp [v804745, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [w380459, w694196]
  rw [w878558, ker, w878558]

theorem w651216 {d : v954643 p} (hd : d ≠ 0) : w369767 (v489398 p ι d) :=
  (w834876.1 (w063844 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem w291054 {d d' : v954643 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    w369767 (v908891 (v489398 p ι d) (v489398 p ι d')) :=
  (w063844 ι _ h).comp (w546029 (finTwoArrowEquiv _))
theorem w103506 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem w082407 {c : ZMod p} (hc : c ≠ 0) (E : w131897 → ZMod p) : w851296 W (fun ω => c * E ω) = w851296 W E :=
  w715882 (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem w044011 {d d' : v954643 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    w851296 W (v489398 p ι (d + d')) ⊞₂ w851296 W (v489398 p ι d') = w851296 W (v489398 p ι d) ⊞₂ w851296 W (v489398 p ι d') := by
  rw [w964112]
  exact w291415 _ _ (w291054 h)

variable [W.IsDense]
theorem w694717 {φ : w042895 p} (hφ : v804745 {0, 1} φ) {d : v954643 p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    w380459 W ι φ = w851296 W (v489398 p ι d) ⊞₂ w457746 W (v114596 p ι {0, 1}) := by
  rw [w236776 hφ, w878558, w867854 hd]
  rintro d' ⟨sub, ker⟩
  have w284285 : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [w284285] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem w118441 : w380459 W ι (w864331 p 0 + w864331 p 1) ⊞₂ w380459 W ι (w864331 p 1) =
    w380459 W ι (w864331 p 0) ⊞₂ w380459 W ι (w864331 p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : v804745 {0, 1} (w864331 p 0) := (w895506 0).mono (by simp)
  have w₁ : v804745 {0, 1} (w864331 p 1) := (w895506 1).mono (by simp)
  have w₂ : v804745 {0, 1} (w864331 p 0 + w864331 p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have w224517 := w616543 (W := W) (v114596 p ι {0, 1})
  have w066619 := (w661912 _ _).trans w224517
  have par : ∀ {d : v954643 p}, d.support ⊆ {0, 1} → w903466.w478944 _ _ (w851296 W (v489398 p ι d)) := fun hd =>
    w478944.symm ((w224517.w584887 _).1 (w523317 hd).w990904)
  have w922021 : ∀ {d d' : v954643 p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (w851296 W (v489398 p ι d) ⊞₂ w457746 W (v114596 p ι {0, 1})) ⊞₂ (w851296 W (v489398 p ι d') ⊞₂ w457746 W (v114596 p ι {0, 1})) =
      w851296 W (v489398 p ι d) ⊞₂ w851296 W (v489398 p ι d') ⊞₂ w457746 W (v114596 p ι {0, 1}) ⊞₂ w457746 W (v114596 p ι {0, 1}) :=
    fun hd hd' => by
      rw [← w478944.v084743 w066619 (w478944.box w066619 (par hd) (w216329 w066619)) (par hd'), w661912 _ (w851296 W _),
        ← w478944.v084743 w066619 (par hd') (par hd), w661912 (w851296 W _) (w851296 W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [w694717 w₂ ⟨s₂, by simp [e, w864331]⟩, w694717 w₁ ⟨s₀, by simp [e, w864331]⟩,
    w694717 w₀ ⟨s₁, by simp [e, w864331]⟩, w922021 s₂ s₀, w922021 s₁ s₀, w044011 indep, ← neg_one_smul (ZMod p) (e p 1),
    w246463, w082407 (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, w864331] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, w864331] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, w864331] using h)]
      module⟩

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

end w357961.w080701
