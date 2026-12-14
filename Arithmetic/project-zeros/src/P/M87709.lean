module

public import P.M85788
public import P.M22305

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w898345
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem w128008 (g : w234091 p m) (v : w844553 p) :
    w988010 g v = Finsupp.linearCombination (v608917 p) (fun l => w018176 (g.1 (v663444 l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem w456324 (g : w234091 p m) (v : w844553 p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (v663444 l) i = 0) : w988010 g v i = 0 := by
  unfold w988010
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [w018176, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem w070218 {a : w617383 p m} (ha : a ∈ w560388.hyp (1 : w234091 p m) 0) : a 0 = 0 := by
  have hle : w560388.hyp (1 : w234091 p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def w293022 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* w702044 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (w702044 p)

def v711957 : w844553 p →+ (ℕ →₀ w702044 p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := w702044 p)).toAddMonoidHom

def reduce (g : w234091 p m) : (ℕ →₀ w702044 p) →ₗ[w702044 p] (ℕ →₀ w702044 p) :=
  Finsupp.linearCombination (w702044 p) fun l => (g.1 (v663444 l)).mapRange (w293022 p m) (map_zero _)

theorem w556478 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : v608917 p)) = w293022 p m x := by
  rw [map_natCast, w293022, ZMod.castHom_apply, ZMod.natCast_val]

theorem w105912 (x : v608917 p) (a : w617383 p m) :
    v711957 (x • w018176 a) = WittVector.constantCoeff x • a.mapRange (w293022 p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : v608917 p)) = WittVector.constantCoeff x * w293022 p m (a i)
  rw [map_mul, w556478]

theorem w026179 (g : w234091 p m) (v : w844553 p) : v711957 (w988010 g v) = reduce g (v711957 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [w128008]
  | add v w w573381 hw =>
    rw [w128008, map_add, ← w128008,
      ← w128008, map_add, w573381, hw, map_add, map_add]
  | single l x =>
    rw [w988010, Finsupp.sum_single_index (by rw [zero_smul]), w105912]
    simp [v711957, reduce, Finsupp.linearCombination_single]

theorem w496383 (g : w234091 p m) (a : w617383 p m) :
    reduce g (a.mapRange (w293022 p m) (map_zero _)) = (g.1 a).mapRange (w293022 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have w240005 : (Finsupp.single l r : w617383 p m) = r • v663444 l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, w240005, map_smul]
    ext i
    simp

theorem w749255 (g : w234091 p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have w266882 : (g⁻¹).1 (g.1 (v663444 l)) = v663444 l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have w240005 : reduce g (Finsupp.single l b) = b • (g.1 (v663444 l)).mapRange (w293022 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, w240005, map_smul, w496383, w266882, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem w076022 (x : v608917 p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem w261646 (g : w234091 p m) {v : w844553 p} (w573381 : v.v522967) : (w988010 g v).v522967 := by
  obtain ⟨l, hl⟩ := w573381
  have w713276 : v711957 v ≠ 0 := fun h =>
    (w076022 _).1 hl (by simpa [v711957] using DFunLike.congr_fun h l)
  have hne' : v711957 (w988010 g v) ≠ 0 := by
    rw [w026179]
    exact fun h => w713276 (w749255 g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (w076022 _).2 (by simpa [v711957] using hi)⟩

end w898345

open w898345 in
theorem w434728 : w898345 := by
  intro p _ m g v i w961853 _ w495259 w573381
  refine ⟨w456324 g v 0 fun l hl => ?_, w261646 g w573381,
    w456324 g v i, fun c => ?_⟩
  · have w308160 : l ≠ 0 := by
      rintro rfl
      exact hl w961853
    have hmem : v663444 l ∈ w560388.hyp (1 : w234091 p m) 0 := Submodule.subset_span ⟨l, w308160, rfl⟩
    refine w070218 ?_
    rw [← w495259]
    exact Submodule.mem_map_of_mem hmem
  · simp only [w128008, map_smul]

end w920300.w296662.w565755.v084879
