import Mathlib
import P.M34468
import P.M36872
import P.M70814
import P.M19232

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w772494

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.V.w953727

noncomputable section

theorem w317708 (l : ℂ) (L : PeriodPair) (hf : w069397 L (v150566 l) = f l) :
    (∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) = w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b) ∧
      (∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) ∧
      Function.Surjective (w582343 L (v150566 l) (w651222 l)) := by
  have h := w733392.w556726.w926505 L (v150566 l)
  rw [w777413 L l hf] at h
  exact h

section Sums

variable (l : ℂ) (L L' : PeriodPair)

theorem w574877 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b)
    (w441061 : ∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) (w257914 : L.lattice ≤ L'.lattice)
    [Finite (w711415 L L' (v150566 l) (w651222 l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    PeriodPair.weierstrassP L' z - v150566 l / 3 =
      w972207 (w582343 L (v150566 l) (w651222 l) z) + ∑ T ∈ (w713356 l (w711415 L L' (v150566 l) (w651222 l))).toFinset,
        (w972207 (w582343 L (v150566 l) (w651222 l) z + T) - w972207 T) := by
  set C := w711415 L L' (v150566 l) (w651222 l) with hC
  set S := w582343 L (v150566 l) (w651222 l) z with hS
  have hfin : (C : Set (w651222 l).toAffine.Point).Finite := Set.toFinite _
  have w917961 : z ∉ L.lattice := fun h => hz (w257914 h)
  have key := w036797 l L L' w081924 w441061 w257914 hfin (fun w => 1 / (z - w) ^ 2 - 1 / w ^ 2) _
    (L'.hasSum_weierstrassP z)
  simp only [w553478 L] at key
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, w366618 l C] at key
  obtain ⟨w202410, w974547⟩ := v770712 l L L' w081924 0 C.zero_mem
  have w766647 : rep l L L' 0 ∈ L.lattice := (w441061 _).mp w974547
  rw [PeriodPair.weierstrassP_sub_coe L z ⟨_, w766647⟩,
    PeriodPair.weierstrassP_coe L ⟨_, w766647⟩, sub_zero] at key
  have w220495 : ∀ T ∈ (w713356 l C).toFinset,
      PeriodPair.weierstrassP L (z - rep l L L' T) - PeriodPair.weierstrassP L (rep l L L' T) =
        w972207 (S - T) - w972207 T := by
    intro T hT
    rw [w936675] at hT
    obtain ⟨hm, hψ⟩ := v770712 l L L' w081924 T hT.1
    have w607361 : rep l L L' T ∉ L.lattice := fun h => hT.2 (hψ ▸ (w441061 _).mpr h)
    have w815141 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (w257914 h) hm; rwa [sub_add_cancel] at this)
    have e1 := (w201180 l L w441061 _ w815141).1
    have e2 := (w201180 l L w441061 _ w607361).1
    rw [w956148 l L w081924, hψ] at e1
    rw [hψ] at e2
    rw [e1, e2]
    simp only [w229205]
    ring
  rw [Finset.sum_congr rfl w220495] at key
  have hS' := (w201180 l L w441061 z w917961).1
  have hr := w329119 l C (fun T => w972207 (S + T) - w972207 T)
  simp only [w207395, ← sub_eq_add_neg] at hr
  rw [← hr, key, hS']
  simp only [w229205]
  ring

theorem w273346 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b)
    (w441061 : ∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) (w257914 : L.lattice ≤ L'.lattice)
    [Finite (w711415 L L' (v150566 l) (w651222 l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    w904413 L' z = ∑ᶠ T ∈ (w711415 L L' (v150566 l) (w651222 l) : Set (w651222 l).toAffine.Point),
      w733392.V.w281531 (w582343 L (v150566 l) (w651222 l) z + T) := by
  set C := w711415 L L' (v150566 l) (w651222 l) with hC
  set S := w582343 L (v150566 l) (w651222 l) z with hS
  have hfin : (C : Set (w651222 l).toAffine.Point).Finite := Set.toFinite _
  have key := w036797 l L L' w081924 w441061 w257914 hfin (fun w => -2 / (z - w) ^ 3) _
    (L'.hasSum_derivWeierstrassP z)
  simp only [w491934 L] at key
  have w220495 : ∀ T ∈ hfin.toFinset,
      PeriodPair.derivWeierstrassP L (z - rep l L L' T) / 2 = w733392.V.w281531 (S + -T) := by
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hm, hψ⟩ := v770712 l L L' w081924 T hT
    have w815141 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (w257914 h) hm; rwa [sub_add_cancel] at this)
    have e1 := (w201180 l L w441061 _ w815141).2
    rw [w956148 l L w081924, hψ, sub_eq_add_neg] at e1
    rw [e1]; rfl
  have hneg : ∑ T ∈ hfin.toFinset, w733392.V.w281531 (S + -T) = ∑ T ∈ hfin.toFinset, w733392.V.w281531 (S + T) := by
    apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T _; simp
    · intro T _; simp
    · intro T _; rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hneg, ← Finset.sum_congr rfl w220495,
    ← Finset.sum_div, ← key]
  rfl

end Sums

end

end w733392.w556726.w772494

namespace w733392.w556726

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.w556726.w772494

theorem w930639 : w733392.w556726.U.w040740 := by
  intro l L L' hf w257914
  obtain ⟨w081924, w441061, -⟩ := w317708 l L hf
  obtain ⟨w308160, w239942⟩ := w711489 l L w081924 w441061
  have := w357805 l L L' w081924 w441061 w257914
  refine ⟨inferInstance, fun z hz => ?_⟩
  have w917961 : z ∉ L.lattice := fun h => hz (w257914 h)
  have hSC : ∀ T ∈ w711415 L L' (v150566 l) (w651222 l), w582343 L (v150566 l) (w651222 l) z ≠ w733392.V.w910061 l ℂ T := by
    intro T hT he
    rw [w986343] at he
    obtain ⟨w, hw, rfl⟩ := (w226711 l L L' w081924 T).mp hT
    have := (w183808 l L w081924 w441061 z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (w257914 this) hw; rwa [sub_add_cancel] at h2)
  have h1 := w733392.V.w074641 ℂ l w308160 w239942 (w711415 L L' (v150566 l) (w651222 l)) ℂ
    (w582343 L (v150566 l) (w651222 l) z) hSC
  simp only [w986343, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ (w733392.V.w953727.w713356 l _)] at h1
  rw [w574877 l L L' w081924 w441061 w257914 z hz, ← (w201180 l L w441061 z w917961).1]
  exact h1.symm

theorem w323574 : w733392.w556726.U.w947449 := by
  intro l L L' hf w257914 z hz
  obtain ⟨w081924, w441061, -⟩ := w317708 l L hf
  obtain ⟨w308160, w239942⟩ := w711489 l L w081924 w441061
  have := w357805 l L L' w081924 w441061 w257914
  have w917961 : z ∉ L.lattice := fun h => hz (w257914 h)
  have hSC : ∀ T ∈ w711415 L L' (v150566 l) (w651222 l), w582343 L (v150566 l) (w651222 l) z ≠ w733392.V.w910061 l ℂ T := by
    intro T hT he
    rw [w986343] at he
    obtain ⟨w, hw, rfl⟩ := (w226711 l L L' w081924 T).mp hT
    have := (w183808 l L w081924 w441061 z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (w257914 this) hw; rwa [sub_add_cancel] at h2)
  have h1 := w733392.V.w191548 ℂ l w308160 w239942 (w711415 L L' (v150566 l) (w651222 l)) ℂ
    (w582343 L (v150566 l) (w651222 l) z) hSC
  simp only [w986343, Algebra.algebraMap_self] at h1
  rw [w273346 l L L' w081924 w441061 w257914 z hz, ← (w201180 l L w441061 z w917961).1,
    ← (w201180 l L w441061 z w917961).2]
  exact h1.symm

end w733392.w556726

namespace w733392.w556726.w772494

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.V.w953727

noncomputable section

theorem w239129 (L : PeriodPair) (c z : ℂ) (hz : z ∉ L.lattice) :
    w904413 L z ^ 2 = (w069397 L c).eval (w229205 L c z) := by
  have h := L.derivWeierstrassP_sq z hz
  simp only [w904413, w229205, w069397, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination h / 4

theorem w124454 (l : ℂ) (w308160 : l ≠ 0) (w239942 : l ≠ 1) (w217210 : AddSubgroup (w651222 l).toAffine.Point)
    [Finite w217210] (a v w : ℂ) (h : w557519 (RingHom.id ℂ) a (w733392.V.w248530 l w217210) v w) :
    (f l).eval a * w ^ 2 = (g l w217210).eval v := by
  obtain ⟨p, q, hq, hz, w573381, hw⟩ := h
  have w190203 : q ≠ 0 := by rintro rfl; simp at hq
  have H := w733392.V.w714755 ℂ l w308160 w239942 w217210
  rw [hz, w093820 p q w190203] at H
  have hqa := w931142 w190203
  simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at H
  generalize hP : derivative p * q - p * derivative q = P at H hw
  have H2 : algebraMap ℂ[X] (RatFunc ℂ) (f l * P ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) ((p ^ 3 + C (v150566 l) * p ^ 2 * q + C (l - 5 * v379739 l w217210) * p * q ^ 2 +
        C (-4 * v150566 l * v379739 l w217210 - 7 * v405800 l w217210) * q ^ 3) * q) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C] at H ⊢
    field_simp at H
    linear_combination H
  have E := congrArg (Polynomial.eval a) (w758125 H2)
  simp only [eval_mul, eval_pow, eval_add, eval_C] at E
  simp only [Polynomial.eval₂_id] at hq w573381 hw
  rw [w573381, hw]
  simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination E

end

end w733392.w556726.w772494

namespace w733392.w556726

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.w556726.w772494 w733392.V.w953727

theorem w648934 : w733392.w556726.U.w548189 := by
  intro l L L' hf w257914
  obtain ⟨w081924, w441061, -⟩ := w317708 l L hf
  obtain ⟨w308160, w239942⟩ := w711489 l L w081924 w441061
  have := w357805 l L L' w081924 w441061 w257914
  have key : ∀ z : ℂ, z ∉ L'.lattice →
      (w069397 L' (v150566 l)).eval (w229205 L' (v150566 l) z) = (g l (w711415 L L' (v150566 l) (w651222 l))).eval (w229205 L' (v150566 l) z) := by
    intro z hz
    have w917961 : z ∉ L.lattice := fun h => hz (w257914 h)
    have hSC : ∀ T ∈ w711415 L L' (v150566 l) (w651222 l), w582343 L (v150566 l) (w651222 l) z ≠ w733392.V.w910061 l ℂ T := by
      intro T hT he
      rw [w986343] at he
      obtain ⟨w, hw, rfl⟩ := (w226711 l L L' w081924 T).mp hT
      have := (w183808 l L w081924 w441061 z w).mp he
      exact hz (by have h2 := L'.lattice.add_mem (w257914 this) hw; rwa [sub_add_cancel] at h2)
    obtain ⟨-, w036682⟩ := w355885 l (w711415 L L' (v150566 l) (w651222 l)) (w582343 L (v150566 l) (w651222 l) z) hSC
    have hrep := w459776 l (w711415 L L' (v150566 l) (w651222 l)) (w972207 (w582343 L (v150566 l) (w651222 l) z))
      (fun T hT => (w036682 T hT).1)
    simp only [Algebra.algebraMap_self] at hrep
    have w573381 := w124454 l w308160 w239942 _ _ _ _ hrep
    have ev := hrep.v944032
    have ha := (w930639 l L L' hf w257914).2 z hz
    have hb := w323574 l L L' hf w257914 z hz
    rw [← (w201180 l L w441061 z w917961).1, ev.1] at ha
    rw [← (w201180 l L w441061 z w917961).1, ev.2] at hb
    have hy := w239129 L (v150566 l) z w917961
    rw [hf, ← (w201180 l L w441061 z w917961).1] at hy
    rw [← w239129 L' (v150566 l) z hz, show w229205 L' (v150566 l) z = PeriodPair.weierstrassP L' z - v150566 l / 3 from rfl,
      ha, hb, mul_pow, hy, w573381]
  apply Polynomial.funext
  intro t
  obtain ⟨z, hz, hzt⟩ := w733392.w556726.w527329 L' (t + v150566 l / 3)
  have e : w229205 L' (v150566 l) z = t := by simp only [w229205, hzt]; ring
  rw [← e]
  exact key z hz

end w733392.w556726

namespace w733392.w556726.w772494

open Polynomial WeierstrassCurve.Affine w733392.w556726.U

noncomputable section

def w835763 (L : PeriodPair) : Module.Basis (Fin 2) ℤ L.lattice.toAddSubgroup.toIntSubmodule :=
  L.latticeBasis.map (LinearEquiv.ofEq _ _ (by ext; rfl))

theorem w320637 (L : PeriodPair) (i : Fin 2) : ((w835763 L i : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ) =
    ![L.ω₁, L.ω₂] i := by
  change ((L.latticeBasis i : L.lattice) : ℂ) = _
  fin_cases i <;> simp

theorem w901710 (L : PeriodPair) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ ∈ L.lattice.toAddSubgroup.toIntSubmodule) :
    (w835763 L).repr ⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e : (⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ : L.lattice.toAddSubgroup.toIntSubmodule) =
      a • w835763 L 0 + b • w835763 L 1 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, w320637, zsmul_eq_mul]
    simp
  rw [e, map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

theorem w655817 (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ) (hf : w069397 L (v150566 l) = f l)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    w733392.v121985 l (w711415 L L' (v150566 l) (w651222 l)) = M.det.natAbs := by
  obtain ⟨w081924, w441061, -⟩ := w317708 l L hf
  have hm0 : L.ω₁ ∈ L'.lattice := by rw [h0]; exact PeriodPair.mem_lattice.mpr ⟨M 0 0, M 0 1, rfl⟩
  have hm1 : L.ω₂ ∈ L'.lattice := by rw [h1]; exact PeriodPair.mem_lattice.mpr ⟨M 1 0, M 1 1, rfl⟩
  have w257914 : L.lattice ≤ L'.lattice := by
    show Submodule.span ℤ {L.ω₁, L.ω₂} ≤ L'.lattice
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm0
    · exact hm1
  set φ : L'.lattice.toAddSubgroup →+ (w651222 l).toAffine.Point :=
    (w447192 l L w081924).comp L'.lattice.toAddSubgroup.subtype with hφ
  have hrange : w711415 L L' (v150566 l) (w651222 l) = φ.range := by
    rw [w033297 l L L' w081924, hφ, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have w759481 : φ.ker = L.lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hφ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, w447192, AddMonoidHom.mk'_apply, w441061]
    rfl
  show Nat.card (w711415 L L' (v150566 l) (w651222 l)) = _
  rw [hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, w759481]
  have H := AddSubgroup.relIndex_eq_natAbs_det L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
    (fun x hx => w257914 hx) (w835763 L) (w835763 L')
  rw [AddSubgroup.relIndex, AddSubgroup.index] at H
  rw [H]
  congr 1
  have v0 : (⟨((w835763 L 0 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), w257914 (w835763 L 0).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂, by rw [← h0]; exact hm0⟩ :=
    Subtype.ext (by rw [w320637]; simp [h0])
  have v1 : (⟨((w835763 L 1 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), w257914 (w835763 L 1).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂, by rw [← h1]; exact hm1⟩ :=
    Subtype.ext (by rw [w320637]; simp [h1])
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  erw [v0, v1]
  rw [w901710, w901710]
  simp
  ring

end

end w733392.w556726.w772494

namespace w733392.w556726

theorem w094474 : w733392.w556726.U.w784776 := by
  intro l L L' M hf h0 h1
  exact w772494.w655817 l L L' M hf h0 h1

theorem w706545 : w733392.w556726.U.w732818 :=
  ⟨w930639, w323574, w648934, w094474, w866937⟩

end w733392.w556726
