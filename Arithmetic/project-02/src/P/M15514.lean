import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w406716

variable {L : Type} [Field L] (S : w753444 L) (w : S.w931005 → ℚ)

theorem w532924 {β : S.w931005} (h : β ∈ S.v259673) : S.w224517 β ∈ S.v259673 := by
  simp only [w753444.v259673, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.w460929]
  exact fun e => h e.symm

def w183201 : (S.ι → ℚ) →ₗ[ℚ] (S.ι → ℚ) where
  toFun h i := ∑ β ∈ S.v259673 with β.1 = i, w β * (h β.1 - h (S.w224517 β).1)
  map_add' h g := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  map_smul' c h := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

def v764731 : (S.ι → ℚ) →ₗ[ℚ] ℚ where
  toFun e := ∑ i, e i
  map_add' e f := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum]

theorem w754848 (h : S.ι → ℚ) (i : S.ι) :
    w183201 S w h i = ∑ β ∈ S.v259673 with β.1 = i, w β * (h β.1 - h (S.w224517 β).1) := rfl

theorem v351515 (hw : ∀ β ∈ S.v259673, 0 < w β ∧ w (S.w224517 β) = w β) :
    LinearMap.range (w183201 S w) ≤ LinearMap.ker (v764731 S) := by
  rintro _ ⟨h, rfl⟩
  show ∑ i, w183201 S w h i = 0
  simp only [w754848]
  rw [Finset.sum_fiberwise S.v259673 (fun β => β.1) (fun β => w β * (h β.1 - h (S.w224517 β).1))]
  have hs : ∑ β ∈ S.v259673, w β * h (S.w224517 β).1 = ∑ β ∈ S.v259673, w β * h β.1 :=
    Finset.sum_nbij' S.w224517 S.w224517 (fun β hβ => w532924 S hβ) (fun β hβ => w532924 S hβ)
      (fun β _ => S.w460929 β) (fun β _ => S.w460929 β)
      (fun β hβ => by rw [(hw β hβ).2])
  simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]

theorem w166505 (hc : S.w591428) (hw : ∀ β ∈ S.v259673, 0 < w β ∧ w (S.w224517 β) = w β)
    {h : S.ι → ℚ} (hh : w183201 S w h = 0) (i j : S.ι) : h i = h j := by
  have := S.pos
  obtain ⟨m, hm⟩ := Finite.exists_max h
  have key : {i | h i = h m} = Set.univ := by
    refine hc _ ⟨m, rfl⟩ fun β hβ => ?_
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    by_cases hn : β ∈ S.v259673
    · have h0 := congrFun hh β.1
      rw [w754848, Pi.zero_apply] at h0
      have hnn : ∀ b ∈ S.v259673.filter (fun b => b.1 = β.1),
          0 ≤ w b * (h b.1 - h (S.w224517 b).1) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        refine mul_nonneg (hw b hb.1).1.le ?_
        rw [hb.2, hβ]
        linarith [hm (S.w224517 b).1]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 β (Finset.mem_filter.2 ⟨hn, rfl⟩)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hw β hn).1.ne'
      · linarith
    · have ho : S.w224517 β = β := by
        by_contra w713276
        exact hn (by simp [w753444.v259673, w713276])
      rw [ho]
      exact hβ
  have hi : i ∈ {i | h i = h m} := key ▸ Set.mem_univ i
  have hj : j ∈ {i | h i = h m} := key ▸ Set.mem_univ j
  exact hi.trans hj.symm

theorem w931496 (hc : S.w591428) (hw : ∀ β ∈ S.v259673, 0 < w β ∧ w (S.w224517 β) = w β) :
    Module.finrank ℚ (LinearMap.ker (w183201 S w)) ≤ 1 := by
  obtain ⟨i0⟩ := S.pos
  have w713276 : (fun _ : S.ι => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e i0)
  have hle : LinearMap.ker (w183201 S w) ≤ Submodule.span ℚ {fun _ : S.ι => (1 : ℚ)} := by
    intro h hh
    rw [Submodule.mem_span_singleton]
    refine ⟨h i0, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact w166505 S w hc hw (LinearMap.mem_ker.1 hh) i0 j
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton w713276).le

theorem v384154 (hc : S.w591428) (hw : ∀ β ∈ S.v259673, 0 < w β ∧ w (S.w224517 β) = w β) :
    LinearMap.range (w183201 S w) = LinearMap.ker (v764731 S) := by
  obtain ⟨i0⟩ := S.pos
  apply Submodule.eq_of_le_of_finrank_le (v351515 S w hw)
  have h1 := LinearMap.finrank_range_add_finrank_ker (w183201 S w)
  have h2 := LinearMap.finrank_range_add_finrank_ker (v764731 S)
  have h3 : LinearMap.range (v764731 S) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single i0 c, ?_⟩
    show ∑ i, Pi.single i0 c i = c
    simp
  rw [h3, finrank_top, Module.finrank_self] at h2
  have h4 := w931496 S w hc hw
  omega

end w406716

theorem w406716 : w723936 := by
  intro L _ S w e hc hw he
  have hm : e ∈ LinearMap.ker (w406716.v764731 S) := he
  rw [← w406716.v384154 S w hc hw] at hm
  obtain ⟨h, hh⟩ := hm
  exact ⟨h, fun i => congrFun hh i⟩

end w439130.w893729.v084879
