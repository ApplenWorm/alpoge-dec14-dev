import P.M57609
import P.M28137

noncomputable section
namespace w439130.w873140
open MvPolynomial
open w357961.w560388.w779380 (w646443)
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem w938549 {I : v174850 dep} (h : v957260 p (w502878 Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : v973332 dep, 0 < w502878 Finset.univ v.1.1 * w269440 p v := fun v => by
    simp only [w502878, Finset.mem_univ, ↓reduceIte, one_mul, w269440]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (w502878 Finset.univ v.1.1 * w269440 p v) :=
    Finset.sum_pos (fun v w573381 => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 w573381))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem w035612 {z : ι → ℤ} {F : v129527 (w646443 p) dep}
    (h : ev (w646443 p) dep (w664217 p (w646443 p) z) F = 0) :
    F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 Finset.univ) 0 := by
  rw [w162881]
  intro I hI
  rw [w938549 hI, w379477, Module.End.one_apply, h]

theorem w221840 : w823176 := by
  intro p _ ι _ _ dep π E hD N x z ws T _ w291740 hz
  set S := ⨆ w ∈ ws, (w582451 p dep (w646443 p) (w502878 T) x).map (LinearMap.mulLeft (w646443 p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ w807993 p dep (w646443 p) 1 N := by
      rw [← hD.ker N w291740, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.w905348 N w291740]
  set b := ⨆ w ∈ ws, w181772 p dep (w646443 p) N (w084218 dep (w646443 p) (w664217 p (w646443 p) w) (w502878 T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v w573381
  have hw : ∀ w ∈ ws, v.1 ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) w) (w502878 T) x := fun w hw => by
    have hle : w181772 p dep (w646443 p) N (w084218 dep (w646443 p) (w664217 p (w646443 p) w) (w502878 T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle w573381
    rwa [w181772, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have w313712 :
      E z ∈ (w582451 p dep (w646443 p) (w502878 Finset.univ) 0).map (LinearMap.mulLeft (w646443 p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, w582451, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change w935783 p (w502878 Finset.univ) 0 ≤ 0
    rw [w935783, map_zero]
  have w629422 := Submodule.mem_map_of_mem (f := π N) w313712
  rw [hD.w905348 N w291740, w181772, Submodule.mem_dualAnnihilator] at w629422
  exact w629422 v (w035612 (hz v.1 v.2 hw))

end w439130.w873140
