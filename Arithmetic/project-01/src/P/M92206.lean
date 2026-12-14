import P.M20993
import P.M65485
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace
namespace w675311.w776185

theorem w453504 : w085210 → v190684 → w573789 := by
  intro w492569 sl S _ _ P hP
  obtain ⟨k, e1, e2, -, -, -, -, -, -, -, -, -, -, -, -, -, nn⟩ := w492569 S P hP.1
  have st := (sl S P hP).1
  obtain ⟨J, w513829⟩ := hP.2
  have ad : ∀ u v, ⟪P.d u, v⟫_ℂ = ⟪u, P.d' v⟫_ℂ := fun u v => by
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, k.adj u v, k.w002578 u v]
  have w653472 : ∀ u v, ⟪P.d' u, v⟫_ℂ = ⟪u, P.d v⟫_ℂ := fun u v => by rw [← inner_conj_symm, ← ad v u, inner_conj_symm]
  obtain ⟨n, A, R, hA, hR, e⟩ := (w513829.homotopy (1 / 4) (by norm_num)).exists
  obtain ⟨m, F, hF⟩ := w513829.compact n (1 / 4) (by norm_num)
  refine w643057.w938749 (P.d + P.d') (fun u v => ?_) P.w712746 (fun u => (st u).2.2.2) (fun u hu => ?_) F fun s =>
    w643057.w596958 ad hA hR (e s) (hF s) (nn s).1 (norm_nonneg _) (norm_nonneg _)
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, ad, w653472, add_comm]
  · obtain ⟨s, s1, s2⟩ := (st u).1.1 hu
    have := ((s2 P.v809484 (by simp)).add (s2 P.w199037 (by simp))).add ((s2 P.w610938 (by simp)).add (s2 P.w277698 (by simp)))
    rw [add_zero, add_zero] at this
    refine ⟨s, s1, this.congr fun j => ?_⟩
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun e1 (s j)) (LinearMap.congr_fun e2 (s j))).symm

end w675311.w776185
