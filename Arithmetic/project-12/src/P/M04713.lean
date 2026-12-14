module
public import P.M93498
import P.M44118
import P.M14500

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w923686 : w430231 := by
  intro p _ K _ ι d n c S _ _ z
  refine MvPolynomial.algHom_ext fun v => ?_
  obtain ⟨⟨q, j⟩, hj⟩ := v
  have hjn : j < n := hj
  rw [AlgHom.comp_apply]
  have e1 := w695311 (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) ⟨(q, j), hj⟩
  rw [e1]
  unfold w921185
  have e2 := w695311 (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c q.2 a) * w317477 p (fun _ : ι × Fin d => n) K (q.1, a)) ⟨(q, j), hj⟩
  rw [e2]
  let f : v129527 K (fun _ : ι × Fin d => n) →+* S := (ev K (fun _ : ι × Fin d => n) z : v129527 K _ →+* S)
  have h1 : ev K (fun _ : ι × Fin d => n) z
      ((∑ a : Fin d, WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c q.2 a) *
        w317477 p (fun _ : ι × Fin d => n) K (q.1, a)).coeff j) =
      (WittVector.map f (∑ a : Fin d, WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c q.2 a) *
        w317477 p (fun _ : ι × Fin d => n) K (q.1, a))).coeff j := by
    rw [WittVector.map_coeff]
    rfl
  rw [h1]
  refine (w711854.w763967 (n := n)).1 ?_ j hjn
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · congr 1
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact MvPolynomial.aeval_C _ _
  · exact w920867 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)

end w439130
