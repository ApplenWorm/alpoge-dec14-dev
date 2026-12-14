import P.M40554

noncomputable section
namespace w439130.w906888.v285448.w591097
open w357961 w357961.w560388.w846893 MvPolynomial

namespace v535731

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem w806065 {d n : ℕ} (z : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : v129527 K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (w317477 p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : v129527 K (fun _ : Fin d => n) →+* K)
        (w317477 p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem w492327 {d n : ℕ} {x y : Fin d → WittVector p K} (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end v535731

open v535731 in
theorem w623884 : w166135 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (w317477 p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (eval z (Ξ l)) := by
    rw [w806065]
    exact w492327 (fun i => w920867 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, w300491.v254319, WittVector.iterate_frobenius_coeff, w300491.map,
    WittVector.map_coeff, w292134, w300491.v254319, WittVector.iterate_frobenius_coeff, map_pow, hj]

end w439130.w906888.v285448.w591097
