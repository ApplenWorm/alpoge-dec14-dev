module

public import P.M48366
public import P.M08298
public import P.M13521
public import P.M73642
public import P.M14974

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem w235176 (hT : w841544 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (w113563 : w.w514595 sc Q (fun m μ => a m μ - θ))
    {w595952 : w551197 w sc q (fun m μ => a m μ - θ)} {w791017 : w551197 w sc q' (fun m μ => a m μ - θ)} (w681382 : w464626 w595952) (w446229 : w464626 w791017)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (v036057 w.A.tow058570 1 (w595952.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 X')) (w791017.Y X') ≤ v670591 sc 2 := by
  classical
  set P : w131897 → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := w437781.1
  have hX' : w369767 X' := v477383.w723595 v477383.w650351 P w437781
  have hI : Indep Z X' := w369767.v255836 w437781
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun p => (p.1 + ((p.2.val : ℕ) : ZMod q), p.2)
      invFun := fun p => (p.1 - ((p.2.val : ℕ) : ZMod q), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hf : ∀ X : w131897 → ZMod q × ZMod q', w369767 X →
      w369767 fun o => (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) (X o) := fun X hX =>
    v477383.w723595 v477383.w668252 _ (v477383.w723595 (v477383.w546029 e) X hX)
  let y : w889322 w (ZMod q × ZMod q') := w595952.tow889322.v663963 (fun p => p.1 + ((p.2.val : ℕ) : ZMod q)) hf
  let y' : w889322 w (ZMod q × ZMod q') := v477383.v663963 Prod.snd v477383.w650351 w791017.tow889322
  have hu : w406324 ((v477383.w062687 1 Prod.snd (v477383.w062687 1 Prod.fst y)).Y P) :=
    v050344.w982659 ((v477383.w062687 1 Prod.snd (v477383.w062687 1 Prod.fst y)).fix P w437781) hloc
  have hu' : w406324 ((v477383.w062687 1 Prod.snd (v477383.w062687 1 Prod.fst y')).Y P) :=
    v050344.w982659 ((v477383.w062687 1 Prod.snd (v477383.w062687 1 Prod.fst y')).fix P w437781) hloc
  have hsplit := v477383.w725601 (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P w437781 hI (x := 0) (x' := w791017.Y X')
    (v477383.w549490 _) (w791017.fix X' hX') v477383.w133885 (w791017.mean X' hX')
    (by rw [w357961.w903466.w305512]; rfl)
  have hR : v036057 w.A.tow058570 1 (w791017.Y X' ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 X') = w791017.Y X' := hsplit
  rw [← hR]
  have hc := w648824.w686576 hq hQ w869645 hT w113563 w681382 w446229 w437781
  calc _ ≤ dist (w595952.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂
          (1 : ℝ≥0) • w851296 w.A.tow058570 X')
        (w791017.Y X' ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 X') :=
        w538842 hu hu' 1
    _ ≤ dist (w595952.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z)
        (w791017.Y X' ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z) := w849039.w478103 _ _ _
    _ ≤ v670591 sc 2 := by simpa only [one_smul] using hc

end w920300.w648824.w523470
