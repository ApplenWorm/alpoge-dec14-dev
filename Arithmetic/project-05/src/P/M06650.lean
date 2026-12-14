import P.M46287
import P.M46160
import P.M14841

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

theorem w859761 (w395051 : w633485) (w643153 : w867010) (w855251 : w022056) (w878374 : w792518)
    (w498103 : w052101) (w340959 : w676097) (w668883 : w204510) (w705414 : w109747) (w593669 : w456977)
    (hInv : w434807) (w645379 : w685179) (hRoot : w068351) (w285542 : w089098) (w454934 : w378666)
    (w963832 : w662309) (w598609 : w641451) (w887421 : v124726) (w313416 : w633151)
    (w736724 : w167634) : w292731 := by
  intro q s l m κ d r k hC hd hq hr hl hk p _ hp L τ hτ
  have hE : 1 ≤ w318563 d q s l m κ (d + 1) := by
    unfold w318563 w649541
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX : 0 < 100 * d * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by positivity)
  have hY : 0 < w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1) := by omega
  have hSB : w336478 d q r s l m κ =
      100 * d * q * r ^ 4 * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1)) := rfl
  have w367731 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * d * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * d * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ w318563 d q s l m κ (d + 1) := by
      unfold w318563 w649541
      have : 1 ≤ (8 * d) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1)) hX
    omega
  have cert : ∀ i, ∃ (h : MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      w199037 p _ (w080701.w702044 p) h ∈
        w895243 p (w080701.w702044 p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ :=
    fun i => hC p (w080701.w702044 p) (L.root i) (r ^ 2) (L.w618876 i) w367731 hκ
  choose h δ hh using cert
  refine ⟨w743224 d (w701306 q s l m) (w318563 d q s l m κ) δ, ?_⟩
  rw [← w340959 (w080701.w702044 p) d r (w701306 q s l m) (w318563 d q s l m κ) h δ]
  have w058584 : 2 * (w336478 d q r s l m κ / 2) ≤ k := by omega
  refine w439130.A.w287504 (F := fun j => w199037 p (w025609 d r m) (w080701.w702044 p)
    (w249105 (w080701.w702044 p) d r (w701306 q s l m) (w318563 d q s l m κ) h δ j)) hd w058584 ?_ ?_ ?_
  · exact w736724 hInv w645379 hRoot w285542 w454934 w963832 w598609 w887421
      (w313416 hInv w645379 hRoot w285542 w454934 w963832 w598609 w887421) w668883 w705414 w593669 w395051 w643153 q s l m κ d r k hd (by omega) hr hl hk p hp L h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1, (hh i).2.2.2⟩) τ hτ
  · intro j hj _
    exact w878374 w395051 w643153 w855251 q s l m κ d r k hd (by omega) hr hk p hp L h δ
      (fun i => ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1⟩) j hj
  · intro j hj1 hj2
    obtain ⟨h1, h2⟩ := w498103 q s l m κ d r hd (by omega) hr p (w080701.w702044 p) h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1⟩) τ hτ j hj1 hj2
    exact ⟨w606670.2 fun a ha => le_trans (w606670.1 h1 a ha) (by exact_mod_cast hk), h2⟩

end w439130.w000119.w851393
