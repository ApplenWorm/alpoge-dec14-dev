module

public import P.M48366
public import P.M08298
public import P.M74242
public import P.M62551
public import P.M89781
public import P.M14974
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem w055988 {s t u : ℕ → ℝ → ℝ≥0} (hu : s + t = u) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc) (Js : w.w514595 sc Q s) (w632181 : w.w514595 sc Q t)
    (w898623 : w.w514595 sc Q u) (w847787 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • u)) (w585370 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (u + s)))
    (w153466 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (u + t)))
    {w724875 : w551197 w sc q s} {w232030 : w551197 w sc q t} {w921816 : w551197 w sc q u}
    {w065344 : w551197 w sc q ((1 / 2 : ℝ≥0) • u)} {w650935 : w551197 w sc q ((1 / 2 : ℝ≥0) • (u + s))}
    {w848322 : w551197 w sc q ((1 / 2 : ℝ≥0) • (u + t))} (hs : w464626 w724875) (ht : w464626 w232030) (hu' : w464626 w921816)
    (h0 : w464626 w065344) (h1 : w464626 w650935) (h2 : w464626 w848322) :
    w623087 (add w724875.tow889322 w232030.tow889322) w921816.tow889322 (v670591 sc 2) := by
  subst hu
  exact w920300.w648824.w875856 hQ w869645 hT Js w632181 w898623 w847787 h0 w585370 h1 w153466 h2 hs ht hu'

theorem w030784 (hT : w841544 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (w008289 : w.w514595 sc Q a) (w019837 : w.w514595 sc Q (fun m μ => min (a m μ) θ)) (w113563 : w.w514595 sc Q (fun m μ => a m μ - θ))
    (w293228 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • a)) (w973402 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (w954908 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    {ζ : w551197 w sc q a} {w872185 : w551197 w sc q (fun m μ => min (a m μ) θ)} {w595952 : w551197 w sc q (fun m μ => a m μ - θ)}
    {w704485 : w551197 w sc q ((1 / 2 : ℝ≥0) • a)} {w262807 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {w772550 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))} (hζ : w464626 ζ) (w124710 : w464626 w872185) (w681382 : w464626 w595952)
    (w400598 : w464626 w704485) (w765011 : w464626 w262807) (w809160 : w464626 w772550)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • w851296 w.A.tow058570 X')
      (w872185.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • w851296 w.A.tow058570 X' ⊞₂ w595952.Y (fun o => Z o + ((X' o).val : ZMod q))) ≤ 2 * v670591 sc 2 := by
  classical
  set W := w.A.tow058570 with hW
  have w512847 : w369767 Z := w063112.w812984 w437781
  have hX' : w369767 X' := w063112.w949131 w437781
  have w466938 : Indep Z X' := ((w250976).1 w437781).2.2
  obtain ⟨w641463, hDX⟩ := Indep.w381272 w512847 w466938 (fun x : ZMod q' => Equiv.addRight (((x.val : ℕ)) : ZMod q))
  simp only [Equiv.coe_addRight] at w641463 hDX
  set D : w131897 → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hsum : (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
    funext m μ
    simp only [Pi.add_apply]
    rw [add_comm]
    exact tsub_add_min
  have hN := w055988 hsum hQ w869645 hT w019837 w113563 w008289 w293228 w973402 w954908 w124710 w681382 hζ w400598 w765011 w809160 D w641463
  change dist (w872185.Y D ⊞₂ w595952.Y D) (ζ.Y D) ≤ v670591 sc 2 at hN
  have mF : (θ • w851296 W X').v463997 = 0 := w920300.w889322.w187570 θ X' hX'
  have w768789 : w521195 (θ • w851296 W X') := w518011 mF
  have w461042 : v050344 X' (θ • w851296 W X') := w849039.w979112 (w866599 hX'.1) θ
  have w357546 : v050344 D (w872185.Y D) := w872185.fix D w641463
  have fr : v050344 D (w595952.Y D) := w595952.fix D w641463
  have hreg := (w408906 (W := W) hDX.symm w768789 w461042 w357546 fr).2
  have e1 : w872185.Y D ⊞₂ θ • w851296 W X' ⊞₂ w595952.Y D = (w872185.Y D ⊞₂ w595952.Y D) ⊞₂ θ • w851296 W X' := by
    rw [w661912 (w872185.Y D ⊞₂ w595952.Y D), hreg, w661912 (θ • w851296 W X') (w872185.Y D)]
  rw [e1]
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : 0 ≤ v670591 sc 2 := Real.rpow_nonneg w404670 _
  calc _ ≤ dist (ζ.Y D) (w872185.Y D ⊞₂ w595952.Y D) := w849039.w478103 _ _ _
    _ ≤ v670591 sc 2 := by rw [dist_comm]; exact hN
    _ ≤ 2 * v670591 sc 2 := by linarith

end w920300.w648824.w523470
