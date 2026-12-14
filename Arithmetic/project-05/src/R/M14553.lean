import Mathlib
import R.M25534
import R.M98547
import R.M66304
import R.M09965
import R.M26590
import R.M29553
import R.M20108
import R.M17658
import R.M91027
import R.M40691
import R.M10244
import R.M51575
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w603438 {Y : Scheme.{u}} (G : ℕ → Y.IdealSheafData) :
    (⨆ l, ⨆ _ : l ≤ 0, G l) = G 0 := by
  simp only [Nat.le_zero]
  exact iSup_iSup_eq_left

namespace w389887

theorem w981494 {X : Scheme.{u}} (d : w389887 X) (I I' : X.IdealSheafData)
    (h : I.comap (d.proj 0) = I'.comap (d.proj 0)) (m t : ℕ) :
    d.w152738 I m t = d.w152738 I' m t := by
  induction t with
  | zero =>
    rw [w987355, w987355, ← d.v161519]
    exact h
  | succ t ih =>
    rw [w865336, w865336, ih]

theorem w925147 {X : Scheme.{u}} (d : w389887 X) (E E' : List X.IdealSheafData)
    (h : List.map (fun D => D.comap (d.proj 0)) E = List.map (fun D => D.comap (d.proj 0)) E')
    (t : ℕ) :
    d.w512112 E t = d.w512112 E' t := by
  induction t with
  | zero =>
    rw [w388749, w388749, ← d.v161519]
    exact h
  | succ t ih =>
    rw [w107889, w107889, ih]

theorem w045323 {X : Scheme.{u}} (d : w389887 X)
    (K A : X.IdealSheafData) (m l t : ℕ)
    (w846563 : w700544 (w642662 (d.map t) (d.center t)))
    (hK : ∃ B : (d.obj (t + 1)).IdealSheafData,
      w642662 (d.map t) (d.center t) ^ (m - l) * B =
        (d.w152738 K (m - l) t).comap (d.map t))
    (hA : ∃ B : (d.obj (t + 1)).IdealSheafData,
      w642662 (d.map t) (d.center t) ^ m * B = (d.w152738 A m t).comap (d.map t))
    (hle : d.w152738 K (m - l) t ^ m ≤ d.w152738 A m t ^ (m - l)) :
    d.w152738 K (m - l) (t + 1) ^ m ≤ d.w152738 A m (t + 1) ^ (m - l) := by
  have hKs := d.w212573 K (m - l) t hK
  have hAs := d.w212573 A m t hA
  have hcomap : (d.w152738 K (m - l) t ^ m).comap (d.map t) ≤
      (d.w152738 A m t ^ (m - l)).comap (d.map t) :=
    Scheme.IdealSheafData.comap_mono _ hle
  rw [Scheme.IdealSheafData.w074049, Scheme.IdealSheafData.w074049, ← hKs, ← hAs,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (m - l) m] at hcomap
  exact (w846563.pow (m * (m - l))).w767688 hcomap

end w389887

theorem w237408 (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K A : Y.IdealSheafData) (l m : ℕ) (hlm : l < m) (h : K ^ m ≤ A ^ (m - l)) :
    w185976 A m ⊆ w185976 K (m - l) := by
  intro x hx
  rw [w995370] at hx
  rw [w995370]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hml : 1 ≤ m - l := by omega
  have h1 : w900427 (A ^ (m - l)) x ≤ w900427 (K ^ m) x := w599721 h x
  rw [w839362 k p A (m - l) x, w839362 k p K m x] at h1
  have h2 : ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) ≤ ((m - l : ℕ) : ℕ∞) * w900427 A x :=
    (w636773 hml m (w900427 A x)).mpr hx
  have h3 : ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞) ≤ ((m : ℕ) : ℕ∞) * w900427 K x := by
    calc ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞)
        = ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) := mul_comm _ _
      _ ≤ ((m - l : ℕ) : ℕ∞) * w900427 A x := h2
      _ ≤ ((m : ℕ) : ℕ∞) * w900427 K x := h1
  exact (w636773 hm (m - l) (w900427 K x)).mp h3

theorem w403815 {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (n : ℕ) (G : ℕ → Y.IdealSheafData) :
    (⨆ l ≤ n, G l).comap f = ⨆ l ≤ n, (G l).comap f := by
  induction n with
  | zero => rw [w603438, w603438]
  | succ n ih =>
    rw [Nat.iSup_le_succ, Nat.iSup_le_succ, Scheme.IdealSheafData.comap_sup, ih]

theorem w120193 {Y : Scheme.{u}} (n : ℕ) (G : ℕ → Y.IdealSheafData) (y : Y)
    (h : ∀ l ≤ n, y ∈ (G l).support) : y ∈ (⨆ l ≤ n, G l).support := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [w603438]
    exact h 0 le_rfl
  | succ n ih =>
    intro h
    rw [Nat.iSup_le_succ, w049242, w862858]
    refine sup_le ?_ ?_
    · exact (w049242 _ _).mp
        (ih fun l hl => h l (hl.trans (Nat.le_succ n)))
    · exact (w049242 _ _).mp (h (n + 1) le_rfl)

namespace w027093

variable (hres : w818840.{u}) (hno : w662383.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)

noncomputable abbrev w714788 : (w053637 T j hj I₀ E₀).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

noncomputable abbrev w186301 (t : ℕ) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).obj t ⟶ Spec (CommRingCat.of T.base) :=
  (w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900

noncomputable abbrev w972738 [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    (l t : ℕ) : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData :=
  (w663906 hres hno T j hj I₀ E₀ s hpr).w152738
    (w636749 T.base T.w011900 l I₀) (T.mult - l) t

theorem w081321 (t : ℕ) :
    w217601 hres hno T j hj I₀ E₀ s hpr t ≫ (w663906 hres hno T j hj I₀ E₀ s hpr).proj t =
      s.w011900 t ≫ w714788 T j hj I₀ E₀ := by
  induction t with
  | zero =>
    have h0 : (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
      w498602 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 s).tow389887 hres hno hpr
    rw [w389887.v161519, h0, w501677, w570236.w019596, Iso.refl_hom]
    exact Category.comp_id _
  | succ t ih =>
    have w428092 := w169098 hres hno T j hj I₀ E₀ s hpr t
    have w173505 : s.w058096 t ≫ s.w011900 t = s.w011900 (t + 1) := by
      rw [w129261.w576399]
      exact w129261.w258410 s.tow129261 (Nat.le_succ t)
    have e1 : w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj (t + 1) =
        w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
            (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) :=
      congrArg (fun f => w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫ f)
        (w389887.w375097 (w663906 hres hno T j hj I₀ E₀ s hpr) t)
    have e2 : w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t ≫
            (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) =
        (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (w663906 hres hno T j hj I₀ E₀ s hpr).proj t :=
      (Category.assoc _ _ _).symm
    have w694113 : (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (w663906 hres hno T j hj I₀ E₀ s hpr).proj t =
        (s.w058096 t ≫ w217601 hres hno T j hj I₀ E₀ s hpr t) ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj t :=
      congrArg (fun f => f ≫ (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) w428092
    have w033666 : (s.w058096 t ≫ w217601 hres hno T j hj I₀ E₀ s hpr t) ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj t =
        s.w058096 t ≫ (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) :=
      Category.assoc _ _ _
    have w574061 : s.w058096 t ≫ (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) =
        s.w058096 t ≫ (s.w011900 t ≫ w714788 T j hj I₀ E₀) :=
      congrArg (fun f => s.w058096 t ≫ f) ih
    have w727708 : s.w058096 t ≫ (s.w011900 t ≫ w714788 T j hj I₀ E₀) =
        (s.w058096 t ≫ s.w011900 t) ≫ w714788 T j hj I₀ E₀ :=
      (Category.assoc _ _ _).symm
    have w586233 : (s.w058096 t ≫ s.w011900 t) ≫ w714788 T j hj I₀ E₀ =
        s.w011900 (t + 1) ≫ w714788 T j hj I₀ E₀ :=
      congrArg (fun f => f ≫ w714788 T j hj I₀ E₀) w173505
    exact e1.trans (e2.trans (w694113.trans (w033666.trans (w574061.trans (w727708.trans w586233)))))

end w027093

end w947660

end
