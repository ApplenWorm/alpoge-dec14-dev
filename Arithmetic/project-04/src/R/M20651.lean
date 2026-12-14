import Mathlib
import R.M61719
import R.M88821
import R.M40490
import R.M04576
import R.M28136
import R.M84508
import R.M64734
import R.M78985
import R.M40628
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w598715 {A C : Scheme.{u}} (h : A ⟶ C) (x : ↥A) :
    x ∉ ((⊤ : C.IdealSheafData).comap h).support := by
  rw [Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.support_top]
  intro hx
  have hx' : x ∈ ((⊥ : TopologicalSpace.Closeds ↥A) : Set ↥A) := hx
  simp at hx'

theorem w614821 {X : Scheme.{u}} (s : w129261 X)
    (h : w543961 (𝟙 X) s s) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨r, _e, _hlt, hmono, htop, hsupp, -⟩ := h
  have w388285 : ∀ i : ℕ, i ≤ s.length → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 : r n < r (n + 1) := hmono n (n + 1) hn (Nat.lt_succ_self n)
      have h2 : n ≤ r n := ih (Nat.le_of_succ_le hn)
      omega
  have w345350 : ∀ d i : ℕ, i + d = s.length → r i + d ≤ s.length := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hii : i = s.length := by omega
      subst hii
      rw [htop]
      omega
    | succ m ih =>
      intro i hi
      have hi1 : (i + 1) + m = s.length := by omega
      have h2 := ih (i + 1) hi1
      have h3 : r i < r (i + 1) := hmono i (i + 1) (by omega) (Nat.lt_succ_self i)
      omega
  have w801676 : ∀ i : ℕ, i ≤ s.length → r i = i := by
    intro i hi
    have h1 := w388285 i hi
    have h2 := w345350 (s.length - i) i (by omega)
    omega
  intro i hi hc
  obtain ⟨x, hx⟩ := (hsupp i hi).mpr ⟨i, hi, w801676 i hi.le⟩
  rw [hc] at hx
  exact w598715 _ x hx

theorem w364034.w263337 (B : w364034.{u}) (hB : w999828 B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    ∀ i : ℕ, i < (B k Y p).length → (B k Y p).center i ≠ ⊤ :=
  w614821 (B k Y p) (hB k Y Y p p (𝟙 Y) (Category.id_comp p))

theorem w689722 (B : w364034.{u}) : w097101 B := by
  intro w642795 hfe F hF k _ _ X f _ _ _ K _ _ _ _
  obtain ⟨W, c, g, w799750, w361170, w262622, w162790, w502437, w772283, w809154, w079983, w762298, w963139, w515234,
    w284606, w350522, w976013⟩ := w426380 X f K
  have := w799750
  have := w361170
  have := w262622
  have := w162790
  have := w502437
  have := w772283
  have := w809154
  have := w079983
  have := w762298
  have := w963139
  have := w515234
  have := w284606
  have h0 : w095652 (w485544 f K)
      ((F k X f).w254409 (w485544 f K)) (F k X f) :=
    w804897 _ _
  have hw : w095652 g
      (((F k X f).w254409 (w485544 f K)).w254409 g)
      ((F k X f).w254409 (w485544 f K)) :=
    w804897 _ _
  have hcomp := hw.comp h0
  rw [w976013] at hcomp
  have w475758 : w095652 c (B k W (c ≫ f)) (F k X f) :=
    hF k X f W (c ≫ f) c rfl AlgebraicGeometry.Surjective.surj
  have w858620 : w095652 (w485544 (c ≫ f) K)
      (B K (v288993 (c ≫ f) K) (w802283 (c ≫ f) K)) (B k W (c ≫ f)) :=
    hfe k W (c ≫ f) K
  have w649766 := hcomp.v633342 (w858620.comp w475758)
  have w848656 := w364034.w263337 B w642795 K (v288993 (c ≫ f) K)
      (w802283 (c ≫ f) K)
  have w214820 := (w129261.v472058.w284677 w649766).trans (w129261.w006192 _ w848656)
  have h₂ : w095652 g (B K (v288993 (c ≫ f) K) (w802283 (c ≫ f) K))
      (F K (v288993 f K) (w802283 f K)) :=
    hF K (v288993 f K) (w802283 f K) (v288993 (c ≫ f) K)
      (w802283 (c ≫ f) K) g w350522 AlgebraicGeometry.Surjective.surj
  have hdesc := w095652.v478784 hw.w284677 h₂ w214820
  exact h0.w460277.v230986 hdesc

end w947660

end
