import Mathlib
import R.M25534
import R.M98547
import R.M66304
import R.M09965
import R.M97060
import R.M97966
import R.M78106
import R.M29553
import R.M55916
import R.M78985
import R.M91027
import R.M49707
import R.M87560
import R.M30118
import R.M77298
import R.M16430
import R.M04346
import R.M20838
import R.M88987
import R.M07460
import R.M47355
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w291689

private theorem w599424 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w570236 p I m E) (hm : 1 ≤ m)
    (w387345 : ∀ i, i ≤ s.length → AlgebraicGeometry.Smooth (w570236.w468724 s i))
    (hno : ∀ i, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.v482225 i))
    (i : ℕ) (hi : i < s.length) (z : s.v482225 (i + 1))
    (hz : z ∈ w185976 (s.ideal (i + 1)) m) :
    (s.w058096 i) z ∈ w185976 (s.ideal i) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have := w387345 i hi.le
  have := hno (i + 1) hi
  have w937731 : w537593 (w570236.w468724 s i) (s.center i) (s.boundary i) := by
    rw [w570236.w636240]
    exact s.w164846 i hi
  have w472461 : (↑(s.center i).support : Set (s.v482225 i)) ⊆ w185976 (s.ideal i) n :=
    (s.w425098 i hi).trans
      (w178857 (s.ideal i) (Nat.le_succ n))
  have hI : s.ideal i ≤ s.center i ^ n :=
    w545916 (w570236.w468724 s i) (s.center i) (s.ideal i)
      (s.boundary i) w937731 n w472461
  have hpb : w718279 (s.w058096 i) (s.center i) := s.w836267 i hi
  have key := w055247 k
      (w570236.w468724 s i) (s.w058096 i) (s.center i) (s.boundary i) w937731 hpb
      (s.ideal i) n hI
  have hmul : w642662 (s.w058096 i) (s.center i) ^ n *
      (w642662 (s.w058096 i) (s.center i) * s.ideal (i + 1))
      = (s.ideal i).comap (s.w058096 i) := by
    rw [← mul_assoc, ← pow_succ]
    exact s.w723795 i hi
  have heq := w088102 (s.w058096 i) (s.center i) (s.ideal i) n hpb hI
      (w642662 (s.w058096 i) (s.center i) * s.ideal (i + 1)) hmul
  have hz' : z ∈ w185976
      (w642662 (s.w058096 i) (s.center i) * s.ideal (i + 1)) (n + 1) := by
    rw [w995370] at hz ⊢
    exact hz.trans ((self_le_add_left _ _).trans
      (w926251 (w642662 (s.w058096 i) (s.center i))
        (s.ideal (i + 1)) z))
  rw [heq] at hz'
  exact key hz'

private theorem w192317 {T : w933046.{u}} (hV : T.v225906) (s : T.v623521) :
    ∀ i, i ≤ s.length → ∀ z : s.v482225 i,
      z ∈ w185976 (s.ideal i) T.mult → (s.w011900 i) z ∈ w185976 T.ideal T.mult := by
  have := hV.charZero
  intro i
  induction i with
  | zero =>
      intro _ z hz
      rw [w742701 s, w570236.w019596 s, w067517] at hz
      rw [w570236.w019596 s]
      exact hz
  | succ i ih =>
      intro hi z hz
      rw [w570236.w140919]
      refine ih (Nat.le_of_succ_le hi) _ ?_
      exact w599424 s hV.one_le_mult
        (fun j hj => w570236.w440928 w653086 hV s j hj)
        (fun j hj => w570236.w052950 w653086 hV s j hj)
        i (Nat.lt_of_succ_le hi) z hz

theorem w961529
    {T : w933046.{u}} (hV : T.v225906) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    (hempty : (⇑h ⁻¹' w185976 T.ideal T.mult) = ∅) (s : T.v623521) :
    ∀ i < s.length, ∀ z : s.v482225 i, z ∈ (s.center i).support →
      ∀ y : Y, h y ≠ (s.w011900 i) z := by
  intro i hi z hz y hy
  have hz' : z ∈ (↑((s.center i).support) : Set (s.v482225 i)) := hz
  have w100591 : z ∈ w185976 (s.ideal i) T.mult := s.w425098 i hi hz'
  have w102701 := w192317 hV s i hi.le z w100591
  rw [← hy] at w102701
  have hmem : y ∈ (⇑h ⁻¹' w185976 T.ideal T.mult) := w102701
  rw [hempty] at hmem
  simp at hmem

theorem w582900
    {T : w933046.{u}} (hV : T.v225906) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat h]
    (hempty : (⇑h ⁻¹' w185976 T.ideal T.mult) = ∅) (s : T.v623521)
    (B' : w129261 Y) (hB' : B'.length = 0) :
    w543961 h B' s.tow129261 := by
  have w986228 := w961529 hV h hempty s
  refine (w648944.w134502
      (w648944.w921632 h (w389887.w572565 s.tow129261) ?_
        (w389887.w572565 B') ?_)).w030392
  · intro i hi z hz y
    rw [w389887.w293577]
    exact w986228 i hi z hz y
  · exact hB'

theorem w743323
    (hres : w818840.{u})
    (L : w015599.{u}) (j : ℕ) (T : w933046.{u})
    (hV : T.v225906) (_hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
    (w004656 : ((T.w140027 Y q h).w430183 E').v225906)
    (_hne : (w185976 T.ideal T.mult).Nonempty)
    (hempty : w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult = ∅)
    (B' : w129261 Y) (hB' : B'.length = 0) :
    w543961 h B' ((w605563 hres).w645358 L j T).tow129261 := by
  have := hV.charZero
  have := hV.smooth
  have hsub : (⇑h ⁻¹' w185976 T.ideal T.mult) ⊆ ∅ := by
    intro y hy
    have hy' : y ∈ w185976 (T.ideal.comap h) T.mult := by
      rw [w193103 T.base T.w011900 h T.ideal T.mult]
      exact hy
    have hy2 : y ∈ w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult := hy'
    rw [hempty] at hy2
    exact hy2
  exact w582900 hV h (Set.subset_empty_iff.mp hsub)
    ((w605563 hres).w645358 L j T) B' hB'

end w291689

end w947660

end
