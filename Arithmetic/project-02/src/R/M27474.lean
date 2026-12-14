import Mathlib
import R.M94334
import R.M43716
import R.M66304
import R.M40120
import R.M09965
import R.M97060
import R.M18268
import R.M61815
import R.M12094
import R.M26590
import R.M25312
import R.M74765
import R.M91027
import R.M14553
import R.M27649

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

private noncomputable def w932670 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := ⨆ i, (J i).ideal U
  map_ideal_basicOpen := by
    intro U f
    simp only [Ideal.map_iSup]
    exact iSup_congr fun i => (J i).map_ideal_basicOpen U f

private theorem w839598 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (w932670 J).ideal U = ⨆ i, (J i).ideal U := rfl

private theorem w338064 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (⨆ i, J i).ideal U ≤ ⨆ i, (J i).ideal U := by
  have h : (⨆ i, J i) ≤ w932670 J := by
    refine iSup_le fun i => Scheme.IdealSheafData.le_def.mpr fun V => ?_
    rw [w839598 J V]
    exact le_iSup (fun i' => (J i').ideal V) i
  have h2 := Scheme.IdealSheafData.le_def.mp h U
  rwa [w839598 J U] at h2

private theorem w238012 {Y : Scheme.{u}} (F : Y.IdealSheafData)
    {A B : Y.IdealSheafData} (h : A ≤ B) : F * A ≤ F * B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  have e1 : (F * A).ideal U = F.ideal U * A.ideal U := rfl
  have e2 : (F * B).ideal U = F.ideal U * B.ideal U := rfl
  rw [e1, e2]
  exact Ideal.mul_mono le_rfl (Scheme.IdealSheafData.le_def.mp h U)

theorem w837351 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    w259068 k p P (⨆ i, J i) ≤ ⨆ i, w259068 k p P (J i) := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine le_trans (@w469413 k _ _ _ (w574930 k p U.1) (P.ideal U) _ _
    (w338064 J U)) ?_
  refine le_trans (@w265131 k _ _ _ (w574930 k p U.1) ι (P.ideal U)
    (fun i => (J i).ideal U)) ?_
  exact iSup_le fun i =>
    Scheme.IdealSheafData.le_def.mp (le_iSup (fun i' => w259068 k p P (J i')) i) U

theorem w656325 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r : ℕ)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    w376506 k p P r (⨆ i, J i) ≤ ⨆ i, w376506 k p P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      have h1 : w376506 k p P (r + 1) (⨆ i, J i)
          ≤ ⨆ i, w259068 k p P (w376506 k p P r (J i)) := by
        rw [w143696]
        exact le_trans (w587408 k p P ih)
          (w837351 k p P
            (fun i => w376506 k p P r (J i)))
      refine h1.trans (iSup_le fun i => le_iSup_of_le i ?_)
      exact le_of_eq (w143696 k p P r (J i)).symm

theorem w652900 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r n : ℕ)
    (J : ℕ → Y.IdealSheafData) :
    w376506 k p P r (⨆ l, ⨆ _ : l ≤ n, J l) ≤
      ⨆ l, ⨆ _ : l ≤ n, w376506 k p P r (J l) := by
  refine le_trans (w656325 k p P r
    (fun l => ⨆ _ : l ≤ n, J l)) ?_
  refine iSup_le fun l => ?_
  refine le_trans (w656325 k p P r (fun _ : l ≤ n => J l)) ?_
  exact iSup_le fun h => le_iSup_of_le l (le_iSup_of_le h le_rfl)

theorem w642956
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (w937731 : w537593 p Z (H :: E)) (w523757 : H ≤ Z) (hπ : w718279 π Z)
    (m : ℕ) (K : ℕ → X.IdealSheafData) (hK : ∀ l ≤ m, K l ≤ Z ^ (m - l))
    (hest : ∀ n < m,
      w636749 k p n (K 0) ≤
        ⨆ l, ⨆ _ : l ≤ n, w376506 k p H (n - l) (K l))
    (K' : ℕ → X₁.IdealSheafData)
    (hK' : ∀ l ≤ m, w642662 π Z ^ (m - l) * K' l = (K l).comap π)
    (n : ℕ) (hn : n < m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
    w636749 k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        w376506 k (π ≫ p) (w138317 π Z H) (n - l) (K' l) := by
  have w387345 : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
  show w636749 k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        w376506 k (π ≫ p) (w138317 π Z H) (n - l) (K' l)
  have w846563 : w700544 (w642662 π Z) := hπ.1
  have hK0 : K 0 ≤ Z ^ m := by simpa using hK 0 (Nat.zero_le m)
  have hA : ∀ l : ℕ, w636749 k p l (K 0) ≤ Z ^ (m - l) := fun l =>
    w885642 k p Z (K 0) (H :: E) w937731 m hK0 l
  obtain ⟨L, w514911⟩ : ∃ L : ℕ → X₁.IdealSheafData, ∀ l : ℕ,
      w642662 π Z ^ (m - l) * L l = (w636749 k p l (K 0)).comap π :=
    ⟨fun l => w419789 π Z (w636749 k p l (K 0)) (m - l) hπ (hA l),
      fun l => w270195 π Z (w636749 k p l (K 0)) (m - l) hπ (hA l)⟩
  have w262360 : L 0 = K' 0 := by
    refine w700544.w345241 (w846563.pow (m - 0)) ?_
    rw [w514911 0, hK' 0 (Nat.zero_le m), w022924]
  have w424931 : ∀ l, l ≤ n → L l ≤
      ⨆ j, ⨆ _ : j ≤ l,
        w376506 k (π ≫ p) (w138317 π Z H) (l - j) (K' j) := by
    intro l hl
    have hlm : l < m := lt_of_le_of_lt hl hn
    have key : ∀ j, j ≤ l → (w376506 k p H (l - j) (K j)).comap π ≤
        w642662 π Z ^ (m - l) *
          w376506 k (π ≫ p) (w138317 π Z H) (l - j) (K' j) := by
      intro j hj
      have hjm : j ≤ m := by omega
      have ha : l - j ≤ m - j := by omega
      have h3 := w456427 k p π Z H E w937731 w523757 hπ
        (K j) (m - j) (hK j hjm) (l - j) ha
      have h4 : K' j = w419789 π Z (K j) (m - j) hπ (hK j hjm) :=
        w088102 π Z (K j) (m - j) hπ (hK j hjm) (K' j) (hK' j hjm)
      have w382736 : m - j - (l - j) = m - l := by omega
      rw [h4, ← w382736]
      exact h3
    refine w700544.w767688 (w846563.pow (m - l)) ?_
    rw [w514911 l]
    refine le_trans (Scheme.IdealSheafData.comap_mono π (hest l hlm)) ?_
    refine le_trans (le_of_eq (w403815 π l
      (fun j => w376506 k p H (l - j) (K j)))) ?_
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_trans (key j hj) (w238012 _
      (le_iSup_of_le j (le_iSup_of_le hj le_rfl)))
  have w137697 := w011914
    k p π Z H E w937731 w523757 hπ (K 0) m L (fun l _ => w514911 l) n hn.le
  rw [w262360] at w137697
  refine le_trans w137697 (iSup_le fun l => iSup_le fun hl => ?_)
  refine le_trans (w889087 k (π ≫ p) (w138317 π Z H) (n - l)
    (w424931 l hl)) ?_
  refine le_trans (w652900 k (π ≫ p) (w138317 π Z H)
    (n - l) l
    (fun j => w376506 k (π ≫ p) (w138317 π Z H) (l - j) (K' j))) ?_
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [← w818686]
  have w321790 : n - l + (l - j) = n - j := by omega
  rw [w321790]
  exact le_iSup_of_le j (le_iSup_of_le (le_trans hj hl) le_rfl)

end w947660
