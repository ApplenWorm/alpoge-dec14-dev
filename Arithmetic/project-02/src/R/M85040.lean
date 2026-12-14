import Mathlib
import R.M61719
import R.M98547
import R.M66304
import R.M09965
import R.M61815
import R.M29553
import R.M29073
import R.M16510
import R.M17658
import R.M80962
import R.M91027
import R.M17816
import R.M49351
import R.M37858
import R.M58810
import R.M58960
import R.M78482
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

namespace w394482

theorem w669950 : w654021.{u} := w349245

theorem w637613 : ∀ (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
    ∀ J : X.IdealSheafData,
      (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z :=
  w307343

theorem w869912 : ∀ (T : w933046.{u}), T.v225906 → ∀ (s : T.v623521) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.v482225 i) := by
  intro T hT s i hi
  have : AlgebraicGeometry.IsNoetherian (s.v482225 i) :=
    w570236.w052950 w653086 hT s i hi
  infer_instance

theorem w167590 : ∀ (T : w933046.{u}), T.v225906 → ∀ (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
    ∀ [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
      [AlgebraicGeometry.LocallyOfFiniteType q],
    w308203 T.base T.w011900 T.ideal T.mult →
    w308203 T.base q (T.ideal.comap h) T.mult := by
  intro T hT Y q f _ hq _ _ w766263
  subst hq
  have : AlgebraicGeometry.Smooth T.w011900 := hT.smooth
  refine w238461 T.base (f ≫ T.w011900) ?_
  intro i hi
  rw [w042610 T.base T.w011900 f i T.ideal,
    ← Scheme.IdealSheafData.w074049, ← Scheme.IdealSheafData.w074049]
  exact Scheme.IdealSheafData.comap_mono f (w308203.v049081 T.base T.w011900 w766263 hi)

theorem w996869 : w587954.{u} := by
  intro k _ _ X X₁ p _ _ π Z E w512847 hπ _ _ _ A μ hμ hA A₁ hA₁
  have hct : A₁ = w419789 π Z A μ hπ hA :=
    w088102 π Z A μ hπ hA A₁ hA₁
  have key := w927839 k p π Z E w512847 hπ A μ hA
    (μ - 1) (Nat.sub_le μ 1)
  have hsub : μ - (μ - 1) = 1 := by omega
  rw [hsub, pow_one] at key
  simp only [w716219]
  rw [hct]
  exact key

theorem w848244 : w698895.{u} :=
  w072840 w996869

theorem w145279 :
    ∀ (T : w933046.{u}) (s : T.v623521) (i : ℕ), i ≤ s.length → ∀ x : ↥(s.v482225 i),
      x ∈ w185976 (s.ideal i) T.mult →
      (s.w011900 i).base x ∈ w185976 T.ideal T.mult := by
  intro T s i
  induction i with
  | zero =>
      intro _ x hx
      rw [s.w263128, w067517] at hx
      rw [w129261.w019596]
      exact hx
  | succ n ih =>
      intro hn x hx
      have hn' : n < s.length := hn
      have h1 : (s.w058096 n).base x ∈ w185976 (s.ideal n) T.mult :=
        v403970.w463351 (s.w058096 n) (s.center n)
          (s.w836267 n hn') (s.ideal n) (s.ideal (n + 1)) T.mult
          (s.w723795 n hn') (s.w425098 n hn') hx
      have h2 := ih (le_of_lt hn') _ h1
      rw [w570236.w140919]
      exact h2

theorem w594257 : ∀ (T : w933046.{u}), T.v225906 → ∀ (s : T.v623521) (i : ℕ),
    i < s.length → ∀ x : ↥(s.v482225 i),
      x ∈ (((s.center i).support : Set ↥(s.v482225 i))) →
      (s.w011900 i).base x ∈ w185976 T.ideal T.mult := by
  intro T hT s i hi x hx
  exact w145279 T s i (le_of_lt hi) x (s.w425098 i hi hx)

theorem w414253 : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : w129261 X')
    (s : w129261 X), w543961 φ s' s →
    (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.v482225 i))).Nonempty) →
    (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.v482225 i))),
      (s.w011900 i).base x ∈ Set.range φ.base) →
    w095652 φ s' s := by
  intro X' X φ s' s hpb w713276 w086314
  exact hpb.w414253 (w585873 φ s w713276 w086314)

end w394482

end w947660

end
