import Mathlib
import R.M25534
import R.M73586
import R.M61719
import R.M97060
import R.M29553
import R.M91027
import R.M10244
import R.M76172
import R.M01475
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

noncomputable abbrev w838976 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    w933046.{u} :=
  w053637 T j hj (w411859 T) (w207566 T)

noncomputable abbrev w410139 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    w933046.{u} :=
  w053637 T j hj (w006557 T j hj) (w969189 T j hj)

theorem w298381 (T : w933046.{u}) (hV : T.v225906) :
    AlgebraicGeometry.IsNoetherian T.scheme :=
  hV.v980632

noncomputable def w663906 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    w389887 T.scheme :=
  w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr

noncomputable def w217601 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (n : ℕ) :
    (w519411.w673309 s).tow389887.obj n ⟶
      (w663906 hres hno T j hj I₀ E₀ s hpr).obj n :=
  w376695 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr n

theorem w800443 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (n : ℕ) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).center n =
      w896909 (w217601 hres hno T j hj I₀ E₀ s hpr n) (s.center n) := by
  exact w546611 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr n

theorem w125138
    (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (w217601 hres hno T j hj I₀ E₀ s hpr n) := by
  exact w007384 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr n

theorem w380489 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).length = s.length := by
  exact w963059 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr

end w027093

structure w676715 (hres : w818840.{u})
    (hno : w662383.{u}) : Prop where
  w134822 : ∀ (T : w933046.{u}), T.v225906 → T.w498137 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        w027093.w411115 T j hj ^ T.mult * J = T.ideal
  w325045 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj = ⊤ → (w027093.w838976 T j hj).v225906 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w838976 T j hj).v623521)
        (hpr : (w519411.w673309 s).tow389887.w467916),
        (w027093.w663906 hres hno T j hj (w027093.w411859 T)
            (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary
  w905935 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj ≠ ⊤ →
      ∀ (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj)),
      (w027093.w410139 T j hj).v225906 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w410139 T j hj).v623521)
        (hpr : (w519411.w673309 s).tow389887.w467916),
        (w389887.w705578 (w027093.w411115 T j hj) hb
            (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
              (w027093.w969189 T j hj) s hpr)).w817765
          T.w011900 T.ideal T.mult T.boundary
  w705145 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      w718279 (𝟙 T.scheme) (w027093.w411115 T j hj)
  w206568 : ∀ (T : w933046.{u}), T.v225906 →
    (w185976 T.ideal T.mult).Nonempty →
    ∀ (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
      (E₀ : List T.scheme.IdealSheafData),
      (w027093.w053637 T j hj I₀ E₀).dim < T.dim
  w817081 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj = ⊤ → (w027093.w838976 T j hj).v225906
  w550687 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj ≠ ⊤ → (w027093.w410139 T j hj).v225906
  w345510 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj = ⊤ → (w027093.w838976 T j hj).v225906 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w838976 T j hj).v623521)
        (hpr : (w519411.w673309 s).tow389887.w467916) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((w027093.w663906 hres hno T j hj (w027093.w411859 T)
            (w027093.w207566 T) s hpr).obj i),
          w900427 ((w027093.w663906 hres hno T j hj (w027093.w411859 T)
            (w027093.w207566 T) s hpr).w152738 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  w676025 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj ≠ ⊤ →
      ∀ (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj)),
      (w027093.w410139 T j hj).v225906 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w410139 T j hj).v623521)
        (hpr : (w519411.w673309 s).tow389887.w467916) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((w389887.w705578 (w027093.w411115 T j hj) hb
            (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
              (w027093.w969189 T j hj) s hpr)).obj i),
          w900427 ((w389887.w705578 (w027093.w411115 T j hj) hb
            (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
              (w027093.w969189 T j hj) s hpr)).w152738 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  w794767 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj = ⊤ → (w027093.w838976 T j hj).v225906 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w838976 T j hj).v623521)
        (hpr : (w519411.w673309 s).tow389887.w467916),
        w185976 (s.ideal s.length) T.mult = (∅ : Set ↥(s.v482225 s.length)) →
        (w185976 ((w027093.w663906 hres hno T j hj (w027093.w411859 T)
              (w027093.w207566 T) s hpr).w152738 T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (w027093.w217601 hres hno T j hj
                (w027093.w411859 T) (w027093.w207566 T) s hpr
                s.length)).support :
              Set ↥((w027093.w663906 hres hno T j hj (w027093.w411859 T)
                (w027093.w207566 T) s hpr).obj s.length))) = ∅
  w883531 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj ≠ ⊤ →
      ∀ (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj)),
      (w027093.w410139 T j hj).v225906 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w410139 T j hj).v623521)
        (hpr : (w519411.w673309 s).tow389887.w467916),
        w185976 (s.ideal s.length) T.mult = (∅ : Set ↥(s.v482225 s.length)) →
        (w185976 ((w389887.w705578 (w027093.w411115 T j hj) hb
                (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
                  (w027093.w969189 T j hj) s hpr)).w152738 T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (w027093.w217601 hres hno T j hj
                (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr
                s.length)).support :
              Set ↥((w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
                (w027093.w969189 T j hj) s hpr).obj s.length))) = ∅
  w524978 : ∀ (T : w933046.{u}), T.v225906 → 1 ≤ T.mult → ∀ s : T.v623521,
    (w519411.w673309 s).tow389887.w467916
  w581857 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : w389887 S) (d' : w389887 S') (hc : d.w467916)
        (hc' : d'.w467916),
        w543961 ψ d'.v751272 d.v751272 →
        w543961 φ (w146290 σ' d' hres hno hc').v751272
          (w146290 σ d hres hno hc).v751272
  w205893 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : w389887 S) (d' : w389887 S') (hc : d.w467916)
        (hc' : d'.w467916),
        w095652 ψ d'.v751272 d.v751272 →
        w095652 φ (w146290 σ' d' hres hno hc').v751272
          (w146290 σ d hres hno hc).v751272
  w619565 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj = ⊤ → (w027093.w838976 T j hj).v225906 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w838976 T j hj).v623521)
        (hpr : (w519411.w673309 s).tow389887.w467916) (i : ℕ),
        i ≤ s.length →
        ((w027093.w663906 hres hno T j hj (w027093.w411859 T)
              (w027093.w207566 T) s hpr).w152738 T.ideal T.mult i).comap
            (w027093.w217601 hres hno T j hj (w027093.w411859 T)
              (w027093.w207566 T) s hpr i) = s.ideal i
  w370845 : ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
    T.w634298 hV.w921582 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      w027093.w411115 T j hj ≠ ⊤ →
      ∀ (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj)),
      (w027093.w410139 T j hj).v225906 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w410139 T j hj).v623521)
        (hpr : (w519411.w673309 s).tow389887.w467916) (i : ℕ),
        i ≤ s.length →
        ((w389887.w705578 (w027093.w411115 T j hj) hb
              (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
                (w027093.w969189 T j hj) s hpr)).w152738 T.ideal T.mult
              (i + 1)).comap
            (w027093.w217601 hres hno T j hj (w027093.w006557 T j hj)
              (w027093.w969189 T j hj) s hpr i) = s.ideal i
  w838070 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.v288993 L f).v225906 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.v288993 L f).boundary.length),
      w027093.w411115 (T.v288993 L f) j hj' =
        (w027093.w411115 T j hj).comap
          (pullback.fst T.w011900 (w719513 T.base L f))
  w339301 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      (T.w140027 Y q h).v225906 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.w140027 Y q h).boundary.length),
      w027093.w411115 (T.w140027 Y q h) j hj' =
        (w027093.w411115 T j hj).comap h
  w625688 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).v225906 →
      T.ideal = w896909 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      w027093.w411115 T j hj = ⊤
  w359232 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
        connectedComponent x ⊆
          ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}
  w614504 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((w027093.w411115 T j hj).subschemeι ≫ T.w011900)
  w608603 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      w537593 T.w011900 (w027093.w411115 T j hj) T.boundary
  w846938 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((w027093.w411115 T j hj).support : Set ↥T.scheme)) ⊆
        w185976 T.ideal T.mult

end w947660
