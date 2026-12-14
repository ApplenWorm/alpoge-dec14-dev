import Mathlib
import R.M25534
import R.M61719
import R.M29553
import R.M91027
import R.M00602
import R.M10244
import R.M33294
import R.M51575
import R.M76172
import R.M18104
import R.M01475
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w027805 (hres : w818840.{u})
    (hno : w662383.{u}) : Prop where
  w325045 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj = ⊤ →
            (w027093.w838976 T j hj).v225906 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (w027093.w838976 T j hj).v623521)
                (hpr : (w519411.w673309 s).w467916),
                (w027093.w663906 hres hno T j hj (w027093.w411859 T)
                      (w027093.w207566 T) s hpr).w817765
                  T.w011900 T.ideal T.mult T.boundary
  w905935 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj ≠ ⊤ →
            ∀ (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme)
                (w027093.w411115 T j hj)),
              (w027093.w410139 T j hj).v225906 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (w027093.w410139 T j hj).v623521)
                  (hpr : (w519411.w673309 s).w467916),
                  (w389887.w705578 (w027093.w411115 T j hj) hb
                        (w027093.w663906 hres hno T j hj
                          (w027093.w006557 T j hj)
                          (w027093.w969189 T j hj) s hpr)).w817765
                    T.w011900 T.ideal T.mult T.boundary
  w550687 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj ≠ ⊤ → (w027093.w410139 T j hj).v225906
  w345510 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj = ⊤ →
            (w027093.w838976 T j hj).v225906 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (w027093.w838976 T j hj).v623521)
                (hpr : (w519411.w673309 s).w467916),
                ∀ i ≤ s.length,
                  ∀ (x : ↥((w027093.w663906 hres hno T j hj
                            (w027093.w411859 T)
                            (w027093.w207566 T) s hpr).obj i)),
                    w900427 ((w027093.w663906 hres hno T j hj
                          (w027093.w411859 T)
                          (w027093.w207566 T) s hpr).w152738
                        T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  w676025 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj ≠ ⊤ →
            ∀ (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme)
                (w027093.w411115 T j hj)),
              (w027093.w410139 T j hj).v225906 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (w027093.w410139 T j hj).v623521)
                  (hpr : (w519411.w673309 s).w467916),
                  ∀ i ≤ s.length + 1,
                    ∀ (x : ↥((w389887.w705578 (w027093.w411115 T j hj) hb
                              (w027093.w663906 hres hno T j hj
                                (w027093.w006557 T j hj)
                                (w027093.w969189 T j hj) s hpr)).obj i)),
                      w900427 ((w389887.w705578 (w027093.w411115 T j hj) hb
                            (w027093.w663906 hres hno T j hj
                              (w027093.w006557 T j hj)
                              (w027093.w969189 T j hj) s hpr)).w152738
                          T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  w794767 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj = ⊤ →
            (w027093.w838976 T j hj).v225906 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (w027093.w838976 T j hj).v623521)
                (hpr : (w519411.w673309 s).w467916),
                w185976 (s.ideal s.length) T.mult = ∅ →
                  w185976 ((w027093.w663906 hres hno T j hj
                          (w027093.w411859 T)
                          (w027093.w207566 T) s hpr).w152738
                        T.ideal T.mult s.length) T.mult ∩
                      ↑(AlgebraicGeometry.Scheme.Hom.ker
                          (w027093.w217601 hres hno T j hj
                            (w027093.w411859 T)
                            (w027093.w207566 T) s hpr s.length)).support = ∅
  w883531 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj ≠ ⊤ →
            ∀ (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme)
                (w027093.w411115 T j hj)),
              (w027093.w410139 T j hj).v225906 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (w027093.w410139 T j hj).v623521)
                  (hpr : (w519411.w673309 s).w467916),
                  w185976 (s.ideal s.length) T.mult = ∅ →
                    w185976 ((w389887.w705578 (w027093.w411115 T j hj) hb
                            (w027093.w663906 hres hno T j hj
                              (w027093.w006557 T j hj)
                              (w027093.w969189 T j hj) s hpr)).w152738
                          T.ideal T.mult (s.length + 1)) T.mult ∩
                        (((AlgebraicGeometry.Scheme.Hom.ker
                            (w027093.w217601 hres hno T j hj
                              (w027093.w006557 T j hj)
                              (w027093.w969189 T j hj) s hpr s.length)).support :
                          Set ↥((w027093.w663906 hres hno T j hj
                              (w027093.w006557 T j hj)
                              (w027093.w969189 T j hj) s hpr).obj s.length))) = ∅
  w581857 :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : w389887 S) (d' : w389887 S') (hc : d.w467916) (hc' : d'.w467916),
          w543961 ψ d'.v751272 d.v751272 →
            w543961 φ (w146290 σ' d' hres hno hc').v751272
              (w146290 σ d hres hno hc).v751272
  w205893 :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : w389887 S) (d' : w389887 S') (hc : d.w467916) (hc' : d'.w467916),
          w095652 ψ d'.v751272 d.v751272 →
            w095652 φ (w146290 σ' d' hres hno hc').v751272
              (w146290 σ d hres hno hc).v751272
  w619565 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj = ⊤ →
            (w027093.w838976 T j hj).v225906 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (w027093.w838976 T j hj).v623521)
                (hpr : (w519411.w673309 s).w467916),
                ∀ i ≤ s.length,
                  ((w027093.w663906 hres hno T j hj (w027093.w411859 T)
                            (w027093.w207566 T) s hpr).w152738
                        T.ideal T.mult i).comap
                      (w027093.w217601 hres hno T j hj (w027093.w411859 T)
                        (w027093.w207566 T) s hpr i) = s.ideal i
  w370845 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          w027093.w411115 T j hj ≠ ⊤ →
            ∀ (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme)
                (w027093.w411115 T j hj)),
              (w027093.w410139 T j hj).v225906 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (w027093.w410139 T j hj).v623521)
                  (hpr : (w519411.w673309 s).w467916),
                  ∀ i ≤ s.length,
                    ((w389887.w705578 (w027093.w411115 T j hj) hb
                              (w027093.w663906 hres hno T j hj
                                (w027093.w006557 T j hj)
                                (w027093.w969189 T j hj) s hpr)).w152738
                          T.ideal T.mult (i + 1)).comap
                        (w027093.w217601 hres hno T j hj
                          (w027093.w006557 T j hj)
                          (w027093.w969189 T j hj) s hpr i) = s.ideal i
  w838070 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
        (T.v288993 L f).v225906 →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hj' : j < (T.v288993 L f).boundary.length),
            w027093.w411115 (T.v288993 L f) j hj' =
              (w027093.w411115 T j hj).comap
                (CategoryTheory.Limits.pullback.fst T.w011900 (w719513 T.base L f))
  w339301 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (Y : AlgebraicGeometry.Scheme.{u})
        (q : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        CategoryTheory.CategoryStruct.comp h T.w011900 = q →
          (T.w140027 Y q h).v225906 →
            ∀ (j : ℕ) (hj : j < T.boundary.length)
              (hj' : j < (T.w140027 Y q h).boundary.length),
              w027093.w411115 (T.w140027 Y q h) j hj' =
                (w027093.w411115 T j hj).comap h
  w625688 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (j : ℕ) (hj : j < T.boundary.length)
        (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData),
        T.mult = 1 →
          (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
                (CategoryTheory.CategoryStruct.comp (T.boundary.get ⟨j, hj⟩).subschemeι
                  T.w011900) J
                (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
                  (T.boundary.eraseIdx j))).v225906 →
            T.ideal = w896909 (T.boundary.get ⟨j, hj⟩).subschemeι J →
              w027093.w411115 T j hj = ⊤

theorem w027805.v810611 {hres : w818840.{u}}
    {hno : w662383.{u}} (h : w027805 hres hno) :
    w992598 hres hno :=
  { w134822 := fun T hV _ j hj =>
      w163476 T hV j hj
    w325045 := h.w325045
    w905935 := h.w905935
    w705145 := fun T hV j hj => w705145 T hV j hj
    w817081 := fun T hV w699123 w634891 j hj w512847 =>
      w027093.w366972 T hV w699123 w634891 j hj w512847
    w550687 := h.w550687
    w345510 := h.w345510
    w676025 := h.w676025
    w794767 := h.w794767
    w883531 := h.w883531
    w581857 := h.w581857
    w205893 := h.w205893
    w619565 := h.w619565
    w370845 := h.w370845
    w838070 := h.w838070
    w339301 := h.w339301
    w625688 := h.w625688
    w614504 := fun T hV j hj => w075417 T hV j hj
    w608603 := fun T hV j hj => w608603 T hV j hj
    w846938 := fun T hV j hj => w240515 T hV j hj }

end w947660

end
