import Mathlib
import R.M25534
import R.M07676
import R.M73586
import R.M61719
import R.M97060
import R.M29553
import R.M18840
import R.M91027
import R.M89387
import R.M30102
import R.M10244
import R.M51575
import R.M76172
import R.M01475
import R.M28606
import R.M88987
import R.M07460
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w440701 (X : Scheme.{u}) [Nonempty ↥X] :
    topologicalKrullDim ↥X ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (IrreducibleCloseds ↥X) = ⊥ := hb
  have hE : IsEmpty (IrreducibleCloseds ↥X) := Order.krullDim_eq_bot_iff.mp hb'
  obtain ⟨x⟩ := ‹Nonempty ↥X›
  exact hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem w880388 (X : Scheme.{u}) [Nonempty ↥X] : 1 ≤ w217395 X := by
  rw [w778006]
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (w440701 X)
  rw [← hn, w472781]
  exact Nat.le_add_left 1 _

theorem w656736 (X : Scheme.{u}) [IsEmpty ↥X] : w217395 X = 0 := by
  have hE : IsEmpty (IrreducibleCloseds ↥X) := by
    constructor
    intro C
    obtain ⟨x, -⟩ := C.2.1
    exact isEmptyElim x
  have h : topologicalKrullDim ↥X = ⊥ := Order.krullDim_eq_bot_iff.mpr hE
  rw [w778006, h, w496210]

private theorem w511684 {X : Scheme.{u}} (D : X.IdealSheafData) :
    Nonempty (↥D.subscheme ≃ₜ ↥(Set.range ⇑D.subschemeι)) :=
  ⟨(Scheme.Hom.isClosedEmbedding D.subschemeι).toIsEmbedding.toHomeomorph⟩

private theorem w441774 {X : Scheme.{u}} (D : X.IdealSheafData) :
    IsClosed (Set.range ⇑D.subschemeι) :=
  (Scheme.Hom.isClosedEmbedding D.subschemeι).isClosed_range

theorem w181579 (X : Scheme.{u}) [Nonempty ↥X]
    (hfin : topologicalKrullDim ↥X < ⊤) (D : X.IdealSheafData) (hD : w700544 D) :
    w217395 D.subscheme < w217395 X := by
  rcases isEmpty_or_nonempty ↥D.subscheme with hem | w713276
  · have := hem
    rw [w656736 D.subscheme]
    exact lt_of_lt_of_le Nat.zero_lt_one (w880388 X)
  · have := w713276
    obtain ⟨e⟩ := w511684 D
    have hrange : Set.range ⇑D.subschemeι = (D.support : Set ↥X) :=
      Scheme.IdealSheafData.range_subschemeι D
    refine w953075 X D.subscheme (Set.range ⇑D.subschemeι)
      (w441774 D) ?_ ?_ hfin e
    · exact Set.range_nonempty _
    · intro C hC hsub
      rw [hrange] at hsub
      exact hD.w681368 hC hsub

theorem w870117 {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (P : Set X) : IsOpen {x : X | connectedComponent x ⊆ P} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, w701224 X x,
    mem_connectedComponent⟩
  intro y hy
  show connectedComponent y ⊆ P
  rw [← connectedComponent_eq hy]
  exact hx

theorem w191189 (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] (D : X.IdealSheafData) (P : Set ↥X) :
    IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' P} := by
  have := w947660.w105573 D
  exact w870117 _

theorem w078019 (T : w933046.{u}) (hV : T.v225906) (_hm : 1 ≤ T.mult)
    (s : T.v623521) : (w519411.w673309 s).tow389887.w467916 :=
  w570236.w276155 w653086 hV s

theorem w359232 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult} := by
  have := hV.v980632
  have hN : NoetherianSpace ↥T.scheme := inferInstance
  obtain ⟨e⟩ := w511684 (T.boundary.get ⟨j, hj⟩)
  have : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherianSpace_of_surjective _ e.symm.continuous e.symm.surjective
  exact w870117 _

theorem w171512 (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult} :=
  w191189 T.scheme
    (T.boundary.get ⟨j, hj⟩) (w185976 T.ideal T.mult)

private theorem w175527 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
  simp

theorem w206568 (T : w933046.{u}) (hV : T.v225906)
    (w713276 : (w185976 T.ideal T.mult).Nonempty) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) :
    (w027093.w053637 T j hj I₀ E₀).dim < T.dim := by
  obtain ⟨x, -⟩ := w713276
  have : Nonempty ↥T.scheme := ⟨x⟩
  have w361782 : w208929 T.w011900 (T.boundary.get ⟨j, hj⟩) :=
    hV.w240350.1 _ (w175527 T j hj)
  have w846563 : w700544 (T.boundary.get ⟨j, hj⟩) := w361782.1
  have hlt := w181579 T.scheme
    hV.w658591 (T.boundary.get ⟨j, hj⟩) w846563
  exact hlt

structure w992598 (hres : w818840.{u})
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

theorem w992598.tow872074 {hres : w818840.{u}}
    {hno : w662383.{u}} (h : w992598 hres hno) :
    w676715 hres hno where
  w134822 := h.w134822
  w325045 := h.w325045
  w905935 := h.w905935
  w705145 := h.w705145
  w206568 := fun T hV w713276 j hj I₀ E₀ => w206568 T hV w713276 j hj I₀ E₀
  w817081 := h.w817081
  w550687 := h.w550687
  w345510 := h.w345510
  w676025 := h.w676025
  w794767 := h.w794767
  w883531 := h.w883531
  w524978 := fun T hV hm s => w078019 T hV hm s
  w581857 := h.w581857
  w205893 := h.w205893
  w619565 := h.w619565
  w370845 := h.w370845
  w838070 := h.w838070
  w339301 := h.w339301
  w625688 := h.w625688
  w359232 := fun T hV j hj => w359232 T hV j hj
  w614504 := h.w614504
  w608603 := h.w608603
  w846938 := h.w846938

end w947660

end
