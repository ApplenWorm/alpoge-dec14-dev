import Mathlib
import R.M25534
import R.M73586
import R.M43716
import R.M66304
import R.M03414
import R.M68617
import R.M78761
import R.M82921
import R.M97060
import R.M29553
import R.M62299
import R.M12810
import R.M10459
import R.M91027
import R.M37445
import R.M36499
import R.M64075
import R.M83030
import R.M11374
import R.M42939
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w143767 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) (hi : i < L.length)
    (hi' : i < (L.map (w138317 π Z) ++ [w642662 π Z]).length) :
    (L.map (w138317 π Z) ++ [w642662 π Z])[i]'hi'
      = w138317 π Z (L[i]'hi) := by
  have h1 : i < (L.map (w138317 π Z)).length := by
    rw [List.length_map]; exact hi
  exact (List.getElem_append_left h1).trans (List.getElem_map _)

private theorem w012579 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (hi' : L.length < (L.map (w138317 π Z) ++ [w642662 π Z]).length) :
    (L.map (w138317 π Z) ++ [w642662 π Z])[L.length]'hi'
      = w642662 π Z := by
  simp [List.getElem_append_right]

theorem w579109 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    (w442340 π Z L).get (w141035 π Z L j) = w138317 π Z (L.get j) := by
  simp only [List.get_eq_getElem]
  exact w143767 π Z L (j : ℕ) j.isLt _

theorem w986487 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (y : ↥Y) :
    y ∈ (w265349 L J).support ↔ ∀ j ∈ J, y ∈ (L.get j).support := by
  have hsup : ∀ A B : Y.IdealSheafData,
      y ∈ (A ⊔ B).support ↔ y ∈ A.support ∧ y ∈ B.support := by
    intro A B
    rw [Scheme.IdealSheafData.support_sup]
    exact Iff.rfl
  rw [w303932]
  induction J using Finset.induction_on with
  | empty =>
      have hbot : (⨆ j ∈ (∅ : Finset (Fin L.length)), L.get j) = ⊥ := by simp
      rw [hbot]
      constructor
      · intro _ j hj
        exact absurd hj (Finset.notMem_empty j)
      · intro _
        rw [w049242, w785511]
        exact bot_le
  | insert a s _ ih =>
      rw [Finset.iSup_insert, hsup, Finset.forall_mem_insert]
      exact and_congr_right fun _ => ih

theorem w679894 {X X' : Scheme.{u}}
    [IsLocallyNoetherian X'] (π : X' ⟶ X) (Z D : X.IdealSheafData) (x' : ↥X')
    (hx' : π x' ∉ Z.support) :
    x' ∈ (w138317 π Z D).support ↔ π x' ∈ D.support := by
  have hsupp : ((w138317 π Z D).support : Set ↥X') =
      closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) :=
    w805578 π Z D
  constructor
  · intro hx
    have h1 : x' ∈ closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) := by
      have h0 : x' ∈ ((w138317 π Z D).support : Set ↥X') := hx
      rw [hsupp] at h0
      exact h0
    have h2 : closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)))
        ⊆ ⇑π.base ⁻¹' ((D.support : Set ↥X)) := by
      refine closure_minimal (fun y hy => hy.1) ?_
      exact (Scheme.IdealSheafData.support D).isClosed.preimage π.base.hom.continuous
    exact h2 h1
  · intro hx
    have h3 : x' ∈ ⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)) := ⟨hx, hx'⟩
    have h4 := subset_closure h3
    rw [← hsupp] at h4
    exact h4

theorem w879370 (T : w933046.{u}) (X' : Scheme.{u})
    (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (J : Finset (Fin T.boundary.length)) (x' : ↥X') :
    x' ∈ (w265349 (w442340 π Z T.boundary)
            (Finset.image (w141035 π Z T.boundary) J)).support ↔
      ∀ j ∈ J, x' ∈ (w138317 π Z (T.boundary.get j)).support := by
  rw [w986487]
  constructor
  · intro h j hj
    have h1 := h (w141035 π Z T.boundary j) (Finset.mem_image_of_mem _ hj)
    rwa [w579109] at h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [w579109]
    exact h j hj

private theorem w527203 {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J : Finset (Fin L.length)) (x' : ↥X') (hx' : π x' ∉ Z.support) :
    x' ∈ (w265349 (w442340 π Z L) (J.image (w141035 π Z L))).support ↔
      π x' ∈ (w265349 L J).support := by
  rw [w986487, w986487]
  constructor
  · intro h j hj
    have h1 := h (w141035 π Z L j) (Finset.mem_image_of_mem _ hj)
    rw [w579109] at h1
    exact (w679894 π Z (L.get j) x' hx').mp h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [w579109]
    exact (w679894 π Z (L.get j) x' hx').mpr (h j hj)

private theorem w665442
    (T : w933046.{u}) (Z : T.scheme.IdealSheafData)
    (w752585 : w537593 T.w011900 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : w718279 π Z)
    [IsLocallyNoetherian X'] [NoetherianSpace ↥X']
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥X')
    (w378704 : IsIrreducible C')
    (w175699 : C' ⊆ (↑(w265349 (w442340 π Z T.boundary)
        (J.image (w141035 π Z T.boundary))).support : Set ↥X'))
    (w290672 : ∀ D : Set ↥X', IsIrreducible D → C' ⊆ D →
        D ⊆ (↑(w265349 (w442340 π Z T.boundary)
          (J.image (w141035 π Z T.boundary))).support : Set ↥X') → D = C')
    (w005195 : ↥X') (w474137 : IsGenericPoint w005195 C') :
    w005195 ∉ (w642662 π Z).support := by
  intro hmem
  have w333965 : π w005195 ∈ Z.support := by
    have h0 : w005195 ∈ (↑(Z.comap π).support : Set ↥X') := hmem
    rw [w799235 π Z] at h0
    exact h0
  have w270395 : w005195 ∈ (w265349 (w442340 π Z T.boundary)
      (J.image (w141035 π Z T.boundary))).support := w175699 w474137.mem
  have hpos := w304710
    T.w011900 π Z T.boundary hπ w752585 w005195 w333965
  obtain ⟨U, w272338, m, c, a, hinj, hnone, hsome⟩ := hpos
  have hlen : (T.boundary.map (w138317 π Z) ++ [w642662 π Z]).length
      = T.boundary.length + 1 := by simp
  have hnlt : T.boundary.length
      < (T.boundary.map (w138317 π Z) ++ [w642662 π Z]).length := by
    rw [hlen]; exact Nat.lt_succ_self _
  have w151702 :
      (T.boundary.map (w138317 π Z) ++ [w642662 π Z])[T.boundary.length]'hnlt
        = w642662 π Z := w012579 π Z T.boundary hnlt
  have hexists : ∃ t : Fin m, a T.boundary.length = some t := by
    cases hh : a T.boundary.length with
    | none =>
        exfalso
        have h0 := hnone T.boundary.length hnlt hh
        rw [w151702] at h0
        exact w762978 (w642662 π Z) U w005195 w272338 h0 hmem
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t₀, w561444⟩ := hexists
  have w511414 : w360251 (w642662 π Z) U = c.w230504 {t₀} := by
    have h0 := hsome T.boundary.length hnlt t₀ w561444
    rwa [w151702] at h0
  have w779278 : ∀ j : Fin T.boundary.length, ∃ t : Fin m,
      j ∈ J → (a (j : ℕ) = some t ∧
        w360251 (w138317 π Z (T.boundary.get j)) U = c.w230504 {t}) := by
    intro j
    by_cases hj : j ∈ J
    · have w350317 : (j : ℕ)
          < (T.boundary.map (w138317 π Z) ++ [w642662 π Z]).length := by
        rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
      have w913280 : (T.boundary.map (w138317 π Z)
            ++ [w642662 π Z])[(j : ℕ)]'w350317
          = w138317 π Z (T.boundary.get j) := by
        rw [List.get_eq_getElem]
        exact w143767 π Z T.boundary (j : ℕ) j.isLt w350317
      have w540401 : w005195 ∈ (w138317 π Z (T.boundary.get j)).support :=
        (w879370 T X' π Z J w005195).mp w270395 j hj
      cases hh : a (j : ℕ) with
      | none =>
          exfalso
          have h0 := hnone (j : ℕ) w350317 hh
          rw [w913280] at h0
          exact w762978 _ U w005195 w272338 h0 w540401
      | some t =>
          refine ⟨t, fun _ => ⟨rfl, ?_⟩⟩
          have h0 := hsome (j : ℕ) w350317 t hh
          rwa [w913280] at h0
    · exact ⟨t₀, fun h => absurd h hj⟩
  choose w048853 w216267 using w779278
  have w625625 : t₀ ∉ J.image w048853 := by
    intro hcon
    obtain ⟨j, hj, w268762⟩ := Finset.mem_image.mp hcon
    have h1 : a (j : ℕ) = some t₀ := by rw [(w216267 j hj).1, w268762]
    have w350317 : (j : ℕ)
        < (T.boundary.map (w138317 π Z) ++ [w642662 π Z]).length := by
      rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
    have h2 := hinj (j : ℕ) w350317 T.boundary.length hnlt t₀ h1 w561444
    exact absurd h2 (Nat.ne_of_lt j.isLt)
  have w563147 : w360251 (w265349 (w442340 π Z T.boundary)
        (J.image (w141035 π Z T.boundary))) U
      = ⨆ j' ∈ J.image (w141035 π Z T.boundary),
          w360251 ((w442340 π Z T.boundary).get j') U := by
    rw [w303932]
    exact w120771.w040572 U
      (fun j' => (w442340 π Z T.boundary).get j') _
  have w866331 : (⨆ j' ∈ J.image (w141035 π Z T.boundary),
          w360251 ((w442340 π Z T.boundary).get j') U)
      = ⨆ j ∈ J, w360251
          ((w442340 π Z T.boundary).get (w141035 π Z T.boundary j)) U :=
    Finset.iSup_finset_image
  have w723378 : (⨆ j ∈ J, w360251
          ((w442340 π Z T.boundary).get (w141035 π Z T.boundary j)) U)
      = ⨆ j ∈ J, c.w230504 {w048853 j} := by
    refine iSup_congr fun j => iSup_congr fun hj => ?_
    rw [w579109]
    exact (w216267 j hj).2
  have w675970 : (⨆ j ∈ J, c.w230504 {w048853 j}) = c.w230504 (J.image w048853) := by
    rw [w120771.w335881, Finset.iSup_finset_image]
  have hZU : w360251 (w265349 (w442340 π Z T.boundary)
        (J.image (w141035 π Z T.boundary))) U = c.w230504 (J.image w048853) :=
    w563147.trans (w866331.trans (w723378.trans w675970))
  obtain ⟨O, w420667, w313416, w916612⟩ := w748714
    ((↑(w265349 (w442340 π Z T.boundary)
        (J.image (w141035 π Z T.boundary))).support : Set ↥X'))
    (Scheme.IdealSheafData.support (w265349 (w442340 π Z T.boundary)
      (J.image (w141035 π Z T.boundary)))).isClosed C' w378704 w175699 w290672
  have w530441 : w005195 ∈ O := by
    obtain ⟨y, w598112, hyA⟩ := w313416
    exact (w474137.mem_open_set_iff w420667).mpr ⟨y, w916612 ⟨w598112, hyA⟩, w598112⟩
  obtain ⟨V, w485426, w525143⟩ :=
    AlgebraicGeometry.Scheme.w419453 (X := X') (x := w005195)
      (U := U ⊓ ⟨O, w420667⟩) ⟨w272338, w530441⟩
  have hVU : (V : X'.Opens) ≤ U := le_trans w525143 inf_le_left
  have w259312 : w360251 (w265349 (w442340 π Z T.boundary)
        (J.image (w141035 π Z T.boundary))) (V : X'.Opens)
      = (c.v243971 hVU).w230504 (J.image w048853) :=
    w575961 hVU c _ _ hZU
  have w736808 : w360251 (w642662 π Z) (V : X'.Opens)
      = (c.v243971 hVU).w230504 {t₀} :=
    w575961 hVU c _ _ w511414
  refine w418833 (π ≫ T.w011900) V.2
    (c.v243971 hVU) _ _ (J.image w048853) t₀ w625625 w259312 w736808 w005195 w485426 w270395 ?_
  rintro x ⟨hxA, hxV⟩
  have w940419 := w525143 hxV
  have w538510 : x ∈ O := w940419.2
  have hCE : C' ⊆ (↑(w642662 π Z).support : Set ↥X') :=
    (w474137.mem_closed_set_iff
      (Scheme.IdealSheafData.support (w642662 π Z)).isClosed).mp hmem
  exact hCE (w916612 ⟨w538510, hxA⟩)

theorem w610348 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ v932612 T.boundary J₀,
          ∀ (w825371 : IsOpen (⇑(w265349 T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞)) (X' : Scheme.{u})
            (π : X' ⟶ T.scheme),
            w718279 π (w890471 T.boundary J₀ 𝒞 w825371) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ v932612
                      (w442340 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)
                      (Finset.image
                        (w141035 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary) J),
                  ∀ w005195 : ↥X', IsGenericPoint w005195 C' →
                    w005195 ∉ (w642662 π (w890471 T.boundary J₀ 𝒞 w825371)).support ∧
                      ∃ C ∈ v932612 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              (↑(w642662 π
                                  (w890471 T.boundary J₀ 𝒞 w825371)).support : Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π w005195 = ξ := by
  intro T hT J₀ 𝒞 h𝒞 w825371 X' π hπ J C' hC' w005195 w474137
  have : IsNoetherian T.scheme := hT.v980632
  have : IsNoetherian X' := w090975 hπ
  have : IsLocallyNoetherian X' := inferInstance
  have : NoetherianSpace ↥X' := inferInstance
  obtain ⟨w378704, w175699, w290672⟩ := hC'
  have w752585 : w537593 T.w011900 (w890471 T.boundary J₀ 𝒞 w825371) T.boundary :=
    w613732.w164846 T hT J₀ 𝒞 h𝒞 w825371
  have w522169 : w005195 ∉ (w642662 π (w890471 T.boundary J₀ 𝒞 w825371)).support :=
    w665442 T _ w752585 X' π hπ J C' w378704 w175699 w290672 w005195 w474137
  have w840660 : π w005195 ∉ (w890471 T.boundary J₀ 𝒞 w825371).support := by
    intro hcon
    apply w522169
    have h0 : w005195 ∈ (↑((w890471 T.boundary J₀ 𝒞 w825371).comap π).support : Set ↥X') := by
      rw [w799235]
      exact hcon
    exact h0
  have w270395 : w005195 ∈ (w265349
      (w442340 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)
      (J.image (w141035 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary))).support :=
    w175699 w474137.mem
  have w892859 : π w005195 ∈ (w265349 T.boundary J).support :=
    (w527203 π _ T.boundary J w005195 w840660).mp w270395
  have w838422 : IsClosed ((w265349 T.boundary J).support : Set ↥T.scheme) :=
    (Scheme.IdealSheafData.support (w265349 T.boundary J)).isClosed
  have w250448 : closure ({π w005195} : Set ↥T.scheme)
      ⊆ ((w265349 T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr w892859) w838422
  have hmax : ∀ D : Set ↥T.scheme, IsIrreducible D → closure ({π w005195} : Set ↥T.scheme) ⊆ D →
      D ⊆ ((w265349 T.boundary J).support : Set ↥T.scheme) →
      D = closure ({π w005195} : Set ↥T.scheme) := by
    intro D w020534 hCD hDA
    obtain ⟨η, w845108⟩ : ∃ η : ↥T.scheme, IsGenericPoint η (closure D) :=
      QuasiSober.sober (IsIrreducible.closure w020534) isClosed_closure
    have w057391 : π w005195 ∈ closure D :=
      subset_closure (hCD (subset_closure (Set.mem_singleton _)))
    have w298658 : η ∉ (w890471 T.boundary J₀ 𝒞 w825371).support := by
      intro hcon
      apply w840660
      have h1 : closure D
          ⊆ (↑(w890471 T.boundary J₀ 𝒞 w825371).support : Set ↥T.scheme) := by
        rw [← w845108]
        exact closure_minimal (Set.singleton_subset_iff.mpr hcon)
          (Scheme.IdealSheafData.support (w890471 T.boundary J₀ 𝒞 w825371)).isClosed
      exact h1 w057391
    have hs : π w005195 ∈ closure ({η} : Set ↥T.scheme) := by
      rw [w845108]; exact w057391
    obtain ⟨x, w347252, w175872⟩ := w722203 π
      (w890471 T.boundary J₀ 𝒞 w825371) hπ η w298658 w005195 w840660 hs
    have w146984 : π x ∉ (w890471 T.boundary J₀ 𝒞 w825371).support := by
      rw [w347252]; exact w298658
    have w788451 : x ∈ (w265349
        (w442340 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)
        (J.image (w141035 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary))).support := by
      refine (w527203 π _ T.boundary J x w146984).mpr ?_
      have h1 : π x ∈ closure D := by
        rw [w347252]; exact w845108.mem
      exact (closure_minimal hDA w838422) h1
    have w889290 : closure ({x} : Set ↥X') ⊆ (↑(w265349
        (w442340 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)
        (J.image (w141035 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary))).support
          : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr w788451)
        (Scheme.IdealSheafData.support (w265349
          (w442340 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)
          (J.image (w141035 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)))).isClosed
    have w080671 : C' ⊆ closure ({x} : Set ↥X') :=
      (w474137.mem_closed_set_iff isClosed_closure).mp w175872
    have w476129 : closure ({x} : Set ↥X') = C' :=
      w290672 _ (IsIrreducible.closure isIrreducible_singleton) w080671 w889290
    have w298559 : x ∈ C' := by
      rw [← w476129]; exact subset_closure (Set.mem_singleton x)
    have w739124 : x ∈ closure ({w005195} : Set ↥X') := by
      rw [w474137.def]
      exact w298559
    have w365222 : π x ∈ closure ({π w005195} : Set ↥T.scheme) := by
      have hsub : closure ({w005195} : Set ↥X')
          ⊆ ⇑π.base ⁻¹' closure ({π w005195} : Set ↥T.scheme) := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
        · exact subset_closure (Set.mem_singleton _)
        · exact isClosed_closure.preimage π.base.hom.continuous
      exact hsub w739124
    refine Set.Subset.antisymm ?_ hCD
    have h2 : closure D ⊆ closure ({π w005195} : Set ↥T.scheme) := by
      rw [← w845108]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← w347252]; exact w365222
    exact fun z hz => h2 (subset_closure hz)
  have w968920 : closure ({π w005195} : Set ↥T.scheme) ∈ v932612 T.boundary J :=
    ⟨IsIrreducible.closure isIrreducible_singleton, w250448, hmax⟩
  have w296080 : closure ({π w005195} : Set ↥T.scheme) ∉ 𝒞 := by
    intro hcon
    apply w840660
    have h1 : π w005195 ∈ ⋃₀ 𝒞 := ⟨_, hcon, subset_closure (Set.mem_singleton _)⟩
    rw [← w534889 T hT J₀ 𝒞 h𝒞 w825371] at h1
    exact h1
  have w794002 : C' = closure ((⇑π ⁻¹' closure ({π w005195} : Set ↥T.scheme)) \
      (↑(w642662 π (w890471 T.boundary J₀ 𝒞 w825371)).support : Set ↥X')) := by
    apply Set.Subset.antisymm
    · rw [← w474137.def]
      refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      exact ⟨subset_closure (Set.mem_singleton _), w522169⟩
    · refine closure_minimal ?_ ?_
      · rintro x ⟨hx1, hx2⟩
        have w146984 : π x ∉ (w890471 T.boundary J₀ 𝒞 w825371).support := by
          intro hcon
          apply hx2
          have h0 : x ∈ (↑((w890471 T.boundary J₀ 𝒞 w825371).comap π).support
              : Set ↥X') := by
            rw [w799235]
            exact hcon
          exact h0
        obtain ⟨x₀, hx₀, hxx₀⟩ := w722203 π
          (w890471 T.boundary J₀ 𝒞 w825371) hπ (π w005195) w840660 x w146984 hx1
        have w747429 : x₀ = w005195 :=
          w149263 π (w890471 T.boundary J₀ 𝒞 w825371) hπ x₀ w005195
            (by rw [hx₀]; exact w840660) w840660 hx₀
        rw [w747429] at hxx₀
        rw [← w474137.def]
        exact hxx₀
      · rw [← w474137.def]
        exact isClosed_closure
  refine ⟨w522169, closure ({π w005195} : Set ↥T.scheme), w968920, w296080, w794002, ?_⟩
  intro ξ hgen
  have h0 : IsGenericPoint (π w005195) (closure ({π w005195} : Set ↥T.scheme)) := rfl
  exact IsGenericPoint.eq h0 hgen

end w947660

end
