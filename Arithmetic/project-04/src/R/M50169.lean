import Mathlib
import R.M09175
import R.M25534
import R.M00076
import R.M09965
import R.M97060
import R.M29553
import R.M20108
import R.M17658
import R.M80962
import R.M91027
import R.M37205
import R.M28420
import R.M20838
import R.M04777
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

variable {X : Scheme.{u}}

private theorem w890686 {α : Type*} {N : Type*} [CommMonoid N]
    (E : List α) (f : α → N) (y : N) :
    y ∈ Submonoid.closure (f '' {D | D ∈ E}) ↔
      ∃ a : Fin E.length → ℕ, y = ∏ i, f (E.get i) ^ a i := by
  constructor
  · intro hy
    induction hy using Submonoid.closure_induction with
    | mem z hz =>
        obtain ⟨D, hD, rfl⟩ := hz
        have hD' : D ∈ E := hD
        obtain ⟨i, hi⟩ := List.get_of_mem hD'
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        have h1 : (∏ j, f (E.get j) ^ (if j = i then 1 else 0))
            = f (E.get i) ^ (if i = i then 1 else 0) :=
          Finset.prod_eq_single i (fun j _ hj => by simp [hj])
            (fun h => absurd (Finset.mem_univ i) h)
        rw [h1, hi]
        simp
    | one => exact ⟨fun _ => 0, by simp⟩
    | mul z w hz hw ihz w765121 =>
        obtain ⟨a, rfl⟩ := ihz
        obtain ⟨b, rfl⟩ := w765121
        refine ⟨a + b, ?_⟩
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  · rintro ⟨a, rfl⟩
    apply Submonoid.prod_mem
    intro i _
    exact pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem f (by simp))) _

theorem w900416 (E : List X.IdealSheafData)
    (M : X.IdealSheafData) :
    w872467 E M ↔ ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  unfold w872467
  refine forall_congr' fun x => exists_congr fun U => and_congr_right fun _ => ?_
  exact (w890686 E (fun D : X.IdealSheafData => D.comap U.ι)
    (M.comap U.ι)).symm

theorem w028507 {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} (hM : w872467 E M) :
    w872467 E' M := by
  rw [w900416] at hM ⊢
  intro x
  obtain ⟨U, hxU, hMU⟩ := hM x
  refine ⟨U, hxU, Submonoid.mem_closure.mp hMU _ ?_⟩
  rintro y ⟨D, hD, rfl⟩
  by_cases w012884 : D = ⊤
  · have h1 : D.comap U.ι = 1 := by
      rw [w012884]
      simp
    show D.comap U.ι ∈ _
    rw [h1]
    exact Submonoid.one_mem _
  · exact Submonoid.subset_closure ⟨D, h D hD w012884, rfl⟩

theorem w479802 {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} (hM : w872467 E M) :
    w872467 E' M := by
  refine w028507 (fun D hD w012884 => ?_) hM
  have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, w012884⟩
  rw [h] at hmem
  obtain ⟨w970705, -⟩ := hmem
  exact w970705

theorem w253385 {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {I M N : X.IdealSheafData} (hs : w879862 E I M N) :
    w879862 E' I M N := by
  refine ⟨hs.eq_mul, ?_, w479802 h hs.monomial, ?_⟩
  · intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (hs.w555017 hx)
    have w012884 : D ≠ ⊤ := by
      intro w378312
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.w241542 D).1 w378312
      rw [hempty] at hxD
      simp at hxD
    have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, w012884⟩
    rw [h] at hmem
    obtain ⟨w970705, -⟩ := hmem
    exact Set.mem_iUnion₂.2 ⟨D, w970705, hxD⟩
  · intro D hD C hC hCD w357194
    by_cases w012884 : D = ⊤
    · exfalso
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.w241542 D).1 w012884
      obtain ⟨y, hy⟩ := hC.nonempty
      have hy' := hCD hy
      rw [hempty] at hy'
      simp at hy'
    · have hmem : D ∈ {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := ⟨hD, w012884⟩
      rw [← h] at hmem
      obtain ⟨w970705, -⟩ := hmem
      exact hs.w716046 D w970705 C hC hCD w357194

private theorem w694934 (E : List X.IdealSheafData)
    (D : X.IdealSheafData) :
    D ∈ w933046.w063304 E ↔ D ∈ E ∧ D ≠ ⊤ := by
  classical
  simp [w933046.w063304, List.mem_filter]

theorem w933046.w189128.w648915 {E E' : List X.IdealSheafData}
    (h : w933046.w189128 E E') :
    {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := by
  have hE : w933046.w063304 E = w933046.w063304 E' :=
    (w933046.w384787 E E').1 h
  ext D
  constructor
  · intro hD
    have hD' := (w694934 E D).2 hD
    rw [hE] at hD'
    exact (w694934 E' D).1 hD'
  · intro hD
    have hD' := (w694934 E' D).2 hD
    rw [← hE] at hD'
    exact (w694934 E D).1 hD'

theorem w490928 {E E' : List X.IdealSheafData}
    (h : w933046.w189128 E E') (M : X.IdealSheafData) :
    w872467 E M ↔ w872467 E' M :=
  ⟨fun hM => w479802 h.w648915 hM,
    fun hM => w479802 h.symm.w648915 hM⟩

theorem w146479 {E E' : List X.IdealSheafData}
    (h : w933046.w189128 E E') (I M N : X.IdealSheafData) :
    w879862 E I M N ↔ w879862 E' I M N :=
  ⟨fun hs => w253385 h.w648915 hs,
    fun hs => w253385 h.symm.w648915 hs⟩

private theorem w858759 {X : Scheme.{u}} :
    ((⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.w241542
    (⊤ : X.IdealSheafData)).1 rfl

theorem w331581 (I : X.IdealSheafData) :
    w879862 ([] : List X.IdealSheafData) I ⊤ I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
  · rw [w858759]
    exact Set.empty_subset _
  · intro x
    refine ⟨⊤, by simp, fun _ => 0, ?_⟩
    rw [Scheme.IdealSheafData.comap_top, ← Scheme.IdealSheafData.one_eq_top]
    exact (Fin.prod_univ_zero _).symm
  · intro D hD
    exact absurd hD (by simp)

namespace w879862

variable {E : List X.IdealSheafData} {I M N : X.IdealSheafData}

theorem w998608 (h : w879862 E I M N) : I ≤ N := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_right

theorem w003106 (h : w879862 E I M N) : I ≤ M := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_left

theorem w734531 (h : w879862 E I M N) :
    (↑N.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have w254376 : x ∈ N.support := hx
  have hIN : I ≤ N := h.w998608
  have h1 : w787969 N x ≠ ⊤ := (w784718 N x).1 w254376
  have h2 : w787969 I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := w249284 hIN x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (w784718 I x).2 h2

theorem v874131 (h : w879862 E I M N) :
    (↑M.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have w755455 : x ∈ M.support := hx
  have hIM : I ≤ M := h.w003106
  have h1 : w787969 M x ≠ ⊤ := (w784718 M x).1 w755455
  have h2 : w787969 I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := w249284 hIM x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (w784718 I x).2 h2

theorem w367160 (h : w879862 E I M N)
    (hI : w378854 I) : w378854 N := by
  rw [w027300] at hI ⊢
  intro T hT w665134
  exact hI T hT (w665134.trans h.w734531)

theorem w605132 (h : w879862 E I M N)
    (hI : w378854 I) : w378854 M := by
  rw [w027300] at hI ⊢
  intro T hT hsub
  refine hI T hT (fun x hx => ?_)
  have w755455 : x ∈ M.support := hsub hx
  have hIM : I ≤ M := h.w003106
  have h1 : w787969 M x ≠ ⊤ := (w784718 M x).1 w755455
  have h2 : w787969 I x ≠ ⊤ := by
    intro w982066
    apply h1
    have hle := w249284 hIM x
    rw [w982066] at hle
    exact top_le_iff.1 hle
  exact (w784718 I x).2 h2

theorem w442046 (h : w879862 E I M N) (c : ℕ) :
    w185976 N c ⊆ w185976 I c :=
  w375977 h.w998608 c

theorem w791681 (h : w879862 E I M N) (c : ℕ) :
    w185976 M c ⊆ w185976 I c :=
  w375977 h.w003106 c

theorem w009182 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    {E : List Y.IdealSheafData} {I M N : Y.IdealSheafData}
    (h : w879862 E I M N) (x : ↥Y) :
    w900427 I x = w900427 M x + w900427 N x := by
  rw [h.eq_mul]
  exact w539693 k p M N x

private theorem w222764 {Z W : Scheme.{u}} (f : W ⟶ Z) {κ : Type*}
    (s : Finset κ) (J : κ → Z.IdealSheafData) :
    (∏ i ∈ s, J i).comap f = ∏ i ∈ s, (J i).comap f := by
  induction s using Finset.cons_induction
  · rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.one_eq_top]
  · rename_i b t hb ih
    rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.w918994, ih]

theorem w747109 (h : w879862 E I M N) {x : ↥X}
    (hx : w900427 N x = 0) :
    ∃ (U : X.Opens) (e : Fin E.length → ℕ), x ∈ U ∧
      I.comap U.ι = ∏ i : Fin E.length, ((E.get i).comap U.ι) ^ e i := by
  have w295639 : ∀ y : ↥X, ∃ V : X.Opens, y ∈ V ∧ ∃ c : Fin E.length → ℕ,
      M.comap V.ι = ∏ i : Fin E.length, ((E.get i).comap V.ι) ^ c i := h.monomial
  obtain ⟨U, hxU, a, haM⟩ := w295639 x
  have w254376 : x ∉ N.support := (w392610 N x).1 hx
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : X.Opens, (U₀ : Set ↥X) = ((N.support : Set ↥X))ᶜ :=
    ⟨⟨((N.support : Set ↥X))ᶜ, N.support.2.isOpen_compl⟩, rfl⟩
  have hx0 : x ∈ (U₀ : Set ↥X) := by
    rw [hU₀]
    exact w254376
  have hxV : x ∈ U ⊓ U₀ := by
    have hmem : x ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := by
      rw [TopologicalSpace.Opens.coe_inf]
      exact ⟨hxU, hx0⟩
    exact hmem
  have hle : U ⊓ U₀ ≤ U := inf_le_left
  have hcomp : X.homOfLE hle ≫ U.ι = (U ⊓ U₀).ι := by simp
  have restr : ∀ J : X.IdealSheafData,
      (J.comap U.ι).comap (X.homOfLE hle) = J.comap (U ⊓ U₀).ι := by
    intro J
    rw [← hcomp, Scheme.IdealSheafData.comap_comp]
  have w365757 : N.comap (U ⊓ U₀).ι = ⊤ := by
    refine w764008 _ N ?_
    intro y hy
    have hy1 : ((U ⊓ U₀).ι y) ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := y.2
    rw [TopologicalSpace.Opens.coe_inf, hU₀] at hy1
    exact hy1.2 hy
  have hM : M.comap (U ⊓ U₀).ι
      = ∏ i : Fin E.length, ((E.get i).comap (U ⊓ U₀).ι) ^ a i := by
    rw [← restr M, haM, w222764]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Scheme.IdealSheafData.w074049, restr]
  refine ⟨U ⊓ U₀, a, hxV, ?_⟩
  rw [h.eq_mul, Scheme.IdealSheafData.w918994, w365757,
    ← Scheme.IdealSheafData.one_eq_top, mul_one, hM]

end w879862

namespace w649854

theorem w759505 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906) :
    w879862 T.boundary T.ideal (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) := by
  obtain ⟨M, N, h⟩ := hG.w580795 T hT
  exact w217574 T.boundary T.ideal ⟨(M, N), h⟩

theorem w812301 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906)
    (M N : T.scheme.IdealSheafData) (h : w879862 T.boundary T.ideal M N) :
    w626947 T.boundary T.ideal = M :=
  (hG.w290690 T hT _ _ M N (hG.w759505 T hT) h).1

theorem w847870 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906)
    (M N : T.scheme.IdealSheafData) (h : w879862 T.boundary T.ideal M N) :
    w610157 T.boundary T.ideal = N :=
  (hG.w290690 T hT _ _ M N (hG.w759505 T hT) h).2

theorem w509982 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) :
    T.ideal = w626947 T.boundary T.ideal * w610157 T.boundary T.ideal :=
  (hG.w759505 T hT).eq_mul

theorem w019086 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (hE : T.boundary = []) :
    w610157 T.boundary T.ideal = T.ideal := by
  have h : w879862 T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact w331581 T.ideal
  exact w847870 hG T hT ⊤ T.ideal h

theorem w442488 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (hE : T.boundary = []) :
    w626947 T.boundary T.ideal = ⊤ := by
  have h : w879862 T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact w331581 T.ideal
  exact hG.w812301 T hT ⊤ T.ideal h

theorem w604763 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906)
    (E' : List T.scheme.IdealSheafData) (hE : w933046.w189128 T.boundary E')
    (hT' : (T.w430183 E').v225906) :
    w610157 E' T.ideal = w610157 T.boundary T.ideal := by
  have h0 : w879862 E' T.ideal (w626947 E' T.ideal)
      (w610157 E' T.ideal) :=
    hG.w759505 (T.w430183 E') hT'
  have h1 : w879862 T.boundary T.ideal (w626947 E' T.ideal)
      (w610157 E' T.ideal) :=
    (w146479 hE T.ideal (w626947 E' T.ideal)
      (w610157 E' T.ideal)).mpr h0
  exact (w847870 hG T hT _ _ h1).symm

theorem w228234 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906)
    (E' : List T.scheme.IdealSheafData) (hE : w933046.w189128 T.boundary E')
    (hT' : (T.w430183 E').v225906) :
    w626947 E' T.ideal = w626947 T.boundary T.ideal := by
  have h := hG.w759505 T hT
  have h' : w879862 E' T.ideal (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) :=
    (w146479 hE T.ideal (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal)).1 h
  exact hG.w812301 (T.w430183 E') hT'
    (w626947 T.boundary T.ideal) (w610157 T.boundary T.ideal) h'

theorem w660760 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q)
    (hT' : (T.w140027 Y q h).v225906) :
    w610157 (T.w140027 Y q h).boundary (T.w140027 Y q h).ideal =
      (w610157 T.boundary T.ideal).comap h := by
  have hsplit : w879862 T.boundary T.ideal (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) := hG.w759505 T hT
  have w275348 : w879862 (T.w140027 Y q h).boundary (T.w140027 Y q h).ideal
      ((w626947 T.boundary T.ideal).comap h)
      ((w610157 T.boundary T.ideal).comap h) :=
    hG.w396117 T hT Y q h hq hT' (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) hsplit
  exact w847870 hG (T.w140027 Y q h) hT'
    ((w626947 T.boundary T.ideal).comap h)
    ((w610157 T.boundary T.ideal).comap h) w275348

theorem w969359 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q)
    (hT' : (T.w140027 Y q h).v225906) :
    w626947 (T.w140027 Y q h).boundary (T.w140027 Y q h).ideal =
      (w626947 T.boundary T.ideal).comap h := by
  have h0 : w879862 T.boundary T.ideal (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) :=
    hG.w759505 T hT
  have h1 : w879862 (T.w140027 Y q h).boundary (T.w140027 Y q h).ideal
      ((w626947 T.boundary T.ideal).comap h)
      ((w610157 T.boundary T.ideal).comap h) :=
    hG.w396117 T hT Y q h hq hT'
      (w626947 T.boundary T.ideal) (w610157 T.boundary T.ideal) h0
  exact hG.w812301 (T.w140027 Y q h) hT'
    ((w626947 T.boundary T.ideal).comap h)
    ((w610157 T.boundary T.ideal).comap h) h1

theorem w872222 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q)
    (hT' : (T.w140027 Y q h).v225906) (E' : List Y.IdealSheafData)
    (hE : w933046.w189128 (T.w140027 Y q h).boundary E')
    (hT'' : ((T.w140027 Y q h).w430183 E').v225906) :
    w610157 E' (T.ideal.comap h) = (w610157 T.boundary T.ideal).comap h := by
  have h0 : w879862 T.boundary T.ideal (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) :=
    hG.w759505 T hT
  have h1 : w879862 (T.w140027 Y q h).boundary (T.w140027 Y q h).ideal
      ((w626947 T.boundary T.ideal).comap h)
      ((w610157 T.boundary T.ideal).comap h) :=
    hG.w396117 T hT Y q h hq hT'
      (w626947 T.boundary T.ideal) (w610157 T.boundary T.ideal) h0
  have h2 : w610157 (T.w140027 Y q h).boundary (T.w140027 Y q h).ideal
      = (w610157 T.boundary T.ideal).comap h :=
    w847870 hG (T.w140027 Y q h) hT'
      ((w626947 T.boundary T.ideal).comap h)
      ((w610157 T.boundary T.ideal).comap h) h1
  have h3 : w610157 E' (T.ideal.comap h)
      = w610157 (T.w140027 Y q h).boundary (T.w140027 Y q h).ideal :=
    w604763 hG (T.w140027 Y q h) hT' E' hE hT''
  exact h3.trans h2

theorem w306163 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q)
    (hT' : (T.w140027 Y q h).v225906) (E' : List Y.IdealSheafData)
    (hE : w933046.w189128 (T.w140027 Y q h).boundary E')
    (hT'' : ((T.w140027 Y q h).w430183 E').v225906) :
    w626947 E' (T.ideal.comap h) = (w626947 T.boundary T.ideal).comap h := by
  have h1 := hG.w228234 (T.w140027 Y q h) hT' E' hE hT''
  have h2 := hG.w969359 T hT Y q h hq hT'
  exact h1.trans h2

theorem w326410 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.v288993 L f).v225906) :
    w610157 (T.v288993 L f).boundary (T.v288993 L f).ideal =
      (w610157 T.boundary T.ideal).comap
        (pullback.fst T.w011900 (w719513 T.base L f)) := by
  have hsplit : w879862 T.boundary T.ideal (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) := hG.w759505 T hT
  have hbc := hG.w524511 T hT L f hT' (w626947 T.boundary T.ideal)
    (w610157 T.boundary T.ideal) hsplit
  exact w847870 hG (T.v288993 L f) hT' _ _ hbc

theorem w061018 (hG : w649854.{u}) (T : w933046.{u}) (hT : T.v225906)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.v288993 L f).v225906) :
    w626947 (T.v288993 L f).boundary (T.v288993 L f).ideal =
      (w626947 T.boundary T.ideal).comap
        (pullback.fst T.w011900 (w719513 T.base L f)) := by
  have h0 : w879862 T.boundary T.ideal (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) :=
    hG.w759505 T hT
  have h1 : w879862 (T.v288993 L f).boundary (T.v288993 L f).ideal
      ((w626947 T.boundary T.ideal).comap
        (pullback.fst T.w011900 (w719513 T.base L f)))
      ((w610157 T.boundary T.ideal).comap
        (pullback.fst T.w011900 (w719513 T.base L f))) :=
    hG.w524511 T hT L f hT' (w626947 T.boundary T.ideal)
      (w610157 T.boundary T.ideal) h0
  exact hG.w812301 (T.v288993 L f) hT'
    ((w626947 T.boundary T.ideal).comap
      (pullback.fst T.w011900 (w719513 T.base L f)))
    ((w610157 T.boundary T.ideal).comap
      (pullback.fst T.w011900 (w719513 T.base L f))) h1

theorem w365795 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.v288993 L f).v225906)
    (E' : List (T.v288993 L f).scheme.IdealSheafData)
    (hE : w933046.w189128 (T.v288993 L f).boundary E')
    (hT'' : ((T.v288993 L f).w430183 E').v225906) :
    w610157 E'
        (T.ideal.comap (pullback.fst T.w011900 (w719513 T.base L f))) =
      (w610157 T.boundary T.ideal).comap
        (pullback.fst T.w011900 (w719513 T.base L f)) := by
  have h1 := hG.w604763 (T.v288993 L f) hT' E' hE hT''
  have h2 := hG.w326410 T hT L f hT'
  exact h1.trans h2

theorem w297062 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.v288993 L f).v225906)
    (E' : List (T.v288993 L f).scheme.IdealSheafData)
    (hE : w933046.w189128 (T.v288993 L f).boundary E')
    (hT'' : ((T.v288993 L f).w430183 E').v225906) :
    w626947 E'
        (T.ideal.comap (pullback.fst T.w011900 (w719513 T.base L f))) =
      (w626947 T.boundary T.ideal).comap
        (pullback.fst T.w011900 (w719513 T.base L f)) := by
  have h1 := hG.w228234 (T.v288993 L f) hT' E' hE hT''
  have h2 := hG.w061018 T hT L f hT'
  exact h1.trans h2

end w649854

end w947660

end
