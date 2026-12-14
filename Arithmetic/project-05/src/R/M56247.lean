import Mathlib
import R.M94334
import R.M25534
import R.M61719
import R.M29553
import R.M55916
import R.M91027
import R.M48496
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M17238
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w483109 {α : Type*} (j : ℕ) (a b : α) (t₁ t₂ : List α)
    (h : List.take (j + 1) (a :: t₁) = List.take (j + 1) (b :: t₂)) :
    a = b ∧ List.take j t₁ = List.take j t₂ :=
  Eq.mp (List.cons.injEq a (List.take j t₁) b (List.take j t₂)) h

private theorem w220422 {α : Type*} :
    ∀ (j : ℕ) (l₁ l₂ : List α), List.take (j + 1) l₁ = List.take (j + 1) l₂ →
      ∀ (h₁ : j < l₁.length) (h₂ : j < l₂.length), l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ := by
  intro j
  induction j with
  | zero =>
    intro l₁ l₂ w967991 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero 0)
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero 0)
      | cons b t₂ => exact (w483109 0 a b t₁ t₂ w967991).1
  | succ j ih =>
    intro l₁ l₂ w967991 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero (j + 1))
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero (j + 1))
      | cons b t₂ =>
        exact ih t₁ t₂ (w483109 (j + 1) a b t₁ t₂ w967991).2
          (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

theorem w249057 {α : Type*} (l₁ l₂ : List α) (j : ℕ)
    (w967991 : List.take (j + 1) l₁ = List.take (j + 1) l₂)
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ :=
  w220422 j l₁ l₂ w967991 h₁ h₂

private theorem w004923 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (l : List X.IdealSheafData) :
    w933046.w063304 (l.map fun D => D.comap f) =
      w933046.w063304 ((w933046.w063304 l).map fun D => D.comap f) := by
  unfold w933046.w063304
  induction l with
  | nil => simp
  | cons D l ih =>
    by_cases hD : D = ⊤
    · subst hD
      simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_top, ih]
    · simp [List.filter_cons, hD, ih]

theorem w933046.w189128.v663963 {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E E' : List X.IdealSheafData} (h : w933046.w189128 E E') :
    w933046.w189128 (E.map fun D => D.comap f) (E'.map fun D => D.comap f) := by
  rw [w933046.w384787] at h ⊢
  rw [w004923 f E, w004923 f E', h]

private theorem w768182 {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : w933046.w063304 s = w933046.w063304 t) :
    w933046.w063304 (a :: s) = w933046.w063304 (a :: t) := by
  simp only [w933046.w063304] at h
  simp only [w933046.w063304]
  rw [List.filter_cons, List.filter_cons, h]

private theorem w673018 {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : w933046.w063304 (a :: s) = w933046.w063304 (a :: t)) :
    w933046.w063304 s = w933046.w063304 t := by
  simp only [w933046.w063304] at h
  simp only [w933046.w063304]
  rw [List.filter_cons, List.filter_cons] at h
  split_ifs at h with hp
  · simpa using h
  · exact h

private theorem w967081 {X : Scheme.{u}} (j : ℕ) :
    ∀ E E' : List X.IdealSheafData,
      w933046.w063304 E = w933046.w063304 E' →
      List.take (j + 1) E = List.take (j + 1) E' →
      w933046.w063304 (E.eraseIdx j) = w933046.w063304 (E'.eraseIdx j) := by
  induction j with
  | zero =>
    intro E E' h w967991
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at w967991
    | cons a s =>
      cases E' with
      | nil => simp at w967991
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at w967991
        obtain ⟨hab, -⟩ := w967991
        subst hab
        exact w673018 h
  | succ j ih =>
    intro E E' h w967991
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at w967991
    | cons a s =>
      cases E' with
      | nil => simp at w967991
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at w967991
        obtain ⟨hab, w326185⟩ := w967991
        subst hab
        exact w768182 (ih s t (w673018 h) w326185)

theorem w933046.w189128.v305169 {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : w933046.w189128 E E') (j : ℕ)
    (w967991 : List.take (j + 1) E = List.take (j + 1) E') :
    w933046.w189128 (E.eraseIdx j) (E'.eraseIdx j) :=
  (w933046.w384787 _ _).2
    (w967081 j E E' ((w933046.w384787 _ _).1 h) w967991)

theorem w793215 {X Y S S' : Scheme.{u}} (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) [AlgebraicGeometry.Surjective φ] (hpb : IsPullback σ' ψ φ σ) :
    AlgebraicGeometry.Surjective ψ := by
  have hφ : AlgebraicGeometry.Surjective φ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hφ

namespace w027093

private theorem w724453 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    Scheme.Hom.ker D.subschemeι ≤ Scheme.Hom.ker (D'.subschemeι ≫ h) := by
  subst hD
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
  exact AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap D h

private theorem w368900 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    ∃ g : D'.subscheme ⟶ D.subscheme,
      g ≫ D.subschemeι = D'.subschemeι ≫ h ∧
        ∀ I₀ : X.IdealSheafData,
          (I₀.comap D.subschemeι).comap g = (I₀.comap h).comap D'.subschemeι := by
  have hsq : AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (w724453 h D D' hD) ≫ D.subschemeι = D'.subschemeι ≫ h :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac ..
  refine ⟨AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (w724453 h D D' hD), hsq, fun I₀ => ?_⟩
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hsq,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]

def w760063 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData) (D' : Y.IdealSheafData)
    (hD : D' = D.comap h) : D'.subscheme ⟶ D.subscheme :=
  (w368900 h D D' hD).choose

theorem w770502 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    w760063 h D D' hD ≫ D.subschemeι = D'.subschemeι ≫ h :=
  (w368900 h D D' hD).choose_spec.1

theorem w735625 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (I₀ : X.IdealSheafData) :
    (I₀.comap D.subschemeι).comap (w760063 h D D' hD) = (I₀.comap h).comap D'.subschemeι :=
  (w368900 h D D' hD).choose_spec.2 I₀

private theorem w129441 {X Y : Scheme.{u}} (h : Y ⟶ X)
    (D : X.IdealSheafData) (D' : Y.IdealSheafData) (hD : D' = D.comap h)
    (M : List X.IdealSheafData) :
    ((M.map fun I => I.comap h).map fun I => I.comap D'.subschemeι)
      = (M.map fun I => I.comap D.subschemeι).map fun I => I.comap (w760063 h D D' hD) := by
  induction M with
  | nil => rfl
  | cons I t ih =>
    simp only [List.map_cons]
    rw [w735625 h D D' hD I, ih]

theorem w728584 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (M : List X.IdealSheafData)
    (M' : List Y.IdealSheafData)
    (hM : w933046.w189128 M' (M.map fun I => I.comap h)) :
    w933046.w189128 (M'.map fun I => I.comap D'.subschemeι)
      ((M.map fun I => I.comap D.subschemeι).map fun I => I.comap (w760063 h D D' hD)) := by
  rw [← w129441 h D D' hD M]
  exact hM.v663963 D'.subschemeι

def w977266 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ) (D : X.IdealSheafData) :
    X.IdealSheafData :=
  @dite X.IdealSheafData
    (IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' w185976 I m})
    (Classical.propDecidable _)
    (fun w825371 =>
      Scheme.Hom.ker
        (Scheme.Opens.ι
            ({ carrier := {x : ↥D.subscheme |
                  connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' w185976 I m},
                is_open' := w825371 } : D.subscheme.Opens) ≫
          D.subschemeι))
    (fun _ => ⊤)

theorem w883702 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    w411115 T j hj = w977266 T.ideal T.mult (T.boundary.get ⟨j, hj⟩) := by
  unfold w977266
  split_ifs with h
  · exact w670516 T j hj h
  · exact w173681 T j hj h

structure w294255 : Prop where
  comap_ne_top : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h]
    (Z : X.IdealSheafData), Z ≠ ⊤ → Z.comap h ≠ ⊤
  w193103 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      ∀ m : ℕ, w185976 (T.ideal.comap h) m = ⇑h ⁻¹' w185976 T.ideal m
  w863556 : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h),
      IsPullback (w760063 h D D' hD) D'.subschemeι D.subschemeι h
  w919925 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S), IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ → AlgebraicGeometry.Smooth ψ
  w347998 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      ∀ (E' : List Y.IdealSheafData),
        w933046.w189128 (T.w140027 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (w618255 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary →
          ((T.w140027 Y q h).w430183 E').v225906 →
          T.w498137 →
          w411115 ((T.w140027 Y q h).w430183 E') j w618255 = (w411115 T j hj).comap h →
            w006557 ((T.w140027 Y q h).w430183 E') j w618255 =
              (w006557 T j hj).comap h
  w331175 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      ∀ (E' : List Y.IdealSheafData),
        w933046.w189128 (T.w140027 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (w618255 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary →
          ((T.w140027 Y q h).w430183 E').v225906 →
          T.w498137 →
          w411115 ((T.w140027 Y q h).w430183 E') j w618255 = (w411115 T j hj).comap h →
            w933046.w189128
              (List.take (E'.length - 1)
                ((w969189 ((T.w140027 Y q h).w430183 E') j w618255).eraseIdx j))
              (List.map (fun D => D.comap h)
                (List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j)))
  w457346 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      ∀ (E' : List Y.IdealSheafData),
        w933046.w189128 (T.w140027 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (w618255 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary →
          ((T.w140027 Y q h).w430183 E').v225906 →
            w411115 ((T.w140027 Y q h).w430183 E') j w618255 = (w411115 T j hj).comap h

def w042161 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u})
    (h : Y ⟶ T.scheme) (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    D'.subscheme ⟶ (w053637 T j hj I₀ E₀).scheme :=
  w760063 h (T.boundary.get ⟨j, hj⟩) D' hD

theorem w366125 (hbc : w294255.{u}) (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    IsPullback (w042161 T j hj I₀ E₀ Y h D' hD) D'.subschemeι
      (T.boundary.get ⟨j, hj⟩).subschemeι h :=
  hbc.w863556 _ _ h _ D' hD

theorem w060630 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (w618255 : j < E'.length)
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary) :
    E'.get ⟨j, w618255⟩ = (T.boundary.get ⟨j, hj⟩).comap h := by
  have hb : (T.w140027 Y q h).boundary = List.map (fun D => D.comap h) T.boundary :=
    w933046.w970315 T Y q h
  have w244300 : List.take (j + 1) E' =
      List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) := by
    rw [w967991, hb]
    rfl
  have hlen : j < (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).length := by
    simpa using hj
  rw [w249057 E'
    (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) j w244300 w618255 hlen]
  simp

private theorem w919829 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    {D D' : X.IdealSheafData} (hD : D = D') :
    w977266 I m D = w977266 I m D' := by
  rw [hD]

theorem w870926 (T : w933046.{u}) (j : ℕ) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (w618255 : j < E'.length) (hj' : j < (T.w140027 Y q h).boundary.length)
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary) :
    w411115 ((T.w140027 Y q h).w430183 E') j w618255 =
      w411115 (T.w140027 Y q h) j hj' := by
  have w515234 : E'.get ⟨j, w618255⟩ = ((T.w140027 Y q h).boundary).get ⟨j, hj'⟩ :=
    w249057 E' ((T.w140027 Y q h).boundary) j w967991 w618255 hj'
  rw [w883702 ((T.w140027 Y q h).w430183 E') j w618255,
    w883702 (T.w140027 Y q h) j hj']
  exact w919829 _ _ w515234

theorem w359671 (hbc : w294255.{u}) {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (w512847 : Z ≠ ⊤) : Z.comap h ≠ ⊤ :=
  hbc.comap_ne_top _ _ h Z w512847

theorem w888245 (hbc : w294255.{u}) (T : w933046.{u}) (hV : T.v225906)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
    (m : ℕ) :
    w185976 ((T.w140027 Y q h).w430183 E').ideal m = ⇑h ⁻¹' w185976 T.ideal m :=
  hbc.w193103 T hV Y q h hq m

theorem w441609 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData) :
    w411859 ((T.w140027 Y q h).w430183 E') = (w411859 T).comap h := by
  have h1 : ((T.w140027 Y q h).w430183 E').ideal = (T.w140027 Y q h).ideal :=
    w933046.w312385 (T.w140027 Y q h) E'
  have h2 : (T.w140027 Y q h).ideal = T.ideal.comap h :=
    w933046.w798212 T Y q h
  simp [w411859, h1, h2]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id ..

private theorem w587318 {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    List.take (l.length - 1) (l.eraseIdx j) = l.eraseIdx j := by
  refine List.take_of_length_le ?_
  have h2 := List.length_eraseIdx_add_one hj
  omega

theorem w946031 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData)
    (w550553 : w933046.w189128 (T.w140027 Y q h).boundary E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary)
    (w618255 : j < E'.length) :
    w933046.w189128
      (List.take (E'.length - 1)
        ((w207566 ((T.w140027 Y q h).w430183 E')).eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j))) := by
  have hpb : List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary
      = ((T.w140027 Y q h).boundary : List Y.IdealSheafData) :=
    (w933046.w970315 T Y q h).symm
  have w796412 : w933046.w189128
      (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) E' :=
    (w933046.w384787 _ _).2
      ((congrArg (fun l : List Y.IdealSheafData => w933046.w063304 l) hpb).trans
        ((w933046.w384787 _ _).1 w550553))
  have w244300 : List.take (j + 1) E'
      = List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) :=
    w967991.trans (congrArg (fun l : List Y.IdealSheafData => List.take (j + 1) l) hpb.symm)
  have hmid : w933046.w063304 (E'.eraseIdx j)
      = w933046.w063304
        ((List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j) :=
    (w933046.w384787 _ _).1 (w796412.symm.v305169 j w244300)
  have w428092 : (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) :=
    List.eraseIdx_map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary j
  have w671926 : ((w207566 ((T.w140027 Y q h).w430183 E')) : List Y.IdealSheafData)
      = E' :=
    (w367353 ((T.w140027 Y q h).w430183 E')).trans
      (w933046.w893200 (T.w140027 Y q h) E')
  have w102878 : List.take (E'.length - 1)
        (((w207566 ((T.w140027 Y q h).w430183 E')) :
          List Y.IdealSheafData).eraseIdx j)
      = E'.eraseIdx j :=
    (congrArg (fun l : List Y.IdealSheafData =>
        List.take (E'.length - 1) (l.eraseIdx j)) w671926).trans
      (w587318 E' j w618255)
  have w794002 : List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j)
      = T.boundary.eraseIdx j :=
    (congrArg (fun l : List T.scheme.IdealSheafData =>
        List.take (T.boundary.length - 1) (l.eraseIdx j)) (w367353 T)).trans
      (w587318 T.boundary j hj)
  exact (w933046.w384787 _ _).2
    (((congrArg (fun l : List Y.IdealSheafData => w933046.w063304 l) w102878).trans
        (hmid.trans
          (congrArg (fun l : List Y.IdealSheafData => w933046.w063304 l) w428092))).trans
      (congrArg (fun l : List T.scheme.IdealSheafData =>
          w933046.w063304
            (List.map (fun D : T.scheme.IdealSheafData => D.comap h) l)) w794002.symm))

theorem w634335 (hres : w818840.{u})
    (w828552 : w676715 hres w901071) (j : ℕ)
    (T : w933046.{u}) (hV : T.v225906) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary)
    (hV' : (T.w140027 Y q h).v225906) (hj : j < T.boundary.length) (w618255 : j < E'.length)
    (hj' : j < (T.w140027 Y q h).boundary.length) :
    w411115 ((T.w140027 Y q h).w430183 E') j w618255 = (w411115 T j hj).comap h :=
  (w870926 T j Y q h E' w618255 hj' w967991).trans
    (w828552.w339301 T hV Y q h hq hV' j hj hj')

theorem w693892 (hres : w818840.{u})
    (w828552 : w676715 hres w901071) (j : ℕ)
    (T : w933046.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hV' : ((T.w140027 Y q h).w430183 E').v225906) (hj : j < T.boundary.length)
    (w618255 : j < E'.length)
    (heq : w411115 ((T.w140027 Y q h).w430183 E') j w618255 = (w411115 T j hj).comap h) :
    w718279 (𝟙 Y) ((w411115 T j hj).comap h) := by
  rw [← heq]
  exact w828552.w705145 _ hV' j w618255

private theorem w749968 (L : w015599.{u}) {S₁ S₂ : w933046.{u}}
    (hS : S₁ = S₂) : HEq (L S₁).tow129261 (L S₂).tow129261 := by
  cases hS
  exact HEq.refl _

private theorem w263795 {X' X : Scheme.{u}} (φ : X' ⟶ X) (B : w129261 X)
    {B₁ B₂ : w129261 X'} (hB : HEq B₁ B₂) (h : w095652 φ B₁ B) :
    w095652 φ B₂ B := by
  have hB' : B₁ = B₂ := eq_of_heq hB
  rw [← hB']
  exact h

theorem w986965 (hres : w818840.{u})
    (w828552 : w676715 hres w901071) (n : ℕ)
    (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O) (j : ℕ)
    (hbc : w294255.{u}) (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n)
    (hO : T.w498137) (w634891 : T.w634298 hV.w921582)
    (hj : j < T.boundary.length) (hcs : (w185976 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
    (w550553 : w933046.w189128 (T.w140027 Y q h).boundary E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary)
    (hV' : ((T.w140027 Y q h).w430183 E').v225906)
    (w005108 : ((T.w140027 Y q h).w430183 E').dim ≤ n)
    (w494166 : ((T.w140027 Y q h).w430183 E').w498137)
    (w586251 : ((T.w140027 Y q h).w430183 E').w634298 hV'.w921582)
    (w618255 : j < E'.length)
    (hcs' : (w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult).Nonempty)
    (w512847 : w411115 T j hj = ⊤)
    (hZ' : w411115 ((T.w140027 Y q h).w430183 E') j w618255 = ⊤) :
    w095652
      (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩)
        (w060630 T j hj Y q h E' w618255 w967991))
      (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255)).tow129261
      (L (w838976 T j hj)).tow129261 := by
  have hD : E'.get ⟨j, w618255⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    w060630 T j hj Y q h E' w618255 w967991
  have hpb : IsPullback
      (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩) hD)
      (E'.get ⟨j, w618255⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    w366125 hbc T j hj (w411859 T) (w207566 T) Y h
      (E'.get ⟨j, w618255⟩) hD
  have w387345 : AlgebraicGeometry.Smooth
      (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩) hD) :=
    hbc.w919925 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, w618255⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, w618255⟩).subschemeι h
      (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩) hD) :=
    w793215 (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι h
      (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩) hD)
      hpb.flip
  have hq₀ : (w042161 T j hj (w411859 T) (w207566 T) Y h
        (E'.get ⟨j, w618255⟩) hD) ≫ (w838976 T j hj).w011900
      = (E'.get ⟨j, w618255⟩).subschemeι ≫ q := by
    have key : w760063 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900)
          = (E'.get ⟨j, w618255⟩).subschemeι ≫ q := by
      rw [← Category.assoc, w770502, Category.assoc, hq]
    exact key
  have w547959 : ((w838976 T j hj).ideal).comap
        (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩) hD)
      = (w411859 ((T.w140027 Y q h).w430183 E')).comap
          (E'.get ⟨j, w618255⟩).subschemeι := by
    rw [w441609 T Y q h E']
    exact w735625 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD (w411859 T)
  have w026443 : ((w838976 T j hj).w140027 (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w042161 T j hj (w411859 T) (w207566 T) Y h
          (E'.get ⟨j, w618255⟩) hD)).w430183
        ((w838976 ((T.w140027 Y q h).w430183 E') j w618255).boundary)
      = w838976 ((T.w140027 Y q h).w430183 E') j w618255 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q) J
        ((w838976 ((T.w140027 Y q h).w430183 E') j w618255).boundary)) w547959
  have w307859 : w933046.w189128
      (((w838976 T j hj).w140027 (E'.get ⟨j, w618255⟩).subscheme
          ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
          (w042161 T j hj (w411859 T) (w207566 T) Y h
            (E'.get ⟨j, w618255⟩) hD)).boundary)
      ((w838976 ((T.w140027 Y q h).w430183 E') j w618255).boundary) := by
    rw [w933046.w970315]
    exact (w728584 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD
      (List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j))
      (List.take (E'.length - 1)
        ((w207566 ((T.w140027 Y q h).w430183 E')).eraseIdx j))
      (w946031 T j hj Y q h E' w550553 w967991 w618255)).symm
  have w496582 : (((w838976 T j hj).w140027 (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w042161 T j hj (w411859 T) (w207566 T) Y h
          (E'.get ⟨j, w618255⟩) hD)).w430183
        ((w838976 ((T.w140027 Y q h).w430183 E') j w618255).boundary)).v225906 := by
    rw [w026443]
    exact w828552.w817081 ((T.w140027 Y q h).w430183 E') hV' w494166 w586251 j w618255 hZ'
  have w107556 : (((w838976 T j hj).w140027 (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w042161 T j hj (w411859 T) (w207566 T) Y h
          (E'.get ⟨j, w618255⟩) hD)).w430183
        ((w838976 ((T.w140027 Y q h).w430183 E') j w618255).boundary)).dim < n := by
    rw [w026443]
    exact lt_of_lt_of_le
      (w828552.w206568 ((T.w140027 Y q h).w430183 E') hV' hcs' j w618255
        (w411859 ((T.w140027 Y q h).w430183 E'))
        (w207566 ((T.w140027 Y q h).w430183 E'))) w005108
  have w137697 := hL.w534293 (w838976 T j hj)
    (w828552.w817081 T hV hO w634891 j hj w512847)
    (lt_of_lt_of_le (w828552.w206568 T hV hcs j hj (w411859 T) (w207566 T))
      hdim)
    (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
    (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩) hD)
    hq₀ ((w838976 ((T.w140027 Y q h).w430183 E') j w618255).boundary) w307859 w496582 w107556
  exact w263795 _ _ (w749968 L w026443) w137697

theorem w544941 (hres : w818840.{u})
    (w828552 : w676715 hres w901071) (n : ℕ)
    (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O) (j : ℕ)
    (hbc : w294255.{u}) (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n)
    (hO : T.w498137) (w634891 : T.w634298 hV.w921582)
    (hj : j < T.boundary.length) (hcs : (w185976 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
    (w550553 : w933046.w189128 (T.w140027 Y q h).boundary E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary)
    (hV' : ((T.w140027 Y q h).w430183 E').v225906)
    (w005108 : ((T.w140027 Y q h).w430183 E').dim ≤ n)
    (w494166 : ((T.w140027 Y q h).w430183 E').w498137)
    (w586251 : ((T.w140027 Y q h).w430183 E').w634298 hV'.w921582)
    (w618255 : j < E'.length)
    (hcs' : (w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult).Nonempty)
    (w512847 : w411115 T j hj ≠ ⊤)
    (hZ' : w411115 ((T.w140027 Y q h).w430183 E') j w618255 =
      (w411115 T j hj).comap h) :
    w095652
      (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h (E'.get ⟨j, w618255⟩)
        (w060630 T j hj Y q h E' w618255 w967991))
      (L (w410139 ((T.w140027 Y q h).w430183 E') j w618255)).tow129261
      (L (w410139 T j hj)).tow129261 := by
  have hD : E'.get ⟨j, w618255⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    w060630 T j hj Y q h E' w618255 w967991
  have w094941 : w411115 ((T.w140027 Y q h).w430183 E') j w618255 ≠ ⊤ := by
    rw [hZ']
    exact w359671 hbc h (w411115 T j hj) w512847
  have hpb : IsPullback
      (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
        (E'.get ⟨j, w618255⟩) hD)
      (E'.get ⟨j, w618255⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    w366125 hbc T j hj (w006557 T j hj) (w969189 T j hj) Y h
      (E'.get ⟨j, w618255⟩) hD
  have w387345 : AlgebraicGeometry.Smooth
      (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
        (E'.get ⟨j, w618255⟩) hD) :=
    hbc.w919925 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, w618255⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, w618255⟩).subschemeι h
      (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
        (E'.get ⟨j, w618255⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
        (E'.get ⟨j, w618255⟩) hD) :=
    w793215 (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι h
      (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
        (E'.get ⟨j, w618255⟩) hD)
      hpb.flip
  have hq₀ : (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
        (E'.get ⟨j, w618255⟩) hD) ≫ (w410139 T j hj).w011900
      = (E'.get ⟨j, w618255⟩).subschemeι ≫ q := by
    have key : w760063 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900)
          = (E'.get ⟨j, w618255⟩).subschemeι ≫ q := by
      rw [← Category.assoc, w770502, Category.assoc, hq]
    exact key
  have w547959 : ((w410139 T j hj).ideal).comap
        (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
          (E'.get ⟨j, w618255⟩) hD)
      = (w006557 ((T.w140027 Y q h).w430183 E') j w618255).comap
          (E'.get ⟨j, w618255⟩).subschemeι := by
    rw [hbc.w347998 T hV Y q h hq E' w550553 j hj w618255 w967991 hV' hO hZ']
    exact w735625 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD (w006557 T j hj)
  have w026443 : ((w410139 T j hj).w140027 (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
          (E'.get ⟨j, w618255⟩) hD)).w430183
        ((w410139 ((T.w140027 Y q h).w430183 E') j w618255).boundary)
      = w410139 ((T.w140027 Y q h).w430183 E') j w618255 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q) J
        ((w410139 ((T.w140027 Y q h).w430183 E') j w618255).boundary)) w547959
  have w307859 : w933046.w189128
      (((w410139 T j hj).w140027 (E'.get ⟨j, w618255⟩).subscheme
          ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
          (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
            (E'.get ⟨j, w618255⟩) hD)).boundary)
      ((w410139 ((T.w140027 Y q h).w430183 E') j w618255).boundary) := by
    rw [w933046.w970315]
    exact (w728584 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD
      (List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j))
      (List.take (E'.length - 1)
        ((w969189 ((T.w140027 Y q h).w430183 E') j w618255).eraseIdx j))
      (hbc.w331175 T hV Y q h hq E' w550553 j hj w618255 w967991 hV' hO hZ')).symm
  have w496582 : (((w410139 T j hj).w140027 (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
          (E'.get ⟨j, w618255⟩) hD)).w430183
        ((w410139 ((T.w140027 Y q h).w430183 E') j w618255).boundary)).v225906 := by
    rw [w026443]
    exact w828552.w550687 ((T.w140027 Y q h).w430183 E') hV' w494166 w586251 j w618255 w094941
  have w107556 : (((w410139 T j hj).w140027 (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
          (E'.get ⟨j, w618255⟩) hD)).w430183
        ((w410139 ((T.w140027 Y q h).w430183 E') j w618255).boundary)).dim < n := by
    rw [w026443]
    exact lt_of_lt_of_le
      (w828552.w206568 ((T.w140027 Y q h).w430183 E') hV' hcs' j w618255
        (w006557 ((T.w140027 Y q h).w430183 E') j w618255)
        (w969189 ((T.w140027 Y q h).w430183 E') j w618255)) w005108
  have w137697 := hL.w534293 (w410139 T j hj)
    (w828552.w550687 T hV hO w634891 j hj w512847)
    (lt_of_lt_of_le
      (w828552.w206568 T hV hcs j hj (w006557 T j hj) (w969189 T j hj))
      hdim)
    (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
    (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h (E'.get ⟨j, w618255⟩) hD)
    hq₀ ((w410139 ((T.w140027 Y q h).w430183 E') j w618255).boundary) w307859 w496582 w107556
  exact w263795 _ _ (w749968 L w026443) w137697

end w027093

end w947660

end
