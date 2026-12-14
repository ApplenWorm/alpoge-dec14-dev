import Mathlib
import R.M94334
import R.M25534
import R.M61719
import R.M43716
import R.M66304
import R.M09965
import R.M97060
import R.M72361
import R.M97966
import R.M26590
import R.M29553
import R.M74765
import R.M17658
import R.M80962
import R.M91027
import R.M40691
import R.M10244
import R.M51575
import R.M14553
import R.M95606
import R.M90263
import R.M68970
import R.M53264
import R.M03029
import R.M96670
import R.M28606
import R.M88987
import R.M49967
import R.M47355
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w008962 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro h
    have h2 : J.comap (e.inv ≫ e.hom) = (J.comap e.hom).comap e.inv := by
      rw [Scheme.IdealSheafData.comap_comp]
    rw [e.inv_hom_id, Scheme.IdealSheafData.comap_id, h,
      Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · rintro rfl
    exact Scheme.IdealSheafData.comap_top ..

private theorem w291759 {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D = ⊤) (E : List X.IdealSheafData) :
    w265407 (D :: E) = w265407 E := by
  subst h
  simp [w265407]

private theorem w765999 {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D ≠ ⊤) (E : List X.IdealSheafData) :
    w265407 (D :: E) = D :: w265407 E := by
  simp [w265407, h]

theorem w207251 {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : List Y.IdealSheafData) :
    w265407 (List.map (fun D => D.comap e.hom) E) =
      List.map (fun D => D.comap e.hom) (w265407 E) := by
  induction E with
  | nil => simp [w265407]
  | cons D E ih =>
    by_cases h : D = ⊤
    · have h' : D.comap e.hom = ⊤ := (w008962 e D).mpr h
      simp only [List.map_cons, w291759 h,
        w291759 h', ih]
    · have h' : D.comap e.hom ≠ ⊤ := fun hc => h ((w008962 e D).mp hc)
      simp only [List.map_cons, w765999 h,
        w765999 h', ih]

private theorem w054499 {Y : Scheme.{u}} (A B : List Y.IdealSheafData) :
    w265407 (A ++ B) = w265407 A ++ w265407 B := by
  simp only [w265407, List.filter_append]

private theorem w401772 {Y : Scheme.{u}} (a : Y.IdealSheafData)
    {L L' : List Y.IdealSheafData} (h : w265407 L = w265407 L') :
    w265407 (a :: L) = w265407 (a :: L') := by
  by_cases ha : a = ⊤
  · rw [w291759 ha L, w291759 ha L']
    exact h
  · rw [w765999 ha L, w765999 ha L', h]

private theorem w615113 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (E : List X.IdealSheafData) :
    w265407 (List.map f E) = w265407 (List.map f (w265407 E)) := by
  induction E with
  | nil => simp [w265407]
  | cons a E ih =>
    by_cases ha : a = ⊤
    · have h1 : w265407 (a :: E) = w265407 E := w291759 ha E
      have h2 : f a = ⊤ := by rw [ha]; exact hf
      have h3 : w265407 (List.map f (a :: E)) = w265407 (List.map f E) := by
        rw [List.map_cons]
        exact w291759 h2 (List.map f E)
      rw [h1, h3]
      exact ih
    · have h1 : w265407 (a :: E) = a :: w265407 E := w765999 ha E
      rw [h1]
      simp only [List.map_cons]
      exact w401772 (f a) ih

theorem w317617 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (D : Y.IdealSheafData)
    (E E' : List X.IdealSheafData) (h : w265407 E = w265407 E') :
    w265407 (List.map f E ++ [D]) = w265407 (List.map f E' ++ [D]) := by
  rw [w054499 (List.map f E) [D], w054499 (List.map f E') [D],
    w615113 f hf E, w615113 f hf E', h]

namespace w027093

theorem w628403 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) ≤
      (w663906 hres hno T j hj I₀ E₀ s hpr).center t := by
  have hlt : t < s.tow129261.length := ht
  have hc := w682433 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t hlt
  rw [hc, w035981]
  exact Scheme.Hom.le_ker_comp _ _

structure w745360 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens) (t : ℕ) : Prop where
  w297371 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (w972738 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
  w385908 : j < ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).length
  w315986 : ∀ [w778092 : AlgebraicGeometry.LocallyOfFiniteType
        (w186301 hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      w636749 T.base (w186301 hres hno T j hj I₀ E₀ s hpr t) n
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t) ≤
        ⨆ l ≤ n, w376506 T.base
          (w186301 hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)) (n - l)
          (w972738 hres hno T j hj I₀ E₀ s hpr l t)
  w468255 :
    w265407 (List.map (fun D => D.comap (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j)) =
      w265407 (List.map (fun D => D.comap (w189907 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t))
  w414394 : w059955 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t)
  w987021 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t)[j]'w385908 =
      Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)
  w324902 :
    AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t)

namespace w745360

theorem w868302 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t) :
    ∀ i < t, ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult i).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hinv.w297371 0 (Nat.zero_le _) i hi
  refine ⟨B, ?_⟩
  have h0 : w972738 hres hno T j hj I₀ E₀ s hpr 0 i =
      (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult i :=
    w746179 hres hno T j hj I₀ E₀ s hpr i
  simp only [Nat.sub_zero] at hB
  rw [hB, h0]

private theorem w485295 {X A A' B : Scheme.{u}} (ι : A' ⟶ A) (p : A ⟶ X)
    (q : A' ⟶ B) (e : B ⟶ X) (I : X.IdealSheafData) (hsq : ι ≫ p = q ≫ e) :
    (I.comap p).comap ι = (I.comap e).comap q := by
  rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp]

private theorem w046737 {A A' B B' : Scheme.{u}} (m : ℕ)
    (π : B ⟶ A) (w595539 : A' ⟶ A) (ιB : B' ⟶ B) (ρ : B' ⟶ A')
    (C J : A.IdealSheafData) (J' : B.IdealSheafData)
    (c w636601 : A'.IdealSheafData) (w993867 : B'.IdealSheafData)
    (hsq : ιB ≫ π = ρ ≫ w595539)
    (w362383 : C.comap w595539 = c)
    (w405475 : J.comap w595539 = w636601)
    (w462571 : w642662 π C ^ m * J' = J.comap π)
    (hsucc : w642662 ρ c ^ m * w993867 = w636601.comap ρ)
    (w846563 : w700544 (w642662 ρ c)) :
    J'.comap ιB = w993867 := by
  have w647923 : (w642662 π C).comap ιB = w642662 ρ c := by
    rw [w319826, w319826, ← Scheme.IdealSheafData.comap_comp, hsq,
      Scheme.IdealSheafData.comap_comp, w362383]
  have w036682 : w642662 ρ c ^ m * J'.comap ιB = w642662 ρ c ^ m * w993867 := by
    rw [hsucc, ← w647923, ← Scheme.IdealSheafData.w074049, ← Scheme.IdealSheafData.w918994,
      w462571, ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp, w405475]
  exact (w846563.pow m).w345241 w036682

private theorem w424231
    (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    t ≤ s.length →
    (∀ i < t, ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult i).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)) →
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  induction t with
  | zero =>
      intro _ _
      have hs0 : s.w011900 0 = s.isoZero.hom := by
        rw [← w389887.w293577 s.tow129261 0, w389887.v161519,
          w389887.w853430]
      have hsq := (w081321 hres hno T j hj I₀ E₀ s hpr 0).trans
        (congrArg (fun f => f ≫ w714788 T j hj I₀ E₀) hs0)
      have hb := w485295 (w217601 hres hno T j hj I₀ E₀ s hpr 0)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).proj 0) s.isoZero.hom
        (w714788 T j hj I₀ E₀) I₀ hsq
      rw [w389887.v161519] at hb
      rw [w389887.w987355]
      exact hb.trans s.w263128.symm
  | succ t ih =>
      intro ht w157548
      have w714513 : t < s.length := Nat.lt_of_succ_le ht
      have w405475 := ih (Nat.le_of_lt w714513) (fun i hi => w157548 i (Nat.lt_succ_of_lt hi))
      have := w125138 hres hno T j hj I₀ E₀ s hpr t
      have w362383 : ((w663906 hres hno T j hj I₀ E₀ s hpr).center t).comap
            (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
        rw [w800443]
        exact w711317 _ _
      have w462571 : w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
              ((w663906 hres hno T j hj I₀ E₀ s hpr).center t) ^ T.mult *
            (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult (t + 1) =
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
            ((w663906 hres hno T j hj I₀ E₀ s hpr).map t) :=
        w389887.w212573 (w663906 hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
          (w157548 t (Nat.lt_succ_self t))
      have w289653 : w718279 (s.w058096 t) (s.center t) :=
        (w519411.w673309 s).tow389887.w422292 t
          (by rw [w519411.w661809]; exact w714513)
      exact w046737 T.mult ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        (w217601 hres hno T j hj I₀ E₀ s hpr t)
        (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1)) (s.w058096 t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult (t + 1))
        (s.center t) (s.ideal t) (s.ideal (t + 1))
        (w169098 hres hno T j hj I₀ E₀ s hpr t) w362383 w405475 w462571
        (s.w723795 t w714513) (w861720 w289653)

theorem w120385 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  w424231 hres hno T j hj I₀ E₀ s hpr t ht hinv.w868302

theorem w624471 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι := by
  refine Eq.trans (Scheme.IdealSheafData.comap_comp ..) ?_
  exact congrArg
    (fun I : (s.tow129261.v482225 t).IdealSheafData =>
      I.comap (w189907 T j hj I₀ E₀ s U₀ t).ι)
    (w120385 hinv ht)

theorem w819951 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906)
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (ht : t < s.length) :
    (↑((w663906 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((w663906 hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      w185976 ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t) T.mult := by
  have ht' : t < s.tow129261.length := ht
  have w669565 : t ≤ s.length := le_of_lt ht
  have w155656 : 0 < T.mult := hm
  have : AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.w324902
  have : AlgebraicGeometry.IsClosedImmersion
      (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    w781446 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have : AlgebraicGeometry.Smooth
      (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t) := by
    rw [w167954 T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact w474378 T j hj I₀ E₀ s U₀ hV t (le_of_lt ht')
  have hdom := hinv.w315986 (T.mult - 1) (Nat.sub_lt w155656 Nat.one_pos)
  have w185738 : ∀ l < T.mult,
      w972738 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact w332584 hres hno T j hj I₀ E₀ s hpr w766263 l hl t w669565
      (hinv.w868302) (hinv.w297371 l (le_of_lt hl))
  have hc : (w663906 hres hno T j hj I₀ E₀ s hpr).center t =
      w896909 (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι) :=
    w682433 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht'
  have w036682 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
      (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι :=
    w624471 hinv w669565
  intro x hx
  rw [hc, w199993] at hx
  obtain ⟨y, hy0, rfl⟩ := hx
  have hy1 : y ∈ w185976 ((s.ideal t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι) T.mult :=
    w482925 T j hj I₀ E₀ s U₀ hV t ht' hy0
  have hy2 : y ∈ w185976
      (((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)) T.mult := by
    rw [w036682]
    exact hy1
  exact w546477 T.base
    (w186301 hres hno T j hj I₀ E₀ s hpr t)
    (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) T.mult hm
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t)
    (fun l => w972738 hres hno T j hj I₀ E₀ s hpr l t) hdom w185738 y hy2

private theorem w808469 {A S P : Scheme.{u}} (g : A ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion g] (f : S ⟶ P) :
    Scheme.Hom.ker (g ≫ f) = Scheme.Hom.ker ((Scheme.Hom.ker g).subschemeι ≫ f) := by
  symm
  rw [← w889211 g, Category.assoc, Scheme.Hom.ker_comp_of_isIso]

private theorem w963154 {A S P : Scheme.{u}} (e : A ≅ S) (f : S ⟶ P)
    (C : A.IdealSheafData) :
    w896909 (e.hom ≫ f) C = w896909 f (C.comap e.inv) := by
  have : AlgebraicGeometry.IsClosedImmersion (C.subschemeι ≫ e.hom) := inferInstance
  have w441061 : Scheme.Hom.ker (C.subschemeι ≫ e.hom) = C.comap e.inv := by
    rw [← w035981]
    exact w758737 e C
  rw [w035981, w035981, ← Category.assoc,
    w808469 (C.subschemeι ≫ e.hom) f, w441061]

theorem w493754 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : w374531.{u}) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906)
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (ht : t < s.length) :
    w537593 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) := by
  have ht' : t < s.tow129261.length := ht
  have w387345 : AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.w324902
  have hci : AlgebraicGeometry.IsClosedImmersion
      (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    w781446 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  obtain ⟨e, he⟩ :
      ∃ e : _ ≅ (Scheme.Hom.ker
          (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subscheme,
        e.hom ≫ (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι =
          w478324 T j hj I₀ E₀ s hres hno hpr U₀ t :=
    ⟨(w270152 (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).symm,
      w572132 (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)⟩
  have hcomp : e.inv ≫ w478324 T j hj I₀ E₀ s hres hno hpr U₀ t =
      (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
    calc e.inv ≫ w478324 T j hj I₀ E₀ s hres hno hpr U₀ t
        = e.inv ≫ (e.hom ≫
            (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι) := by
          rw [he]
      _ = (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
          rw [Iso.inv_hom_id_assoc]
  have w490711 : w059955 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) := by
    have h1 := w581863 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) j hinv.w385908 hinv.w414394
    rwa [w553888 _ _ hinv.w385908, hinv.w987021] at h1
  have w170109 : w537593
      (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j)) := by
    rw [w167954 T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact w958697 _ _ _ _ hinv.w468255.symm
      (w281771 T j hj I₀ E₀ s U₀ hV t ht')
  have hq : e.inv ≫ (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t)
      = (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t := by
    rw [← Category.assoc, hcomp]
  have w363727 : List.map (fun D => D.comap e.inv)
        (List.map (fun D => D.comap (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t))
          (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j))
      = List.map (fun D => D.comap
          (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
          (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro D _
    simp only [Function.comp_apply]
    rw [← Scheme.IdealSheafData.comap_comp, hcomp]
  have w471838 : w537593
      ((Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t)
      (((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι).comap e.inv)
      (List.map (fun D => D.comap
          (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j)) := by
    have h2 := w242422
      (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t) e.symm
      ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j)) w170109
    rw [← hq, ← w363727]
    exact h2
  have w137697 := hlift T.base ((w663906 hres hno T j hj I₀ E₀ s hpr).obj t)
      (w186301 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) w490711
      (((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι).comap e.inv) w471838
  have w102701 := w963154 e
      (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι
      ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι)
  rw [he] at w102701
  rw [← w102701, ← w682433 T j hj I₀ E₀ s hres hno hpr U₀ hU hm
    hsupp t ht'] at w137697
  exact w137697

theorem w288112 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : w374531.{u}) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906)
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (ht : t < s.length) :
    w537593 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) := by
  refine w919721 _ _ _ j hinv.w385908 ?_
  rw [w553888 _ j hinv.w385908, hinv.w987021]
  exact w493754 hinv hlift hm hV hU hsupp ht

theorem w295958
    {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (w972738 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t) := by
  by_cases hlm : l < T.mult
  · have w482465 : AlgebraicGeometry.IsNoetherian
        ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      w174852 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
    have w387345 : AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t) :=
      hinv.w324902
    have w669565 : t ≤ s.length := le_of_lt ht
    have w462571 : w972738 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t ^ (T.mult - l) :=
      w332584 hres hno T j hj I₀ E₀ s hpr w766263 l hlm t w669565
        hinv.w868302 (hinv.w297371 l hl)
    have hcs := w237408 T.base
      (w186301 hres hno T j hj I₀ E₀ s hpr t)
      (w972738 hres hno T j hj I₀ E₀ s hpr l t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t) l T.mult hlm w462571
    have hsub := w819951 hinv w766263 hm hV hU hsupp ht
    have hle : w972738 hres hno T j hj I₀ E₀ s hpr l t ≤
        (w663906 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
      w545916 (w186301 hres hno T j hj I₀ E₀ s hpr t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
        (w972738 hres hno T j hj I₀ E₀ s hpr l t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t)
        (w288112 hinv hlift hm hV hU hsupp ht) (T.mult - l)
        (fun x hx => hcs (hsub hx))
    have hlen : t < (w663906 hres hno T j hj I₀ E₀ s hpr).length := by
      rw [w380489 hres hno T j hj I₀ E₀ s hpr]
      exact ht
    obtain ⟨B, hB, -⟩ := w374717
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      (w972738 hres hno T j hj I₀ E₀ s hpr l t) (T.mult - l)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w422292 t hlen) hle
    exact ⟨B, hB⟩
  · refine ⟨(w972738 hres hno T j hj I₀ E₀ s hpr l t).comap
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, pow_zero, one_mul]

theorem w953689 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916}
    {U₀ : (s.tow129261.v482225 0).Opens} {t : ℕ}
    (hinv : w745360 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    w972738 hres hno T j hj I₀ E₀ s hpr l t ≤
      (w663906 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  have w387345 : AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.w324902
  refine w545916 (w186301 hres hno T j hj I₀ E₀ s hpr t)
    ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
    (w972738 hres hno T j hj I₀ E₀ s hpr l t)
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t)
    (w288112 hinv hlift hm hV hU hsupp ht) (T.mult - l) ?_
  by_cases hlm : l < T.mult
  · have w669565 : t ≤ s.length := le_of_lt ht
    have w462571 : w972738 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t ^ (T.mult - l) :=
      w332584 hres hno T j hj I₀ E₀ s hpr w766263 l hlm t w669565
        hinv.w868302 (hinv.w297371 l hl)
    have hcs := w237408 T.base
      (w186301 hres hno T j hj I₀ E₀ s hpr t)
      (w972738 hres hno T j hj I₀ E₀ s hpr l t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t) l T.mult hlm w462571
    have hsub := w819951 hinv w766263 hm hV hU hsupp ht
    exact fun x hx => hcs (hsub hx)
  · have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, w846722]
    exact Set.subset_univ _

end w745360

theorem w046672 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens)
    (w636585 : w059955 T.w011900 E₀) (w618255 : j < E₀.length)
    (w515234 : E₀[j]'w618255 = Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : w265407 (List.map
          (fun D => D.comap (w478324 T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
        w265407 (List.map (fun D => D.comap U₀.ι) (s.boundary 0))) :
    w745360 hres hno T j hj I₀ E₀ s hpr U₀ 0 := by
  have w805141 : AlgebraicGeometry.Smooth T.w011900 := inferInstance
  have w324397 : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := inferInstance
  have hps : w186301 hres hno T j hj I₀ E₀ s hpr 0 = T.w011900 :=
    w527824 hres hno T j hj I₀ E₀ s hpr
  have w700477 : (w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ 0 = E₀ :=
    w857818 hres hno T j hj I₀ E₀ s hpr
  have hidx : j < ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ 0).length := by
    rw [w700477]; exact w618255
  have w579870 : w636749 T.base T.w011900 0 I₀ = I₀ := by
    have h1 := w716219 T.base T.w011900 I₀ 1
    have h2 := w217383 T.base T.w011900 I₀
    rw [h1, Nat.sub_self] at h2
    exact h2
  have w541956 : (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult 0 = I₀ := by
    have e1 := w746179 hres hno T j hj I₀ E₀ s hpr 0
    have e2 := w981971 hres hno T j hj I₀ E₀ s hpr 0
    rw [e2, w579870] at e1
    exact e1.symm
  refine
    { w297371 := ?_
      w385908 := hidx
      w315986 := ?_
      w468255 := ?_
      w414394 := ?_
      w987021 := ?_
      w324902 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro w520583 n _
    have w963259 := @w955238 T.base _ _
      (w186301 hres hno T j hj I₀ E₀ s hpr 0) T.w011900 w520583 w324397 hps n I₀
    have key : w636749 T.base (w186301 hres hno T j hj I₀ E₀ s hpr 0) n
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult 0) =
        w972738 hres hno T j hj I₀ E₀ s hpr n 0 := by
      rw [w541956]
      exact w963259.trans (w981971 hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_trans (le_of_eq key) (le_iSup_of_le n (le_iSup_of_le le_rfl (le_of_eq ?_)))
    simp only [Nat.sub_self, w332671]
  · rw [w700477]
    exact hcmp
  · rw [hps, w700477]
    exact w636585
  · revert hidx
    rw [w700477]
    intro h
    exact w515234
  · rw [hps]
    exact w805141

end w027093

end w947660

end
