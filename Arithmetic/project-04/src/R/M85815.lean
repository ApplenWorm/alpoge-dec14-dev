import Mathlib
import R.M25534
import R.M73586
import R.M47406
import R.M43716
import R.M66304
import R.M58397
import R.M78761
import R.M82921
import R.M10784
import R.M97060
import R.M90830
import R.M29553
import R.M17658
import R.M91027
import R.M00602
import R.M10244
import R.M76172
import R.M19847
import R.M99152
import R.M95436
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

namespace w981066

private theorem w548314 {α : Type u} [TopologicalSpace α]
    (S : TopologicalSpace.Closeds α) (x : α) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem w593757 {Y : Scheme.{u}} (F : Y.IdealSheafData) :
    v243604 F (⊤ : Y.IdealSheafData) = ⊤ := by
  have h := w828430 (𝟙 Y) F (⊤ : Y.IdealSheafData)
  rw [w024923, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id] at h
  exact top_le_iff.mp h

private theorem w360123 {X : Scheme.{u}} (A B : X.IdealSheafData) (U : X.Opens) :
    w360251 (A * B) U = w360251 A U * w360251 B U :=
  Scheme.IdealSheafData.w918994 A B U.ι

private theorem w879082 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z D : X.IdealSheafData) (U : X.Opens) :
    w360251 (w138317 (𝟙 X) Z D) U =
      v243604 (w360251 Z U) (w360251 D U) := by
  have h1 := w446271 (𝟙 X) Z D U
  have h2 := w189604 U (𝟙 U.toScheme) Z D
  rw [Category.id_comp] at h2
  rw [h1, Category.comp_id, h2, w024923, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id]

private theorem w799762 {α : Type u} (g : α → α) : ∀ l : List α,
    (∀ (i : ℕ) (h : i < l.length), g (l[i]'h) = l[i]'h) → l.map g = l
  | [], _ => rfl
  | a :: t, h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _)
      have ht : t.map g = t :=
        w799762 g t (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      rw [List.map_cons, h0, ht]

private theorem w739093 {α : Type u} (g : α → α) : ∀ (l : List α) (j : ℕ),
    (∀ (i : ℕ) (h : i < l.length), i ≠ j → g (l[i]'h) = l[i]'h) →
    (l.map g).eraseIdx j = l.eraseIdx j
  | [], _, _ => rfl
  | _ :: t, 0, h => by
      have ht : t.map g = t :=
        w799762 g t
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i))
      show t.map g = t
      exact ht
  | a :: t, (m + 1), h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _) (Nat.succ_ne_zero m).symm
      have ht := w739093 g t m
        (fun i hi hij => h (i + 1) (Nat.succ_lt_succ hi) (fun e => hij (by omega)))
      show g a :: (t.map g).eraseIdx m = a :: t.eraseIdx m
      rw [h0, ht]

theorem w730707 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) (i : ℕ) (hi : i < T.boundary.length) (hij : i ≠ j) :
    w138317 (𝟙 T.scheme) (w027093.w411115 T j hj)
        ((T.boundary.get ⟨i, hi⟩).comap (𝟙 T.scheme)) = T.boundary.get ⟨i, hi⟩ := by
  have := hV.v980632
  rw [Scheme.IdealSheafData.comap_id]
  refine w133505 _ _ fun x => ?_
  by_cases hx : x ∈ (w027093.w411115 T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      w830388 T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    rw [w879082, hZU]
    cases hai : a i with
    | none =>
        rw [hnone i hi hai]
        exact w593757 _
    | some t =>
        have w802162 : t ≠ b := by
          intro e
          apply hij
          refine hinj i j hi hj b ?_ hab
          rw [hai, e]
        have ht := hsome i hi t hai
        have w094685 : QuasiCompact
            (w222195 (w027093.w411115 T j hj) (T.boundary.get ⟨i, hi⟩)) :=
          w000701 _ _
        have w423175 := w098234
          (w027093.w411115 T j hj) (T.boundary.get ⟨i, hi⟩) U
        rw [hZU, ht] at w423175
        have := w423175
        rw [ht]
        exact c.w896561 t b w802162
  · refine ⟨(w027093.w411115 T j hj).support.compl,
      (w548314 _ _).mpr hx, ?_⟩
    have hst := w034412 (𝟙 T.scheme)
      (w027093.w411115 T j hj) (T.boundary.get ⟨i, hi⟩)
      (w027093.w411115 T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (w027093.w411115 T j hj).support :=
          (w548314 _ y).mp hy
        simpa using h')
    rw [hst, Scheme.IdealSheafData.comap_id]

theorem w505489 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    w208929 T.w011900 (w027093.w411115 T j hj) :=
  ⟨w033633 T hV j hj, w075417 T hV j hj⟩

theorem w652166 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    w138317 (𝟙 T.scheme) (w027093.w411115 T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)) *
        w027093.w411115 T j hj =
      T.boundary.get ⟨j, hj⟩ := by
  have := hV.v980632
  rw [Scheme.IdealSheafData.comap_id]
  refine w133505 _ _ fun x => ?_
  by_cases hx : x ∈ (w027093.w411115 T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      w830388 T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    have w319989 := hsome j hj b hab
    have w094685 : QuasiCompact
        (w222195 (w027093.w411115 T j hj) (T.boundary.get ⟨j, hj⟩)) :=
      w000701 _ _
    have w423175 := w098234
      (w027093.w411115 T j hj) (T.boundary.get ⟨j, hj⟩) U
    rw [hZU, w319989] at w423175
    have := w423175
    rw [w360123, w879082, hZU, w319989,
      c.w868566 b, Scheme.IdealSheafData.top_mul]
  · refine ⟨(w027093.w411115 T j hj).support.compl,
      (w548314 _ _).mpr hx, ?_⟩
    have w465970 : w360251 (w027093.w411115 T j hj)
        (w027093.w411115 T j hj).support.compl = ⊤ := by
      have h := w423153 (𝟙 T.scheme)
        (w027093.w411115 T j hj) (w027093.w411115 T j hj).support.compl
        (fun y hy => by
          have h' : y ∉ (w027093.w411115 T j hj).support :=
            (w548314 _ y).mp hy
          simpa using h')
      rwa [w102460] at h
    have hst := w034412 (𝟙 T.scheme)
      (w027093.w411115 T j hj) (T.boundary.get ⟨j, hj⟩)
      (w027093.w411115 T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (w027093.w411115 T j hj).support :=
          (w548314 _ y).mp hy
        simpa using h')
    rw [w360123, hst, Scheme.IdealSheafData.comap_id, w465970,
      Scheme.IdealSheafData.mul_top]

theorem w086678 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    Disjoint
      ((w138317 (𝟙 T.scheme) (w027093.w411115 T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))).support : Set ↥T.scheme)
      (((w027093.w411115 T j hj).support : Set ↥T.scheme)) := by
  have := hV.v980632
  rw [Scheme.IdealSheafData.comap_id, Set.disjoint_right]
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
    w830388 T hV j hj x hx
  have w319989 := hsome j hj b hab
  have w094685 : QuasiCompact
      (w222195 (w027093.w411115 T j hj) (T.boundary.get ⟨j, hj⟩)) :=
    w000701 _ _
  have w423175 := w098234
    (w027093.w411115 T j hj) (T.boundary.get ⟨j, hj⟩) U
  rw [hZU, w319989] at w423175
  have := w423175
  have hres : w360251 (w138317 (𝟙 T.scheme) (w027093.w411115 T j hj)
      (T.boundary.get ⟨j, hj⟩)) U = ⊤ := by
    rw [w879082, hZU, w319989]
    exact c.w868566 b
  exact w042609 _ U hres x hxU

theorem w031637 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((w027093.w969189 T j hj).eraseIdx j).take (T.boundary.length - 1) =
      T.boundary.eraseIdx j := by
  have hlist : (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (w138317 (𝟙 T.scheme) (w027093.w411115 T j hj)) =
      T.boundary.map (fun D =>
        w138317 (𝟙 T.scheme) (w027093.w411115 T j hj) (D.comap (𝟙 T.scheme))) := by
    simp only [List.map_map, Function.comp_def]
  have key := w739093
    (fun D : T.scheme.IdealSheafData =>
      w138317 (𝟙 T.scheme) (w027093.w411115 T j hj) (D.comap (𝟙 T.scheme)))
    T.boundary j
    (fun i h hij => w730707 T hV j hj i h hij)
  have hlen : j < (T.boundary.map (fun D =>
      w138317 (𝟙 T.scheme) (w027093.w411115 T j hj)
        (D.comap (𝟙 T.scheme)))).length := by
    simpa using hj
  show ((((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (w138317 (𝟙 T.scheme) (w027093.w411115 T j hj))) ++
      [w642662 (𝟙 T.scheme) (w027093.w411115 T j hj)]).eraseIdx j).take
      (T.boundary.length - 1) = T.boundary.eraseIdx j
  rw [hlist, List.eraseIdx_append_of_lt_length hlen, key]
  exact List.take_left' (List.length_eraseIdx_of_lt hj)

theorem w483688 (T : w933046.{u}) (hV : T.v225906)
    (j : ℕ) (hj : j < T.boundary.length) :
    w059955 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900)
      ((((w027093.w969189 T j hj).eraseIdx j).take (T.boundary.length - 1)).map
        fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  rw [w031637 T hV j hj]
  exact w537264 T.w011900 T.boundary hV.w240350 j hj
    (T.boundary.get ⟨j, hj⟩) rfl

end w981066

end w947660

end
