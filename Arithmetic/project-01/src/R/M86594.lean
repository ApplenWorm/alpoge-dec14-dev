import Mathlib
import R.M73586
import R.M78301
import R.M66304
import R.M09965
import R.M83154
import R.M29553
import R.M17658
import R.M91027
import R.M56247
import R.M32825
import R.M10244
import R.M76172
import R.M93968
import R.M20838
import R.M85715
import R.M49967
import R.M19847
import R.M99152
import R.M95436
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

private theorem w732713 {W : Scheme.{u}} (l : List W.IdealSheafData) :
    List.map (fun D : W.IdealSheafData => D.comap (𝟙 W)) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

private theorem w810062 {α : Type*} (A : List α) (e : α) (j n : ℕ)
    (hj : j < A.length) (hn : n = A.length - 1) :
    List.take n ((A ++ [e]).eraseIdx j) = A.eraseIdx j := by
  subst hn
  have hlen : (A.eraseIdx j).length = A.length - 1 := by
    rw [List.length_eraseIdx, if_pos hj]
  rw [List.eraseIdx_append_of_lt_length hj, ← hlen, List.take_left]

private theorem w587318 {α : Type*} (A : List α) (j n : ℕ) (hj : j < A.length)
    (hn : n = A.length - 1) : List.take n (A.eraseIdx j) = A.eraseIdx j := by
  subst hn
  refine List.take_of_length_le ?_
  rw [List.length_eraseIdx, if_pos hj]

private theorem w418417 {Y : Scheme.{u}} (m : ℕ) :
    (⊤ : Y.IdealSheafData) ^ m = ⊤ := by
  rw [← Scheme.IdealSheafData.one_eq_top, one_pow]

private theorem w787992 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A F : X.IdealSheafData) (F' : Y.IdealSheafData) (m : ℕ) (hF' : F' = F.comap g)
    (w846563 : w700544 F') (hex : ∃ B : X.IdealSheafData, F ^ m * B = A) :
    v224228 (A.comap g) F' m = (v224228 A F m).comap g := by
  have w127870 : F ^ m * v224228 A F m = A := w925659 A F m hex
  have w974735 : F' ^ m * (v224228 A F m).comap g = A.comap g := by
    rw [hF', ← Scheme.IdealSheafData.w074049, ← Scheme.IdealSheafData.w918994, w127870]
  have w676034 : F' ^ m * v224228 (A.comap g) F' m = A.comap g :=
    w925659 (A.comap g) F' m ⟨_, w974735⟩
  exact (w846563.pow m).w345241 (w676034.trans w974735.symm)

private theorem w742390 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hX : AlgebraicGeometry.IsNoetherian X) (hY : AlgebraicGeometry.IsNoetherian Y)
    (w947021 : AlgebraicGeometry.Flat g)
    (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z) (Z' : Y.IdealSheafData) (hZ' : Z' = Z.comap g)
    (B : List X.IdealSheafData) (E : List Y.IdealSheafData)
    (w550553 : w933046.w189128 (List.map (fun D => D.comap g) B) E)
    (j : ℕ) (hj : j < B.length) (w618255 : j < E.length)
    (w967991 : List.take (j + 1) E = List.take (j + 1) (List.map (fun D => D.comap g) B)) :
    w933046.w189128
      (List.take (E.length - 1)
        ((List.map (w138317 (𝟙 Y) Z') (List.map (fun D => D.comap (𝟙 Y)) E)
          ++ [w642662 (𝟙 Y) Z']).eraseIdx j))
      (List.map (fun D => D.comap g)
        (List.take (B.length - 1)
          ((List.map (w138317 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
            ++ [w642662 (𝟙 X) Z]).eraseIdx j))) := by
  have := hX
  have := hY
  have := w947021
  subst hZ'
  have hst : ∀ D : X.IdealSheafData,
      (w138317 (𝟙 X) Z D).comap g
        = w138317 (𝟙 Y) (Z.comap g) (D.comap g) := fun D =>
    w711354 (𝟙 X) g (𝟙 Y) g
      (CategoryTheory.IsPullback.id_vert g) Z D w512847
  have hcomp : List.map ((fun D : X.IdealSheafData => D.comap g)
        ∘ w138317 (𝟙 X) Z) B
      = List.map (w138317 (𝟙 Y) (Z.comap g))
          (List.map (fun D : X.IdealSheafData => D.comap g) B) := by
    rw [List.map_map]
    exact List.map_congr_left (fun D _ => hst D)
  rw [w732713, w732713,
    w810062 (List.map (w138317 (𝟙 Y) (Z.comap g)) E)
      (w642662 (𝟙 Y) (Z.comap g)) j (E.length - 1) (by simpa using w618255) (by simp),
    w810062 (List.map (w138317 (𝟙 X) Z) B)
      (w642662 (𝟙 X) Z) j (B.length - 1) (by simpa using hj) (by simp),
    ← List.eraseIdx_map, List.map_map, hcomp]
  refine ((w933046.w189128.map (w138317 (𝟙 Y) (Z.comap g))
    (w879736 (𝟙 Y) (Z.comap g)) w550553).v305169 j ?_).symm
  rw [← List.map_take, ← List.map_take, ← List.map_take, w967991, List.map_take]

theorem w978067
    (w421934 : ∀ (T : w933046.{u}), T.v225906 →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * w411115 T j hj ^ T.mult = T.ideal)
    (w289653 : ∀ (T : w933046.{u}), T.v225906 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), w718279 (𝟙 T.scheme) (w411115 T j hj)) :
    ∀ (T : w933046.{u}), T.v225906 →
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
                (w006557 T j hj).comap h := by
  intro T hV Y q h w387345 hq E' w550553 j hj w618255 w967991 hV' hO hpre
  have w267754 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞) :=
    (w933046.w078772 T).1 hO
  have hex : ∃ B : T.scheme.IdealSheafData, w411115 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := w421934 T hV w267754 j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have w846563 : w700544 (w411115 ((T.w140027 Y q h).w430183 E') j w618255) := by
    have hb := w289653 ((T.w140027 Y q h).w430183 E') hV' j w618255
    have hc := w861720 hb
    rwa [w319826, Scheme.IdealSheafData.comap_id] at hc
  have key := w787992 h T.ideal (w411115 T j hj)
      (w411115 ((T.w140027 Y q h).w430183 E') j w618255) T.mult hpre w846563 hex
  simp only [w006557, w319826, Scheme.IdealSheafData.comap_id]
  exact key

theorem w920211
    (w164620 : ∀ (T : w933046.{u}), T.v225906 →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * w411115 T j hj ^ T.mult = T.ideal)
    (w289653 : ∀ (T : w933046.{u}), T.v225906 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), w718279 (𝟙 T.scheme) (w411115 T j hj)) :
    ∀ (T : w933046.{u}), T.v225906 →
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
                  (List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j))) := by
  intro T hV Y q h w387345 hq E' w550553 j hj w618255 w967991 hV' hO hpre
  have hsmooth : AlgebraicGeometry.Smooth h := w387345
  have w340201 : (T.w140027 Y q h).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary :=
    w933046.w970315 T Y q h
  rw [w340201] at w550553 w967991
  exact w742390 h hV.v980632 hV'.v980632 inferInstance
    (w411115 T j hj) (w289653 T hV j hj)
    (w411115 ((T.w140027 Y q h).w430183 E') j w618255) hpre
    T.boundary E' w550553 j hj w618255 w967991

theorem w414814
    (w421934 : ∀ (T : w933046.{u}), T.v225906 →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * w411115 T j hj ^ T.mult = T.ideal)
    (w920455 : ∀ (T : w933046.{u}), T.v225906 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), w718279 (𝟙 T.scheme) (w411115 T j hj))
    (T : w933046.{u}) (hV : T.v225906)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (w411115 T j hj).comap h = ⊤) :
    (w006557 T j hj).comap h = (w411859 T).comap h := by
  have hex : ∃ B : T.scheme.IdealSheafData, w411115 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := w421934 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have w127870 : w411115 T j hj ^ T.mult * v224228 T.ideal (w411115 T j hj) T.mult = T.ideal :=
    w925659 T.ideal (w411115 T j hj) T.mult hex
  have w974735 := congrArg (fun I : T.scheme.IdealSheafData => I.comap h) w127870
  simp only [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049, htop,
    w418417, Scheme.IdealSheafData.top_mul] at w974735
  simp only [w006557, w411859, w319826,
    Scheme.IdealSheafData.comap_id]
  exact w974735

theorem w116050
    (w164620 : ∀ (T : w933046.{u}), T.v225906 →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * w411115 T j hj ^ T.mult = T.ideal)
    (w920455 : ∀ (T : w933046.{u}), T.v225906 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), w718279 (𝟙 T.scheme) (w411115 T j hj))
    (T : w933046.{u}) (hV : T.v225906)
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (w411115 T j hj).comap h = ⊤) :
    w933046.w189128
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j)))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j))) := by
  have w037488 : AlgebraicGeometry.IsNoetherian T.scheme := hV.v980632
  have w037698 : ∀ D : T.scheme.IdealSheafData,
      (w138317 (𝟙 T.scheme) (w411115 T j hj) D).comap h = D.comap h := by
    intro D
    have hg : ((w411115 T j hj).comap (𝟙 T.scheme)).comap h = ⊤ := by
      rw [Scheme.IdealSheafData.comap_id]; exact htop
    have h2 := w709069 (𝟙 T.scheme) (w411115 T j hj) D h hg
    rw [h2, Scheme.IdealSheafData.comap_id]
  have w221876 : w969189 T j hj
      = List.map (w138317 (𝟙 T.scheme) (w411115 T j hj))
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary)
        ++ [w642662 (𝟙 T.scheme) (w411115 T j hj)] := rfl
  have hR : w969189 T j hj
      = List.map (w138317 (𝟙 T.scheme) (w411115 T j hj)) T.boundary
        ++ [w642662 (𝟙 T.scheme) (w411115 T j hj)] := by
    rw [w221876, w732713]
  have key : List.map (fun D : T.scheme.IdealSheafData => D.comap h)
        ((List.map (w138317 (𝟙 T.scheme) (w411115 T j hj)) T.boundary).eraseIdx j)
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) := by
    rw [← List.eraseIdx_map, ← List.eraseIdx_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun D _ => w037698 D)
  rw [hR, w367353 T,
    w810062
      (List.map (w138317 (𝟙 T.scheme) (w411115 T j hj)) T.boundary)
      (w642662 (𝟙 T.scheme) (w411115 T j hj)) j (T.boundary.length - 1)
      (by simpa using hj) (by simp),
    w587318 T.boundary j (T.boundary.length - 1) hj rfl, key]
  exact w067216.w977349 _

theorem w186638
    (w421934 : ∀ (T : w933046.{u}), T.v225906 →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * w411115 T j hj ^ T.mult = T.ideal)
    (w289653 : ∀ (T : w933046.{u}), T.v225906 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), w718279 (𝟙 T.scheme) (w411115 T j hj))
    (T : w933046.{u}) (hV : T.v225906)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData)
    (w564960 : w933046.w189128 E' (T.v288993 K f).boundary)
    (w618255 : j < E'.length)
    (w807646 : List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary)
    (hV' : ((T.v288993 K f).w430183 E').v225906)
    (hpre : w411115 ((T.v288993 K f).w430183 E') j w618255 =
      (w411115 T j hj).comap (w164210 T K f)) :
    w006557 ((T.v288993 K f).w430183 E') j w618255 =
      (w006557 T j hj).comap (w164210 T K f) := by
  have hex : ∃ B : T.scheme.IdealSheafData, w411115 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := w421934 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have w846563 : w700544 (w411115 ((T.v288993 K f).w430183 E') j w618255) := by
    have hb := w289653 ((T.v288993 K f).w430183 E') hV' j w618255
    have hc := w861720 hb
    rwa [w319826, Scheme.IdealSheafData.comap_id] at hc
  have key := w787992 (w164210 T K f) T.ideal
      (w411115 T j hj)
      (w411115 ((T.v288993 K f).w430183 E') j w618255) T.mult hpre w846563 hex
  simp only [w006557, w319826, Scheme.IdealSheafData.comap_id]
  exact key

theorem w397664
    (w164620 : ∀ (T : w933046.{u}), T.v225906 →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * w411115 T j hj ^ T.mult = T.ideal)
    (w289653 : ∀ (T : w933046.{u}), T.v225906 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), w718279 (𝟙 T.scheme) (w411115 T j hj))
    (T : w933046.{u}) (hV : T.v225906)
    (w119559 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData)
    (w550553 : w933046.w189128 E' (T.v288993 K f).boundary)
    (w618255 : j < E'.length)
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary)
    (hV' : ((T.v288993 K f).w430183 E').v225906)
    (hpre : w411115 ((T.v288993 K f).w430183 E') j w618255 =
      (w411115 T j hj).comap (w164210 T K f)) :
    w933046.w189128
      (List.take (E'.length - 1)
        ((w969189 ((T.v288993 K f).w430183 E') j w618255).eraseIdx j))
      (List.map (fun D => D.comap (w164210 T K f))
        (List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j))) := by
  have w340201 : (T.v288993 K f).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap (w164210 T K f))
          T.boundary := w933046.w255844 T K f
  rw [w340201] at w550553 w967991
  exact w742390 (w164210 T K f) hV.v980632
    hV'.v980632 inferInstance
    (w411115 T j hj) (w289653 T hV j hj)
    (w411115 ((T.v288993 K f).w430183 E') j w618255) hpre
    T.boundary E' w550553.symm j hj w618255 w967991

end w027093

end w947660

end
