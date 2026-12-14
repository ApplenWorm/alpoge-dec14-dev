import Mathlib
import R.M25534
import R.M29553
import R.M91027
import R.M49707
import R.M56247
import R.M32825
import R.M59391
import R.M74160
import R.M10522
import R.M49311
import R.M05604
import R.M48496
import R.M17065
import R.M25829
import R.M23342
import R.M33294
import R.M51575
import R.M87560
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

structure w842557 (hres : w818840.{u}) : Prop where
  w695761 :
    ∀ (L : w015599.{u}) (j : ℕ) (T : w933046.{u}), T.v225906 →
      j < T.boundary.length →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        h ≫ T.w011900 = q →
        ∀ (E' : List Y.IdealSheafData),
          ((T.w140027 Y q h).w430183 E').v225906 →
          (w185976 T.ideal T.mult).Nonempty →
          w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult = ∅ →
          ∀ (B' : w129261 Y), B'.length = 0 →
            w543961 h B' (((w605563 hres).w645358 L j T).tow129261)
  baseChange : w294255.{u}
  w230207 : w100059.{u}
  w059441 : w397748.{u}
  w462208 : w681561.{u}
  w624526 : w041423.{u}
  w846500 : w786817.{u}
  core : w992598 hres w901071
  w064477 : w404000 hres w901071

theorem w842557.tow872074 {hres : w818840.{u}}
    (w660186 : w842557 hres) :
    w676715 hres w901071 :=
  w660186.core.tow872074

theorem w842557.w003291 {hres : w818840.{u}}
    (w660186 : w842557 hres) (L : w015599.{u}) (j : ℕ) :
    w907867 hres L j :=
  w688340 hres L j
    (fun T hV hj Y q h _ hq E' hV' hcs hcs' B' hB' =>
      w660186.w695761 L j T hV hj Y q h hq E' hV' hcs hcs' B' hB')

theorem w842557.w436218 {hres : w818840.{u}}
    (w660186 : w842557 hres) (n : ℕ) (L O : w015599.{u})
    (_hL : w715467 (fun d => d < n) L O) :
    ∀ (j : ℕ) (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      (w185976 T.ideal T.mult).Nonempty → w057400 hres L j T hV hj := by
  intro j T hV hj w131722 hO hD hcs
  have : AlgebraicGeometry.IsNoetherian T.scheme := w298381 T hV
  have h := w714426 hres w660186.tow872074 L j T hV hj hO hD hcs.ne_empty
  rcases h with ⟨w512847, hpr, w062960, w424931⟩ | ⟨w512847, hb, hpr, w062960, w424931⟩
  · exact Or.inl ⟨w512847, hpr, w062960, w424931 w062960⟩
  · exact Or.inr ⟨w512847, hb, hpr, w062960, w424931 w062960⟩

end w027093

private theorem w097418
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u}) (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) (j : ℕ) :
    w027093.w002063 n L j := by
  constructor
  · intro T hV hdim hO w634891 hj hcs Y q h _ _ hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs' w512847 hZ'
    exact w027093.w986965 hres w828552 n L O hL j hbc T hV hdim hO w634891
      hj hcs Y q h hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs' w512847 hZ'
  · intro T hV hdim hO w634891 hj hcs Y q h _ _ hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs' w512847 hZ'
    exact w027093.w544941 hres w828552 n L O hL j hbc T hV hdim hO w634891
      hj hcs Y q h hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs' w512847 hZ'

theorem w934532
    (hres : w818840.{u})
    (w660186 : w027093.w842557 hres) :
    ∀ (n : ℕ) (L O : w015599.{u}),
      w715467 (fun d => d < n) L O →
      ∀ (j : ℕ),
        w883508 (fun d => d ≤ n) j ((w605563 hres).w645358 L j) L := by
  intro n L O hL j
  have w254971 : ∀ (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      (w185976 T.ideal T.mult).Nonempty → w027093.w057400 hres L j T hV hj :=
    fun T hV hj hdim hO w634891 hcs => w660186.w436218 n L O hL j T hV hj hdim hO w634891 hcs
  have w477229 : ∀ (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      w185976 T.ideal T.mult ≠ ∅ → w027093.w057400 hres L j T hV hj :=
    fun T hV hj hdim hO w634891 hcs =>
      w254971 T hV hj hdim hO w634891 (Set.nonempty_iff_ne_empty.mpr hcs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV hdim hO w634891 hj K _ _ f E' w550553 w967991 hV' w005108 w494166 w586251 w618255
    have w091449 : j < E'.length := w618255
    exact w027093.w124186 hres w660186.tow872074 w660186.baseChange
      w660186.w462208 w660186.w846500 n L O hL j w477229 T hV hdim hO w634891 hj K f E' w550553 w967991
      hV' w005108 w494166 w586251 w091449
  · intro T hV hdim hO w634891 hj K _ _ f E' w550553 w967991 hV' w005108 w494166 w586251 w618255
    have w091449 : j < E'.length := w618255
    exact w027093.w118650 hres w660186.tow872074
      w660186.baseChange w660186.w462208 w660186.w846500 n L O hL j w477229 T hV hdim hO w634891 hj K f E'
      w550553 w967991 hV' w005108 w494166 w586251 w091449
  · intro T hV hdim hO w634891 hj i hi x
    exact w140612 hres w660186.tow872074 n L j T hV hdim hO w634891 hj i hi x
  · intro T hV hdim hO w634891 hj i hi
    exact w900228 hres w660186.tow872074 n L O hL j T hV hdim hO w634891
      hj i hi
  · intro T hV hdim hO w634891 hj hm J w295866 w286097 w588651
    exact w835190 hres w660186.tow872074 n L O hL j T hV hdim hO
      (fun _ => w634891) hj hm J w295866 w286097 w588651
  · intro T hV hdim hO w634891 hj
    obtain ⟨D, b, h1, h2, h3, h4, h5, w911673, h7⟩ :=
      w046525 hres w660186.tow872074 w660186.w064477 n L O hL j T hV hdim hO
        w634891 hj
    refine ⟨D, b, h1, h2, h3, h4, ?_, w911673, ?_⟩
    · intro t ht hb
      exact h5 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
    · intro t ht hb
      exact h7 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
  · intro T hV hdim hO w634891 hj Y q h _ hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255
    have w091449 : j < E'.length := w618255
    exact w027093.w181447 hres w660186.tow872074 w660186.baseChange
      w660186.w230207 n L j (w660186.w003291 L j)
      (w501842 hres w660186.tow872074 w660186.baseChange
        w660186.w059441 n L O hL j)
      w254971 T hV hdim hO w634891 hj Y q h hq E' w550553 w967991 hV' w005108 w494166 w586251 w091449
  · intro T hV hdim hO w634891 hj Y q h _ _ hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255
    have w091449 : j < E'.length := w618255
    exact w027093.w231936 hres w660186.tow872074 w660186.baseChange
      w660186.w230207 n L j
      (w097418 hres w660186.tow872074 w660186.baseChange n L O hL j)
      w254971 T hV hdim hO w634891 hj Y q h hq E' w550553 w967991 hV' w005108 w494166 w586251 w091449
  · intro T hV hdim hO w634891 hj hcs
    exact w527343 hres n L j T hV hdim hO w634891 hj hcs

theorem w613209
    (hres : w818840.{u})
    (w660186 : w027093.w842557 hres) :
    ∀ (n : ℕ) (L O : w015599.{u}),
      w715467 (fun d => d < n) L O →
      w516871 (fun d => d ≤ n) fun j => (w605563 hres).w645358 L j :=
  fun n L O hL =>
    w239488 hres w660186.tow872074 w660186.baseChange w660186.w624526
      n L O hL (w660186.w436218 n L O hL)

end w947660

end
