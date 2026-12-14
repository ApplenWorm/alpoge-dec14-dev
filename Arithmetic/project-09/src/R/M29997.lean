import Mathlib
import R.M98547
import R.M66304
import R.M09965
import R.M97060
import R.M97966
import R.M29553
import R.M20108
import R.M55916
import R.M17658
import R.M80962
import R.M91027
import R.M37205
import R.M63285
import R.M50169
import R.M41112
import R.M28420
import R.M44066
import R.M20838
import R.M04777
import R.M88987
import R.M07460
import R.M49967
import R.M19847
import R.M99152
import R.M95436
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

section w116301

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def w570236.w082377 (t : w570236 p J μ E) (N : X.IdealSheafData) (c : ℕ) :
    ∀ i : ℕ, (t.v482225 i).IdealSheafData
  | 0 => N.comap t.isoZero.hom
  | i + 1 =>
      v224228 ((w570236.w082377 t N c i).comap (t.w058096 i)) (t.w504989 i) c

@[simp]
theorem w570236.w442741 (t : w570236 p J μ E) (N : X.IdealSheafData)
    (c : ℕ) : w570236.w082377 t N c 0 = N.comap t.isoZero.hom :=
  rfl

@[simp]
theorem w570236.w341624 (t : w570236 p J μ E) (N : X.IdealSheafData)
    (c i : ℕ) :
    w570236.w082377 t N c (i + 1) =
      v224228 ((w570236.w082377 t N c i).comap (t.w058096 i)) (t.w504989 i) c :=
  rfl

def w570236.w550706 (t : w570236 p J μ E) (M : X.IdealSheafData) (a c : ℕ) :
    ∀ i : ℕ, (t.v482225 i).IdealSheafData
  | 0 => M.comap t.isoZero.hom
  | i + 1 =>
      v224228 ((w570236.w550706 t M a c i).comap (t.w058096 i) * t.w504989 i ^ c)
        (t.w504989 i) a

@[simp]
theorem w570236.w483793 (t : w570236 p J μ E) (M : X.IdealSheafData)
    (a c : ℕ) : w570236.w550706 t M a c 0 = M.comap t.isoZero.hom :=
  rfl

@[simp]
theorem w570236.w774550 (t : w570236 p J μ E) (M : X.IdealSheafData)
    (a c i : ℕ) :
    w570236.w550706 t M a c (i + 1) =
      v224228 ((w570236.w550706 t M a c i).comap (t.w058096 i) * t.w504989 i ^ c)
        (t.w504989 i) a :=
  rfl

end w116301

section w100650

theorem w843783 {T : w933046.{u}} (hT : T.v225906)
    {N : T.scheme.IdealSheafData} {s : ℕ} (hs : 1 ≤ s)
    (w472461 : ∀ x ∈ w185976 T.ideal T.mult, w900427 N x ≤ (s : ℕ∞)) :
    (T.w927469 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).v225906 ∧
      ∀ x : ↥T.scheme, w900427 (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := by
  have hcz : CharZero T.base := hT.charZero
  have w387345 : AlgebraicGeometry.Smooth T.w011900 := hT.smooth
  have hle : ∀ x : ↥T.scheme,
      w900427 (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := fun x =>
    w850659 T.base T.w011900 N T.ideal T.mult s w472461 x
  have hsub : (↑(N ^ T.mult ⊔ T.ideal ^ s).support : Set ↥T.scheme) ⊆
      (↑T.ideal.support : Set ↥T.scheme) := by
    intro x hx
    by_contra hc
    have h0 : w900427 T.ideal x = 0 := (w392610 T.ideal x).2 hc
    have h1 : (1 : ℕ∞) ≤ w900427 (N ^ T.mult ⊔ T.ideal ^ s) x :=
      (w723165 (N ^ T.mult ⊔ T.ideal ^ s) x).2 hx
    rw [w616583 T.base T.w011900 N T.ideal T.mult s x] at h1
    have h2 : (1 : ℕ∞) ≤ (s : ℕ∞) * w900427 T.ideal x := le_trans h1 (min_le_right _ _)
    rw [h0, mul_zero] at h2
    simp at h2
  have hnz : w378854 (N ^ T.mult ⊔ T.ideal ^ s) := by
    rw [w027300]
    intro Z w512847 w118618
    exact (w027300 T.ideal).1 hT.w388907 Z w512847 (w118618.trans hsub)
  have w098827 : 1 ≤ T.mult * s := by
    have h := Nat.mul_le_mul hT.one_le_mult hs
    simpa using h
  exact ⟨{ charZero := hT.charZero
           w921582 := hT.w921582
           w388907 := hnz
           one_le_mult := w098827
           w004176 := hT.w004176
           smooth := hT.smooth
           w240350 := hT.w240350 }, hle⟩

theorem w499247 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    {M N : T.scheme.IdealSheafData} (hsplit : w879862 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (w472461 : ∀ x ∈ w185976 T.ideal T.mult, w900427 N x ≤ (s : ℕ∞))
    (t : w570236 T.w011900 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i =
        w570236.w082377 t N s i ^ T.mult ⊔
          w570236.w509121 t T.ideal T.mult i ^ s ∧
      w879862 (t.boundary i) (w570236.w509121 t T.ideal T.mult i)
        (w570236.w550706 t M T.mult s i) (w570236.w082377 t N s i) ∧
      ∀ x ∈ w185976 (w570236.w509121 t T.ideal T.mult i) T.mult,
        w900427 (w570236.w082377 t N s i) x ≤ (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have w438451 : w949953.{u} := w653086
  have w969259 : w535376.{u} :=
    w359120 hG.w657666
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hT' := (w843783 hT hs w472461).1
  have key : ∀ j : ℕ, j ≤ t.length →
      (t.ideal j = w570236.w082377 t N s j ^ T.mult ⊔
          w570236.w509121 t T.ideal T.mult j ^ s ∧
        w879862 (t.boundary j) (w570236.w509121 t T.ideal T.mult j)
          (w570236.w550706 t M T.mult s j) (w570236.w082377 t N s j) ∧
        ∀ x ∈ w185976 (w570236.w509121 t T.ideal T.mult j) T.mult,
          w900427 (w570236.w082377 t N s j) x ≤ (s : ℕ∞)) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [t.w263128, w570236.w442741, w570236.w570185,
            Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.w074049,
            Scheme.IdealSheafData.w074049]
        · rw [t.boundary_zero, w570236.w570185, w570236.w483793,
            w570236.w442741]
          exact hsplit.v197415 t.isoZero
        · intro x hx
          have h1 : (T.mult : ℕ∞) ≤ w900427 (T.ideal.comap t.isoZero.hom) x :=
            (w995370 _ _ _).1 hx
          rw [w962299] at h1
          have h2 := w472461 _ ((w995370 _ _ _).2 h1)
          show w900427 (N.comap t.isoZero.hom) x ≤ (s : ℕ∞)
          rw [w962299]
          exact h2
    | succ n ih =>
        intro hn
        have hn' : n < t.length := hn
        obtain ⟨ih1, ih2, ih3⟩ := ih (le_of_lt hn')
        have hbl : w718279 (t.w058096 n) (t.center n) := t.w836267 n hn'
        have w647923 : w642662 (t.w058096 n) (t.center n) = t.w504989 n := by
          rw [w570236.w354559, w319826]
        have w098878 : w700544 (t.w504989 n) := by
          rw [← w647923]
          exact w861720 hbl
        have w536135 := w933046.v225906.v538031 w438451 hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (w570236.w468724 t n) :=
          w570236.w440928 w438451 hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (w570236.w468724 t (n + 1)) :=
          w570236.w440928 w438451 hT' t (n + 1) hn
        have : AlgebraicGeometry.IsNoetherian (t.v482225 (n + 1)) :=
          w570236.w052950 w438451 hT' t (n + 1) hn
        have w581126 : AlgebraicGeometry.Smooth
            ((t.center n).subschemeι ≫ w570236.w468724 t n) := by
          rw [w570236.w636240]
          exact t.w402044 n hn'
        have w851360 : w537593 (w570236.w468724 t n) (t.center n) (t.boundary n) := by
          rw [w570236.w636240]
          exact t.w164846 n hn'
        have hcos : w185976 (t.ideal n) (T.mult * s)
            = w185976 (w570236.w082377 t N s n) s ∩
              w185976 (w570236.w509121 t T.ideal T.mult n) T.mult := by
          rw [ih1]
          exact w983249 T.base (w570236.w468724 t n) _ _ hm hs
        have w155338 : ∀ x ∈ (t.center n).support,
            w900427 (w570236.w082377 t N s n) x = (s : ℕ∞) := by
          intro x hx
          have hx1 := t.w425098 n hn' hx
          rw [hcos] at hx1
          exact le_antisymm (ih3 x hx1.2) ((w995370 _ _ _).1 hx1.1)
        have w323015 : (↑(t.center n).support : Set ↥(t.v482225 n))
            ⊆ w185976 (w570236.w509121 t T.ideal T.mult n) T.mult := by
          intro x hx
          have hx1 := t.w425098 n hn' hx
          rw [hcos] at hx1
          exact hx1.2
        have w704251 : w570236.w509121 t T.ideal T.mult n ≤ t.center n ^ T.mult :=
          w545916 (w570236.w468724 t n) (t.center n) _ (t.boundary n)
            w851360 T.mult w323015
        have w010422 : w570236.w082377 t N s n ≤ t.center n ^ s := by
          refine w545916 (w570236.w468724 t n) (t.center n) _
            (t.boundary n) w851360 s ?_
          intro x hx
          exact (w995370 _ _ _).2 (le_of_eq (w155338 x hx).symm)
        have w056025 : ∃ B : (t.v482225 (n + 1)).IdealSheafData, t.w504989 n ^ T.mult * B
            = (w570236.w509121 t T.ideal T.mult n).comap (t.w058096 n) := by
          refine (w098878.pow T.mult).w601936 ?_
          rw [← w647923]
          exact w658949 (t.w058096 n) w704251
        have w282496 : ∃ B : (t.v482225 (n + 1)).IdealSheafData, t.w504989 n ^ s * B
            = (w570236.w082377 t N s n).comap (t.w058096 n) := by
          refine (w098878.pow s).w601936 ?_
          rw [← w647923]
          exact w658949 (t.w058096 n) w010422
        have w443020 : t.w504989 n ^ T.mult *
            w570236.w509121 t T.ideal T.mult (n + 1)
            = (w570236.w509121 t T.ideal T.mult n).comap (t.w058096 n) := by
          rw [w570236.w585524]
          exact w925659 _ _ _ w056025
        have w562926 : t.w504989 n ^ s * w570236.w082377 t N s (n + 1)
            = (w570236.w082377 t N s n).comap (t.w058096 n) := by
          rw [w570236.w341624]
          exact w925659 _ _ _ w282496
        have w353543 : w642662 (t.w058096 n) (t.center n) ^ T.mult *
            w570236.w509121 t T.ideal T.mult (n + 1)
            = (w570236.w509121 t T.ideal T.mult n).comap (t.w058096 n) := by
          rw [w647923]
          exact w443020
        have w394130 : w642662 (t.w058096 n) (t.center n) ^ s *
            w570236.w082377 t N s (n + 1)
            = (w570236.w082377 t N s n).comap (t.w058096 n) := by
          rw [w647923]
          exact w562926
        have w966361 : ∃ w189078 : (t.v482225 (n + 1)).IdealSheafData,
            w642662 (t.w058096 n) (t.center n) ^ T.mult * w189078
              = (w570236.w550706 t M T.mult s n).comap (t.w058096 n) *
                w642662 (t.w058096 n) (t.center n) ^ s :=
          w100982 hG _ w536135 (t.center n) w581126 w851360 _
            (t.w058096 n) hbl _ _ _ T.mult s ih2 w323015 w155338 _ w353543 _ w394130
        have w504329 : t.w504989 n ^ T.mult * w570236.w550706 t M T.mult s (n + 1)
            = (w570236.w550706 t M T.mult s n).comap (t.w058096 n) *
              t.w504989 n ^ s := by
          rw [w570236.w774550]
          refine w925659 _ _ _ ?_
          obtain ⟨w189078, w190810⟩ := w966361
          refine ⟨w189078, ?_⟩
          rw [← w647923]
          exact w190810
        have w710310 : w642662 (t.w058096 n) (t.center n) ^ T.mult *
            w570236.w550706 t M T.mult s (n + 1)
            = (w570236.w550706 t M T.mult s n).comap (t.w058096 n) *
              w642662 (t.w058096 n) (t.center n) ^ s := by
          rw [w647923]
          exact w504329
        refine ⟨?_, ?_, ?_⟩
        · have w769747 : t.w504989 n ^ (T.mult * s) * t.ideal (n + 1)
              = (t.ideal n).comap (t.w058096 n) := by
            rw [← w647923]
            exact t.w723795 n hn'
          have w651705 : t.w504989 n ^ (T.mult * s) * t.ideal (n + 1)
              = t.w504989 n ^ (T.mult * s) *
                (w570236.w082377 t N s (n + 1) ^ T.mult ⊔
                  w570236.w509121 t T.ideal T.mult (n + 1) ^ s) := by
            rw [w769747, ih1, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.w074049,
              Scheme.IdealSheafData.w074049, ← w562926, ← w443020, mul_pow, mul_pow, ← pow_mul,
              ← pow_mul, Scheme.IdealSheafData.mul_inf, Nat.mul_comm s T.mult]
          exact (w098878.pow (T.mult * s)).w345241 w651705
        · rw [t.w014886 n hn']
          exact w794920 hG _ w536135 (t.center n) w581126 w851360 _
            (t.w058096 n) hbl _ _ _ T.mult s ih2 w323015 w155338 _ w353543 _ w394130 _ w710310
        · intro x hx
          by_cases hxE : x ∈ (w642662 (t.w058096 n) (t.center n)).support
          · exact hG.w778748 _ w536135 (t.center n) w581126 w851360 _
              (t.w058096 n) hbl _ s w155338 _ w394130 x hxE
          · have hcs : w185976 (w570236.w509121 t T.ideal T.mult (n + 1)) T.mult
                ⊆ ⇑(t.w058096 n) ⁻¹'
                  w185976 (w570236.w509121 t T.ideal T.mult n) T.mult :=
              w440781 w969259 _ w536135 (t.center n) _ (t.w058096 n)
                hbl _ T.mult w323015 _ w353543 T.mult le_rfl
            have hxP : (t.w058096 n) x ∈
                w185976 (w570236.w509121 t T.ideal T.mult n) T.mult := hcs hx
            have w367925 := ih3 _ hxP
            have hoff := hG.w657666.w696851 _ w536135 _
              (t.w058096 n) (t.center n) hbl x hxE (w570236.w082377 t N s n)
            have w325487 : w900427 ((w570236.w082377 t N s n).comap (t.w058096 n)) x
                = w900427 (w570236.w082377 t N s n) ((t.w058096 n) x) := hoff
            have hx0 : w900427 (t.w504989 n) x = 0 := by
              rw [← w647923]
              exact (w392610 _ _).2 hxE
            have w060296 :
                w900427 ((w570236.w082377 t N s n).comap (t.w058096 n)) x
                  = w900427 (w570236.w082377 t N s (n + 1)) x := by
              rw [← w562926, w539693 T.base (w570236.w468724 t (n + 1)),
                w839362 T.base (w570236.w468724 t (n + 1)), hx0, mul_zero, zero_add]
            rw [← w060296, w325487]
            exact w367925
  exact key i hi

theorem w799843 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    {M N : T.scheme.IdealSheafData} (hsplit : w879862 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (w472461 : ∀ x ∈ w185976 T.ideal T.mult, w900427 N x ≤ (s : ℕ∞))
    (t : w570236 T.w011900 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i < t.length) :
    (∀ x ∈ (t.center i).support,
        w900427 (w570236.w082377 t N s i) x = (s : ℕ∞)) ∧
      (↑(t.center i).support : Set ↥(t.v482225 i)) ⊆
        w185976 (w570236.w509121 t T.ideal T.mult i) T.mult ∧
      (∃ A : (t.v482225 (i + 1)).IdealSheafData,
        t.w504989 i ^ T.mult * A =
          (w570236.w509121 t T.ideal T.mult i).comap (t.w058096 i)) ∧
      (∃ B : (t.v482225 (i + 1)).IdealSheafData,
        t.w504989 i ^ s * B =
          (w570236.w082377 t N s i).comap (t.w058096 i)) ∧
      (∃ C : (t.v482225 (i + 1)).IdealSheafData,
        t.w504989 i ^ T.mult * C =
          (w570236.w550706 t M T.mult s i).comap (t.w058096 i) *
            t.w504989 i ^ s) := by
  classical
  have w438451 : w949953.{u} := w653086
  have w665134 : (T.w927469 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).v225906 :=
    (w843783 hT hs w472461).1
  have w523915 : ((T.w927469 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).v538031 t i).v225906 :=
    w933046.v225906.v538031 w438451 w665134 t i (le_of_lt hi)
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.w468724 i) :=
    w570236.w440928 w438451 w665134 t i (le_of_lt hi)
  have w298583 : AlgebraicGeometry.IsNoetherian (t.v482225 (i + 1)) :=
    w570236.w052950 w438451 w665134 t (i + 1) hi
  obtain ⟨w100970, w093069, w477652⟩ :=
    w499247 hG hT hsplit hs w472461 t i (le_of_lt hi)
  have w647923 : t.w504989 i = w642662 (t.w058096 i) (t.center i) := by
    rw [w570236.w354559, w319826]
  have hbl : w718279 (t.w058096 i) (t.center i) := t.w836267 i hi
  have w893843 : w537593 (t.w468724 i) (t.center i) (t.boundary i) := by
    rw [w570236.w636240]
    exact t.w164846 i hi
  have w387345 : AlgebraicGeometry.Smooth ((t.center i).subschemeι ≫ t.w468724 i) := by
    rw [w570236.w636240]
    exact t.w402044 i hi
  have key : ∀ x ∈ (t.center i).support,
      w900427 (w570236.w082377 t N s i) x = (s : ℕ∞) ∧
        (T.mult : ℕ∞) ≤ w900427 (w570236.w509121 t T.ideal T.mult i) x := by
    intro x hx
    have hx0 : ((T.mult * s : ℕ) : ℕ∞) ≤ w900427 (t.ideal i) x :=
      (w995370 _ _ _).1 (t.w425098 i hi hx)
    rw [w100970, w616583 T.base (t.w468724 i) _ _ _ _ x, le_min_iff,
      Nat.cast_mul] at hx0
    obtain ⟨h1, h2⟩ := hx0
    have w860464 : (s : ℕ∞) ≤ w900427 (w570236.w082377 t N s i) x :=
      (w636773 hT.one_le_mult s _).1 h1
    have h2' : (T.mult : ℕ∞) ≤ w900427 (w570236.w509121 t T.ideal T.mult i) x := by
      refine (w636773 hs T.mult _).1 ?_
      rwa [mul_comm ((s : ℕ∞)) ((T.mult : ℕ∞))]
    exact ⟨le_antisymm (w477652 x ((w995370 _ _ _).2 h2')) w860464, h2'⟩
  have w323015 : (↑(t.center i).support : Set ↥(t.v482225 i)) ⊆
      w185976 (w570236.w509121 t T.ideal T.mult i) T.mult := by
    intro x hx
    exact (w995370 _ _ _).2 (key x hx).2
  have w155338 : (↑(t.center i).support : Set ↥(t.v482225 i)) ⊆
      w185976 (w570236.w082377 t N s i) s := by
    intro x hx
    exact (w995370 _ _ _).2 (le_of_eq (key x hx).1.symm)
  have w704251 : w570236.w509121 t T.ideal T.mult i ≤ t.center i ^ T.mult :=
    w545916 (t.w468724 i) (t.center i)
      (w570236.w509121 t T.ideal T.mult i) (t.boundary i) w893843 T.mult w323015
  have w010422 : w570236.w082377 t N s i ≤ t.center i ^ s :=
    w545916 (t.w468724 i) (t.center i)
      (w570236.w082377 t N s i) (t.boundary i) w893843 s w155338
  obtain ⟨B', hB', -⟩ := w374717 (t.w058096 i) (t.center i)
    (w570236.w509121 t T.ideal T.mult i) T.mult hbl w704251
  obtain ⟨A', hA', -⟩ := w374717 (t.w058096 i) (t.center i)
    (w570236.w082377 t N s i) s hbl w010422
  obtain ⟨C', hC'⟩ := w100982 hG _ w523915
    (t.center i) w387345 w893843 (t.v482225 (i + 1)) (t.w058096 i) hbl
    (w570236.w509121 t T.ideal T.mult i)
    (w570236.w550706 t M T.mult s i)
    (w570236.w082377 t N s i) T.mult s w093069 w323015
    (fun x hx => (key x hx).1) B' hB' A' hA'
  refine ⟨fun x hx => (key x hx).1, w323015, ⟨B', ?_⟩, ⟨A', ?_⟩, ⟨C', ?_⟩⟩
  · rw [w647923]
    exact hB'
  · rw [w647923]
    exact hA'
  · rw [w647923]
    exact hC'

private theorem w310916 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : w570236 p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    w570236.w509121 s I m i
      = ((w519411.w673309 s).tow389887).w152738 I m i := by
  induction i with
  | zero =>
      exact (w389887.w987355 ((w519411.w673309 s).tow389887) I m).symm
  | succ n ih =>
      have h2 := w389887.w865336 ((w519411.w673309 s).tow389887) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun w781392 : (s.v482225 n).IdealSheafData =>
          v224228 (w781392.comap (s.w058096 n)) (s.w504989 n) m) ih

private theorem w997419 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : w570236 p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    (w570236.w509121 s I m i).comap (s.w058096 i)
      = (((w519411.w673309 s).tow389887).w152738 I m i).comap
          (((w519411.w673309 s).tow389887).map i) :=
  congrArg (fun w781392 : (s.v482225 i).IdealSheafData => w781392.comap (s.w058096 i))
    (w310916 s I m i)

theorem w907025 (hG : w649854.{u}) {T : w933046.{u}}
    (hT : T.v225906) {M N : T.scheme.IdealSheafData}
    (hsplit : w879862 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (w472461 : ∀ x ∈ w185976 T.ideal T.mult, w900427 N x ≤ (s : ℕ∞))
    (t : w570236 T.w011900 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary) :
    (w519411.w673309 t).tow389887.w817765 T.w011900 T.ideal T.mult
      T.boundary := by
  have w547274 := (w519411.w673309 t).w832926
  refine ⟨?_, ?_, w547274.w402044, w547274.w164846⟩
  · intro i hi
    have hi' : i < t.length := hi
    obtain ⟨A, hA⟩ := (w799843 hG hT hsplit hs w472461 t i hi').2.2.1
    exact ⟨A, hA.trans (w997419 t T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < t.length := hi
    have hsub := (w799843 hG hT hsplit hs w472461 t i hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ w900427 (w570236.w509121 t T.ideal T.mult i) x :=
      (w995370 _ _ _).1 (hsub hx)
    have he : w900427 (w570236.w509121 t T.ideal T.mult i) x
        = w900427 (((w519411.w673309 t).tow389887).w152738 T.ideal T.mult i) x :=
      congrArg (fun w781392 : (t.v482225 i).IdealSheafData => w900427 w781392 x)
        (w310916 t T.ideal T.mult i)
    exact (w995370 _ _ _).2 (he ▸ h1)

theorem w121508 (hG : w649854.{u}) {T : w933046.{u}}
    (hT : T.v225906) {M N : T.scheme.IdealSheafData}
    (hsplit : w879862 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (w472461 : ∀ x ∈ w185976 T.ideal T.mult, w900427 N x ≤ (s : ℕ∞))
    (t : w570236 T.w011900 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hTop : (T.subst (t.v482225 t.length) (t.w468724 t.length)
      (w570236.w509121 t T.ideal T.mult t.length) (t.boundary t.length)).v225906) :
    w610157 (t.boundary t.length)
        (w570236.w509121 t T.ideal T.mult t.length) =
        w570236.w082377 t N s t.length ∧
      w626947 (t.boundary t.length)
        (w570236.w509121 t T.ideal T.mult t.length) =
        w570236.w550706 t M T.mult s t.length := by
  have w749051 := (w499247 hG hT hsplit hs w472461 t t.length le_rfl).2.1
  exact ⟨hG.w847870 _ hTop _ _ w749051, hG.w812301 _ hTop _ _ w749051⟩

theorem w554165 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    {M N : T.scheme.IdealSheafData} (hsplit : w879862 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (w472461 : ∀ x ∈ w185976 T.ideal T.mult, w900427 N x ≤ (s : ℕ∞))
    (t : w570236 T.w011900 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hempty : w185976 (t.ideal t.length) (T.mult * s) = ∅) :
    ∀ x ∈ w185976 (w570236.w509121 t T.ideal T.mult t.length) T.mult,
      w900427 (w570236.w082377 t N s t.length) x < (s : ℕ∞) := by
  classical
  have w438451 : w949953.{u} := w653086
  have w665134 : (T.w927469 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).v225906 :=
    (w843783 hT hs w472461).1
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.w468724 t.length) :=
    w570236.w440928 w438451 w665134 t t.length le_rfl
  obtain ⟨w547959, -, -⟩ := w499247 hG hT hsplit hs w472461 t t.length le_rfl
  rw [w547959] at hempty
  exact (w518353 T.base (t.w468724 t.length)
      (w570236.w082377 t N s t.length)
      (w570236.w509121 t T.ideal T.mult t.length) hT.one_le_mult hs).1 hempty

end w100650

end w947660

end
