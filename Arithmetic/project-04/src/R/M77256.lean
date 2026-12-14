import Mathlib
import R.M25534
import R.M09965
import R.M97060
import R.M42499
import R.M90830
import R.M29553
import R.M20108
import R.M55916
import R.M62299
import R.M66133
import R.M94147
import R.M04777
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

variable {X : Scheme.{u}}

theorem w676565 [IsLocallyNoetherian X]
    (M : X.IdealSheafData) (η : X) (a : ℕ)
    (hM : w787969 M η = IsLocalRing.maximalIdeal ↥(X.presheaf.stalk η) ^ a)
    (hfin : w900427 M η ≠ ⊤) :
    w900427 M η = (a : ℕ∞) := by
  have w482465 : IsNoetherianRing (X.presheaf.stalk η) := inferInstance
  have hbot : w787969 M η ≠ ⊥ := fun h => hfin ((w521715 M η).mpr h)
  have hle : (a : ℕ∞) ≤ w900427 M η := (w159193 M η a).mpr (le_of_eq hM)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have w856630 : w900427 M η = (n : ℕ∞) := hn.symm
  have han : a ≤ n := by
    rw [w856630] at hle
    exact_mod_cast hle
  have hna : n ≤ a := by
    by_contra hc
    push Not at hc
    have hc' : a + 1 ≤ n := by omega
    have h1 : ((a + 1 : ℕ) : ℕ∞) ≤ w900427 M η := by
      rw [w856630]
      exact_mod_cast hc'
    have h2 : w787969 M η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) :=
      (w159193 M η (a + 1)).mp h1
    have hps : IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        = IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) := by
      rw [Ideal.smul_eq_mul, pow_succ, mul_comm]
    have w387345 : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
          (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) := by
      rw [hps, ← hM]
      exact h2
    have hz : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        (IsNoetherian.noetherian _) w387345
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    exact hbot (by rw [hM, hz])
  rw [w856630]
  exact_mod_cast le_antisymm hna han

def w969998 (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) : Prop :=
  w360251 M U =
    ((List.finRange E.length).map (fun j => w360251 (E.get j) U ^ a j)).prod

theorem w621755 (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) :
    w969998 E M U a ↔
      w360251 M U =
        ((List.finRange E.length).map (fun j => w360251 (E.get j) U ^ a j)).prod :=
  Iff.rfl

private theorem w307254 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List (Ideal R)) :
    Ideal.map f L.prod = (L.map (fun I => Ideal.map f I)).prod :=
  map_list_prod (Ideal.mapHom f) L

private theorem w535814 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (hgf : ∀ z, g (f z) = z) {A B : Ideal R}
    (hAB : Ideal.map f A = Ideal.map f B) : A = B := by
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have hA : Ideal.map g (Ideal.map f A) = A := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  have hB : Ideal.map g (Ideal.map f B) = B := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  rw [← hA, ← hB, hAB]

private theorem w529949 {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (z : A) : g.hom (f.hom z) = k.hom z := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

private theorem w230478 {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f]
    (z : A) : (inv f).hom (f.hom z) = z := by
  rw [w529949 f (inv f) (𝟙 A) (IsIso.hom_inv_id f) z, CommRingCat.hom_id]
  rfl

theorem w990361 (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (U : X.Opens) (a : Fin E.length → ℕ) (h : w969998 E M U a) (x : X) (hx : x ∈ U) :
    w787969 M x =
      ((List.finRange E.length).map (fun j => w787969 (E.get j) x ^ a j)).prod := by
  have h' : w360251 M U
      = ((List.finRange E.length).map (fun j => w360251 (E.get j) U ^ a j)).prod := h
  have hxr : x ∈ Set.range (⇑U.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, hy⟩ := hxr
  subst hy
  have hgf : ∀ z, (inv (U.ι.stalkMap y)).hom ((U.ι.stalkMap y).hom z) = z :=
    fun z => w230478 (U.ι.stalkMap y) z
  refine w535814 (U.ι.stalkMap y).hom (inv (U.ι.stalkMap y)).hom hgf ?_
  have hL : ((List.finRange E.length).map
        (fun j => w787969 (E.get j) (U.ι.base y) ^ a j)).map
        (fun I => Ideal.map (U.ι.stalkMap y).hom I)
      = ((List.finRange E.length).map (fun j => w360251 (E.get j) U ^ a j)).map
        (fun I => w787969 I y) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro j _
    show Ideal.map (U.ι.stalkMap y).hom (w787969 (E.get j) (U.ι.base y) ^ a j)
        = w787969 (w360251 (E.get j) U ^ a j) y
    rw [w519673, w830706, w653483, Ideal.map_pow]
  rw [w307254, hL, ← w745693, ← h', w830706,
    w653483]

theorem w706807 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (w800076 : w059955 p E) {I M N : X.IdealSheafData}
    (_hI : w378854 I) (hsplit : w879862 E I M N)
    {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X} (hC : w504665 D C) :
    w900427 M hC.isIrreducible.genericPoint = w900427 I hC.isIrreducible.genericPoint := by
  have w098429 : ∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C := by
    intro C' h1 h2 h3
    have he := hC.maximal C' h1 h3 h2
    intro y hy
    rw [he] at hy
    exact hy
  have w415848 : ¬ C ⊆ (N.support : Set X) :=
    hsplit.w716046 D hD C hC.isIrreducible hC.w291311 w098429
  have w101105 : hC.isIrreducible.genericPoint ∉ N.support := by
    intro h
    refine w415848 ?_
    rw [← hC.v742615]
    exact (N.support.2).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
  have h0 : w900427 N hC.isIrreducible.genericPoint = 0 :=
    (w392610 N hC.isIrreducible.genericPoint).mpr w101105
  rw [hsplit.eq_mul, w539693 k p M N hC.isIrreducible.genericPoint, h0, add_zero]

theorem w816725 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (w800076 : w059955 p E) {I M N : X.IdealSheafData}
    (hI : w378854 I) (hsplit : w879862 E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : w969998 E M U a)
    (l : Fin E.length) {C' : Set X} (hC' : w504665 (E.get l) C')
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C') :
    a l ≤ w039802 I hC'.isIrreducible := by
  have w551736 : x ∈ closure ({hC'.isIrreducible.genericPoint} : Set X) := by
    rw [hC'.v742615]
    exact hxC
  have w250953 : hC'.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, w453528, hz⟩ := mem_closure_iff.mp w551736 (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact w453528
  have w728137 : w787969 M hC'.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun j => w787969 (E.get j) hC'.isIrreducible.genericPoint ^ a j)).prod :=
    w990361 E M U a ha hC'.isIrreducible.genericPoint w250953
  have hlen : (l : ℕ) <
      ((List.finRange E.length).map
        (fun j => w787969 (E.get j) hC'.isIrreducible.genericPoint ^ a j)).length := by
    simp
  have w515234 : ((List.finRange E.length).map
        (fun j => w787969 (E.get j) hC'.isIrreducible.genericPoint ^ a j))[(l : ℕ)]'hlen
      = w787969 (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    simp
  have h1 : w787969 M hC'.isIrreducible.genericPoint ≤
      w787969 (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    rw [w728137, ← w515234]
    exact Ideal.w724536 _ _ hlen
  have hle : w787969 (E.get l) hC'.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC'.isIrreducible.genericPoint) :=
    (w049242 (E.get l)
      hC'.isIrreducible.genericPoint).mp hC'.w774287
  have h2 : (a l : ℕ∞) ≤ w900427 M hC'.isIrreducible.genericPoint :=
    (w159193 M hC'.isIrreducible.genericPoint (a l)).mpr
      (h1.trans (Ideal.pow_right_mono hle (a l)))
  have hIM : I ≤ M := by
    rw [hsplit.eq_mul]
    refine (w199821 _ _).mpr (fun y => ?_)
    rw [w826513]
    exact Ideal.mul_le_inf.trans inf_le_left
  have h3 : w900427 M hC'.isIrreducible.genericPoint ≤
      w900427 I hC'.isIrreducible.genericPoint :=
    w599721 hIM hC'.isIrreducible.genericPoint
  have h4 : (a l : ℕ∞) ≤ (w039802 I hC'.isIrreducible : ℕ∞) := by
    rw [w000354 hC' hI]
    exact h2.trans h3
  exact_mod_cast h4

private theorem w877841 {R : Type*} [CommRing R] (L : List (Ideal R)) :
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  induction L with
  | nil =>
      intro i _ hi _ _
      simp at hi
  | cons A L ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j' =>
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_zero, List.getElem_cons_succ]
              exact Ideal.mul_mono le_rfl (Ideal.w724536 L j' hj')
      | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
              have hi' : i' < L.length := by simpa using hi
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_succ]
              exact le_trans (le_trans Ideal.mul_le_inf inf_le_right)
                (ih i' j' hi' hj' (by omega))

private theorem w125885 {R : Type*} [CommRing R] (L : List (Ideal R))
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact w877841 L i j hi hj h
  · rw [mul_comm]
    exact w877841 L j i hj hi h

private theorem w441405 {R : Type*} [CommRing R] (m : Ideal R)
    (L : List (Ideal R)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j)
    (b c : ℕ) (w521748 : (L[i]'hi) ≤ m ^ b) (hcj : (L[j]'hj) ≤ m ^ c) :
    L.prod ≤ m ^ (b + c) := by
  refine le_trans (w125885 L i j hi hj hij) ?_
  rw [pow_add]
  exact Ideal.mul_mono w521748 hcj

theorem w205720 {k : Type u} [Field k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : w059955 p E) {I : X.IdealSheafData}
    (hI : w378854 I) {D D' : X.IdealSheafData} (hD : D ∈ E) (hD' : D' ∈ E)
    (w713276 : D ≠ D') {C C' : Set X} (hC : w504665 D C)
    (hC' : w504665 D' C') (hmem : hC.isIrreducible.genericPoint ∈ C') :
    w039802 I hC'.isIrreducible = 0 := by
  have w622890 : w444916 p D := w262264 p E hE D hD
  have w532038 : w444916 p D' := w262264 p E hE D' hD'
  have w701051 : w787969 (w715207 I D) hC.isIrreducible.genericPoint =
      w787969 D hC.isIrreducible.genericPoint ^ w039802 I hC.isIrreducible :=
    w064679 p I w622890 hC hC.w972705
  have w355740 : w787969 (w715207 I D') hC.isIrreducible.genericPoint =
      w787969 D' hC.isIrreducible.genericPoint ^ w039802 I hC'.isIrreducible :=
    w064679 p I w532038 hC' hmem
  have w348618 : w787969 D hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (w049242 D hC.isIrreducible.genericPoint).mp
      hC.w774287
  have w935196 : w787969 D' hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (w049242 D' hC.isIrreducible.genericPoint).mp
      (hC'.w291311 hmem)
  have w619306 : w787969 (w715207 I D) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        w039802 I hC.isIrreducible := by
    rw [w701051]
    exact Ideal.pow_right_mono w348618 _
  have w932299 : w787969 (w715207 I D') hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        w039802 I hC'.isIrreducible := by
    rw [w355740]
    exact Ideal.pow_right_mono w935196 _
  obtain ⟨i, hi, w952469⟩ := List.mem_iff_getElem.mp hD
  obtain ⟨j, hj, w074646⟩ := List.mem_iff_getElem.mp hD'
  have hij : i ≠ j := by
    intro h
    apply w713276
    subst h
    exact w952469.symm.trans w074646
  have w230623 : i < (E.map (fun w387423 => w787969 (w715207 I w387423)
      hC.isIrreducible.genericPoint)).length := by simpa using hi
  have w992553 : j < (E.map (fun w387423 => w787969 (w715207 I w387423)
      hC.isIrreducible.genericPoint)).length := by simpa using hj
  have hgi : (E.map (fun w387423 => w787969 (w715207 I w387423)
      hC.isIrreducible.genericPoint))[i]'w230623 =
      w787969 (w715207 I D) hC.isIrreducible.genericPoint := by
    simp [w952469]
  have w163131 : (E.map (fun w387423 => w787969 (w715207 I w387423)
      hC.isIrreducible.genericPoint))[j]'w992553 =
      w787969 (w715207 I D') hC.isIrreducible.genericPoint := by
    simp [w074646]
  have w704251 : w787969 (w425710 E I) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        (w039802 I hC.isIrreducible + w039802 I hC'.isIrreducible) := by
    rw [w190834 E I hC.isIrreducible.genericPoint]
    refine w441405 _ _ i j w230623 w992553 hij _ _ ?_ ?_
    · rw [hgi]
      exact w619306
    · rw [w163131]
      exact w932299
  have w472461 : ((w039802 I hC.isIrreducible +
        w039802 I hC'.isIrreducible : ℕ) : ℕ∞) ≤
      w900427 (w425710 E I) hC.isIrreducible.genericPoint :=
    (w159193 (w425710 E I) hC.isIrreducible.genericPoint
      (w039802 I hC.isIrreducible + w039802 I hC'.isIrreducible)).mpr w704251
  rw [w531425 p E I hE hI hD hC] at w472461
  have w083233 : w039802 I hC.isIrreducible + w039802 I hC'.isIrreducible ≤
      w039802 I hC.isIrreducible := by exact_mod_cast w472461
  omega

private theorem w134664 {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → Ideal R) (j : Fin n) (h : ∀ l : Fin n, l ≠ j → f l = ⊤) :
    ((List.finRange n).map f).prod = f j := by
  rw [← Fin.prod_univ_def]
  refine Finset.prod_eq_single j (fun l _ hl => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
  rw [h l hl, Ideal.one_eq_top]

theorem w694864 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : w059955 p E) {I M N : X.IdealSheafData}
    (hI : w378854 I) (hsplit : w879862 E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : w969998 E M U a)
    (j : Fin E.length) {C : Set X} (hC : w504665 (E.get j) C)
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C) :
    a j = w039802 I hC.isIrreducible := by
  have hD : E.get j ∈ E := by simp
  have w551736 : x ∈ closure ({hC.isIrreducible.genericPoint} : Set X) := by
    rw [hC.v742615]
    exact hxC
  have w250953 : hC.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, w453528, hz⟩ := mem_closure_iff.mp w551736 (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact w453528
  have w564544 : hC.isIrreducible.genericPoint ∈ C := hC.w972705
  have w947830 : w444916 p (E.get j) :=
    w262264 p E hE (E.get j) hD
  have w848892 : w787969 (E.get j) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (w049242 (E.get j)
      hC.isIrreducible.genericPoint).mp hC.w774287
  have w540401 : w787969 (w715207 I (E.get j)) hC.isIrreducible.genericPoint =
      w787969 (E.get j) hC.isIrreducible.genericPoint ^
        w039802 I hC.isIrreducible :=
    w064679 p I w947830 hC w564544
  have hbj : w787969 (w715207 I (E.get j)) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        w039802 I hC.isIrreducible := by
    rw [w540401]
    exact Ideal.pow_right_mono w848892 _
  have w298169 : w787969 (w425710 E I) hC.isIrreducible.genericPoint =
      (E.map (fun D => w787969 (w715207 I D) hC.isIrreducible.genericPoint)).prod :=
    w190834 E I hC.isIrreducible.genericPoint
  have w966223 : w900427 (w425710 E I) hC.isIrreducible.genericPoint =
      (w039802 I hC.isIrreducible : ℕ∞) :=
    w531425 p E I hE hI hD hC
  have w579418 : ∀ l : Fin E.length, l ≠ j →
      w787969 (E.get l) hC.isIrreducible.genericPoint ^ a l = ⊤ := by
    intro l hlj
    by_cases hs : hC.isIrreducible.genericPoint ∈ ((E.get l).support : Set X)
    · have w789970 : a l = 0 := by
        obtain ⟨C', hC', w744764⟩ :=
          w227329 (E.get l) hC.isIrreducible.genericPoint hs
        have w785565 : E.get l ∈ E := by simp
        have w255079 : w444916 p (E.get l) :=
          w262264 p E hE (E.get l) w785565
        have hle : a l ≤ w039802 I hC'.isIrreducible :=
          w816725 p E hE hI hsplit U a ha l hC'
            hC.isIrreducible.genericPoint w250953 w744764
        have w078702 : w787969 (w715207 I (E.get l)) hC.isIrreducible.genericPoint =
            w787969 (E.get l) hC.isIrreducible.genericPoint ^
              w039802 I hC'.isIrreducible :=
          w064679 p I w255079 hC' w744764
        have w021809 : w787969 (E.get l) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
          (w049242 (E.get l)
            hC.isIrreducible.genericPoint).mp hs
        have hbl : w787969 (w715207 I (E.get l)) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^ a l := by
          rw [w078702]
          exact le_trans (Ideal.pow_right_mono w021809 _) (Ideal.pow_le_pow_right hle)
        have w992553 : (j : ℕ) <
            (E.map (fun D => w787969 (w715207 I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have w277459 : (l : ℕ) <
            (E.map (fun D => w787969 (w715207 I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have w717114 : (j : ℕ) ≠ (l : ℕ) := by
          intro w573381
          apply hlj
          ext
          exact w573381.symm
        have w163131 : (E.map (fun D => w787969 (w715207 I D)
            hC.isIrreducible.genericPoint))[(j : ℕ)]'w992553 =
            w787969 (w715207 I (E.get j)) hC.isIrreducible.genericPoint := by
          simp
        have hgl : (E.map (fun D => w787969 (w715207 I D)
            hC.isIrreducible.genericPoint))[(l : ℕ)]'w277459 =
            w787969 (w715207 I (E.get l)) hC.isIrreducible.genericPoint := by
          simp
        have w704251 : w787969 (w425710 E I) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
              (w039802 I hC.isIrreducible + a l) := by
          rw [w298169]
          refine w441405 _ _ (j : ℕ) (l : ℕ) w992553 w277459 w717114 _ _ ?_ ?_
          · rw [w163131]
            exact hbj
          · rw [hgl]
            exact hbl
        have w472461 : ((w039802 I hC.isIrreducible + a l : ℕ) : ℕ∞) ≤
            w900427 (w425710 E I) hC.isIrreducible.genericPoint :=
          (w159193 (w425710 E I) hC.isIrreducible.genericPoint
            (w039802 I hC.isIrreducible + a l)).mpr w704251
        rw [w966223] at w472461
        have w083233 : w039802 I hC.isIrreducible + a l ≤
            w039802 I hC.isIrreducible := by exact_mod_cast w472461
        omega
      rw [w789970, pow_zero, Ideal.one_eq_top]
    · have hstop : w787969 (E.get l) hC.isIrreducible.genericPoint = ⊤ := by
        by_contra hcon
        exact hs ((w784718 (E.get l)
          hC.isIrreducible.genericPoint).mpr hcon)
      rw [hstop, ← Ideal.one_eq_top, one_pow]
  have w728137 : w787969 M hC.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun i => w787969 (E.get i) hC.isIrreducible.genericPoint ^ a i)).prod :=
    w990361 E M U a ha hC.isIrreducible.genericPoint w250953
  have w270849 : w787969 M hC.isIrreducible.genericPoint =
      w787969 (E.get j) hC.isIrreducible.genericPoint ^ a j := by
    rw [w728137]
    exact w134664
      (fun i => w787969 (E.get i) hC.isIrreducible.genericPoint ^ a i) j w579418
  have w495882 : w787969 (E.get j) hC.isIrreducible.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    w013581 p (E.get j) w947830 hC.isIrreducible
      hC.w291311 hC.maximal
  have hMI : w900427 M hC.isIrreducible.genericPoint =
      w900427 I hC.isIrreducible.genericPoint :=
    w706807 p E hE hI hsplit hD hC
  have hfin : w900427 M hC.isIrreducible.genericPoint ≠ ⊤ := by
    rw [hMI]
    exact w321850 I hI hC.isIrreducible.genericPoint
  have w563361 : w900427 M hC.isIrreducible.genericPoint = (a j : ℕ∞) :=
    w676565 M hC.isIrreducible.genericPoint (a j)
      (by rw [w270849, w495882]) hfin
  have w734129 : (w039802 I hC.isIrreducible : ℕ∞) =
      w900427 I hC.isIrreducible.genericPoint := w000354 hC hI
  have w471838 : ((a j : ℕ) : ℕ∞) = ((w039802 I hC.isIrreducible : ℕ) : ℕ∞) := by
    rw [← w563361, hMI, ← w734129]
  exact_mod_cast w471838

private theorem w762194 {α : Type*} {β : Type*} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun j => g (l.get j)) = l.map g := by
  refine List.ext_getElem (by simp) ?_
  intro n h1 h2
  simp

theorem w507650 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : w059955 p E) {I M N : X.IdealSheafData}
    (hI : w378854 I) (hsplit : w879862 E I M N) (x : X) :
    w787969 M x = w787969 (w425710 E I) x := by
  obtain ⟨U, hxU, a, haU⟩ := hsplit.monomial x
  have w295639 : w969998 E M U a := by
    show M.comap U.ι
        = ((List.finRange E.length).map (fun j => (E.get j).comap U.ι ^ a j)).prod
    rw [haU, Fin.prod_univ_def]
  have w424931 : ∀ j : Fin E.length,
      w787969 (E.get j) x ^ a j = w787969 (w715207 I (E.get j)) x := by
    intro j
    have hmem : E.get j ∈ E := by simp
    by_cases hx : x ∈ ((E.get j).support : Set X)
    · obtain ⟨C, hC, hxC⟩ := w227329 (E.get j) x hx
      have hloc : w444916 p (E.get j) :=
        w262264 p E hE (E.get j) hmem
      rw [w064679 p I hloc hC hxC,
        w694864 p E hE hI hsplit U a w295639 j hC x hxU hxC]
    · have h1 : w787969 (E.get j) x = ⊤ := by
        by_contra w713276
        exact hx ((w784718 (E.get j) x).mpr w713276)
      rw [w089911 I (E.get j) hx, h1,
        ← Ideal.one_eq_top, one_pow]
  have hlist : (List.finRange E.length).map (fun j => w787969 (E.get j) x ^ a j)
      = E.map (fun D => w787969 (w715207 I D) x) := by
    rw [← w762194 E (fun D => w787969 (w715207 I D) x)]
    exact List.map_congr_left (fun j _ => w424931 j)
  rw [w990361 E M U a w295639 x hxU,
    w190834 E I x, hlist]

theorem w280060 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : w059955 p E) {I M N : X.IdealSheafData}
    (hI : w378854 I) (hsplit : w879862 E I M N) :
    M = w425710 E I := by
  have w180757 : ∀ x : X, w787969 M x = w787969 (w425710 E I) x :=
    fun x => w507650 p E hE hI hsplit x
  refine le_antisymm ?_ ?_
  · exact (w199821 M (w425710 E I)).mpr
      (fun x => le_of_eq (w180757 x))
  · exact (w199821 (w425710 E I) M).mpr
      (fun x => le_of_eq (w180757 x).symm)

theorem w264531 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : w059955 p E) {I M N : X.IdealSheafData}
    (hI : w378854 I) (hsplit : w879862 E I M N) :
    w700544 M := by
  have h : M = w425710 E I := w280060 p E hE hI hsplit
  rw [h]
  exact w003174 p E I hE

theorem w415175 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : w059955 p E) {I M N : X.IdealSheafData}
    (hI : w378854 I) (hsplit : w879862 E I M N) :
    N = w984795 E I := by
  have hM : M = w425710 E I := w280060 p E hE hI hsplit
  have hF : w700544 (w425710 E I) :=
    w003174 p E I hE
  have hIM : I ≤ w425710 E I := by
    rw [← hM, hsplit.eq_mul]
    refine (w199821 _ _).mpr (fun y => ?_)
    rw [w826513]
    exact Ideal.mul_le_inf.trans inf_le_left
  have hmul : w425710 E I * N
      = w425710 E I * w984795 E I := by
    rw [w778751, hF.w285657 hIM, ← hM]
    exact hsplit.eq_mul.symm
  exact hF.w345241 hmul

theorem w935008 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : w059955 p E) {I M N M' N' : X.IdealSheafData}
    (hI : w378854 I) (hsplit : w879862 E I M N)
    (w348997 : w879862 E I M' N') :
    M = M' ∧ N = N' :=
  ⟨(w280060 p E hE hI hsplit).trans
      (w280060 p E hE hI w348997).symm,
    (w415175 p E hE hI hsplit).trans
      (w415175 p E hE hI w348997).symm⟩

theorem w818022 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : w059955 p E) {I M N M' N' : X.IdealSheafData}
    (hI : w378854 I) (hsplit : w879862 E I M N)
    (w348997 : w879862 E I M' N') :
    ((M, N) : X.IdealSheafData × X.IdealSheafData) = (M', N') := by
  have hM : M = w425710 E I := w280060 p E hE hI hsplit
  have hM' : M' = w425710 E I := w280060 p E hE hI w348997
  have hN : N = w984795 E I := w415175 p E hE hI hsplit
  have hN' : N' = w984795 E I := w415175 p E hE hI w348997
  rw [hM, hM', hN, hN']

end w947660

end
