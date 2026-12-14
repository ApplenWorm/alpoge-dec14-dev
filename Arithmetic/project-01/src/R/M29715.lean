import Mathlib
import R.M94334
import R.M27521
import R.M25534
import R.M73586
import R.M43716
import R.M66304
import R.M77542
import R.M09965
import R.M83154
import R.M97060
import R.M29553
import R.M17658
import R.M91027
import R.M37445
import R.M24460
import R.M45907
import R.M42939
import R.M20838
import R.M65158
import R.M63390
import R.M81686
import R.M85715
import R.M87107
import R.M88987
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

noncomputable abbrev w292612 (T : w933046.{u}) : w933046.{u} :=
  @w933046.mk T.base T.instField
    (w686946 (w842287 T.ideal T.mult T.boundary))
    (w686946.proj (w842287 T.ideal T.mult T.boundary) ≫ T.w011900)
    (v224228 (T.ideal.comap (w686946.proj (w842287 T.ideal T.mult T.boundary)))
      ((w842287 T.ideal T.mult T.boundary).comap
        (w686946.proj (w842287 T.ideal T.mult T.boundary))) T.mult)
    T.mult
    (w442340 (w686946.proj (w842287 T.ideal T.mult T.boundary))
      (w842287 T.ideal T.mult T.boundary) T.boundary)

private theorem w415171 {Y : Scheme.{u}} :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      List.foldr (· * ·) (⊤ : Y.IdealSheafData) (List.ofFn F) = ∏ i, F i := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [List.ofFn_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

private theorem w634754 {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      (∏ i, F i).comap f = ∏ i, (F i).comap f := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.w918994, ih, Fin.prod_univ_succ]

private theorem w563596 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (W : X'.Opens)
    (a : Fin L.length → ℕ) (d : ℕ) :
    (∏ i : Fin (w442340 π Z L).length,
        (((w442340 π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      = (∏ i : Fin L.length, ((w138317 π Z (L.get i)).comap W.ι) ^ a i)
          * ((w642662 π Z).comap W.ι) ^ d := by
  classical
  have hlen : (w442340 π Z L).length = L.length + 1 := w011648 π Z L
  have hg1 : ∀ j : Fin L.length,
      (w442340 π Z L).get (Fin.cast hlen.symm (Fin.castSucc j))
        = w138317 π Z (L.get j) := by
    intro j
    simp [w442340, List.get_eq_getElem, j.isLt]
  have hg2 : (w442340 π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = w642662 π Z := by
    simp [w442340, List.get_eq_getElem]
  rw [Fintype.prod_equiv (finCongr hlen)
      (fun i : Fin (w442340 π Z L).length =>
        (((w442340 π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      (fun j : Fin (L.length + 1) =>
        (((w442340 π Z L).get (Fin.cast hlen.symm j)).comap W.ι) ^
          (if hj : (j : ℕ) < L.length then a ⟨j, hj⟩ else d))
      (fun i => by simp)]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j _
    rw [hg1 j]
    exact congrArg (fun t : ℕ => ((w138317 π Z (L.get j)).comap W.ι) ^ t) (dif_pos j.isLt)
  · rw [hg2, dif_neg (by simp : ¬ ((Fin.last L.length : Fin (L.length + 1)) : ℕ) < L.length)]

private theorem w400751 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (w289653 : w718279 π Z)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900))
    (w937731 : w537593 T.w011900 Z T.boundary)
    (w432782 : (↑Z.support : Set ↥T.scheme) ⊆ w185976 T.ideal T.mult)
    (w344470 : (↑Z.support : Set ↥T.scheme) = ⋃₀ w833911 T.ideal T.mult T.boundary)
    (J : X'.IdealSheafData)
    (w513829 : (Z.comap π) ^ T.mult * J = T.ideal.comap π)
    (x' : ↥X') (hx' : x' ∈ w185976 J T.mult) :
    w067216.w418672 (w442340 π Z T.boundary) J x' := by
  classical
  have w455686 : ∀ y : ↥T.scheme, y ∈ (Z.support.compl : T.scheme.Opens) ↔ y ∉ Z.support :=
    fun y => Iff.rfl
  have w100591 : π x' ∈ w185976 T.ideal T.mult := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · exact w432782 (by exact Scheme.IdealSheafData.w987728.1 hxe)
    · have h1 : (T.mult : ℕ∞) ≤ w900427 J x' := (w995370 _ _ _).1 hx'
      have h2 : w900427 J x' ≤ w900427 (T.ideal.comap π) x' := by
        have hmul := w926251 ((Z.comap π) ^ T.mult) J x'
        rw [w513829] at hmul
        exact le_trans le_add_self hmul
      have h3 : w900427 (T.ideal.comap π) x' = w900427 T.ideal (π x') := by
        refine w012606.w696851 T hT.valid _ π Z w289653 x' ?_ T.ideal
        rw [w319826]
        exact hxe
      exact (w995370 _ _ _).2 (by rw [← h3]; exact le_trans h1 h2)
  obtain ⟨U, w453528, a, w295639⟩ := hT.w901108 (π x') w100591
  have hbt : ∀ i : Fin T.boundary.length, ∃ (V : X'.Opens) (ε : ℕ),
      x' ∈ V ∧ (ε = 0 ∨ ε = 1) ∧
        (ε = 1 ↔ ∃ O : T.scheme.Opens, π x' ∈ O ∧
          (↑Z.support : Set ↥T.scheme) ∩ (↑O : Set ↥T.scheme) ⊆
            (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
        ((T.boundary.get i).comap π).comap V.ι =
          (w138317 π Z (T.boundary.get i)).comap V.ι *
            (w642662 π Z).comap V.ι ^ ε := by
    intro i
    exact w012606.w563350 T hT.valid Z w387345 w937731
      _ π w289653 (T.boundary.get i) (List.getElem_mem i.isLt) x'
  choose w385731 w160708 hxV w152796 w007310 w759769 using hbt
  set e := ∑ i : Fin T.boundary.length, w160708 i * a i with w768611
  have w049095 : T.mult ≤ e := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · have w023101 : π x' ∈ Z.support := Scheme.IdealSheafData.w987728.1 hxe
      obtain ⟨C, hC, hzC⟩ : ∃ C ∈ w833911 T.ideal T.mult T.boundary, π x' ∈ C := by
        have hmem : π x' ∈ ⋃₀ w833911 T.ideal T.mult T.boundary := by
          rw [← w344470]; exact w023101
        exact hmem
      have w190810 : C ∈ v932612 T.boundary (w488380 T.ideal T.mult T.boundary) :=
        w023270 _ _ _ hC
      have w472461 : w477513 T.ideal C
          = ((∑ j ∈ w488380 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
        w494606 w012606 hT w190810 hzC U w453528 a w295639
      have w357194 : w477513 T.ideal C = w265872 T.ideal T.mult T.boundary :=
        ((w226698 T.ideal T.mult T.boundary C).1 hC).2
      have hmax : (T.mult : ℕ∞) ≤ w265872 T.ideal T.mult T.boundary := by
        have w713276 : w814858 T.ideal T.mult T.boundary ≠ 0 := by
          intro h0
          have hemp : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme) :=
            w079985 w012606 hT h0
          have : π x' ∈ (∅ : Set ↥T.scheme) := by rw [← hemp]; exact w100591
          exact this.elim
        exact (w259122 w012606 hT w713276).2.2.1
      have hsum : T.mult ≤ ∑ j ∈ w488380 T.ideal T.mult T.boundary, a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ w488380 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
          rw [← w472461, w357194]; exact hmax
        exact_mod_cast hcast
      have w146807 : ∀ j ∈ w488380 T.ideal T.mult T.boundary, w160708 j = 1 := by
        intro j hj
        refine (w007310 j).2 ⟨⊤, trivial, ?_⟩
        intro y hy
        have hy1 : y ∈ (↑Z.support : Set ↥T.scheme) := hy.1
        rw [w344470] at hy1
        obtain ⟨C', hC', w895668⟩ := hy1
        exact (w588695 w012606 hT
          (w023270 _ _ _ hC') j).2 hj w895668
      calc T.mult ≤ ∑ j ∈ w488380 T.ideal T.mult T.boundary, a j := hsum
        _ = ∑ j ∈ w488380 T.ideal T.mult T.boundary, w160708 j * a j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [w146807 j hj, one_mul]
        _ ≤ e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have w023101 : π x' ∉ Z.support := fun hc => hxe (Scheme.IdealSheafData.w987728.2 hc)
      have w146807 : ∀ i : Fin T.boundary.length, w160708 i = 1 := by
        intro i
        refine (w007310 i).2 ⟨Z.support.compl, (w455686 (π x')).2 w023101, ?_⟩
        intro y hy
        have hy2 : y ∉ Z.support := (w455686 y).1 hy.2
        exact absurd hy.1 hy2
      have w767353 : w900427 T.ideal (π x')
          = ((∑ j ∈ w617651 T.boundary (π x'), a j : ℕ) : ℕ∞) :=
        w807524 w012606 hT (π x') U w453528 a w295639
      have h1 : (T.mult : ℕ∞) ≤ w900427 T.ideal (π x') := (w995370 _ _ _).1 w100591
      have hsum : T.mult ≤ ∑ j ∈ w617651 T.boundary (π x'), a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ w617651 T.boundary (π x'), a j : ℕ) : ℕ∞) := by
          rw [← w767353]; exact h1
        exact_mod_cast hcast
      calc T.mult ≤ ∑ j ∈ w617651 T.boundary (π x'), a j := hsum
        _ ≤ ∑ j : Fin T.boundary.length, a j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = e := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [w146807 j, one_mul]
  set W : X'.Opens :=
    ⟨(⋂ i : Fin T.boundary.length, ((w385731 i : X'.Opens) : Set ↥X'))
        ∩ ((π ⁻¹ᵁ U : X'.Opens) : Set ↥X'),
      (isOpen_iInter_of_finite fun i => (w385731 i).isOpen).inter (π ⁻¹ᵁ U).isOpen⟩ with w591657
  have hxW : x' ∈ W := ⟨Set.mem_iInter.2 (fun i => hxV i), w453528⟩
  have hWU : W ≤ π ⁻¹ᵁ U := fun y hy => hy.2
  have w521748 : ∀ i : Fin T.boundary.length,
      ((T.boundary.get i).comap π).comap W.ι =
        (w138317 π Z (T.boundary.get i)).comap W.ι
          * ((Z.comap π).comap W.ι) ^ w160708 i := by
    intro i
    have hle : W ≤ w385731 i := fun y hy => Set.mem_iInter.1 hy.1 i
    have w963259 := congrArg (fun A => A.comap (X'.homOfLE hle)) (w759769 i)
    simpa [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049,
      ← w125619, w319826] using w963259
  have hcomp : ((X'.homOfLE hWU) ≫ (π ∣_ U)) ≫ U.ι = W.ι ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hg : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) = (A.comap π).comap W.ι := by
    intro A
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomp]
  rw [w415171] at w295639
  have w484564 : (T.ideal.comap π).comap W.ι =
      ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
    calc (T.ideal.comap π).comap W.ι
        = (T.ideal.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) := (hg _).symm
      _ = (∏ i : Fin T.boundary.length, ((T.boundary.get i).comap U.ι) ^ a i).comap
            ((X'.homOfLE hWU) ≫ (π ∣_ U)) := by rw [w295639]
      _ = ∏ i : Fin T.boundary.length,
            (((T.boundary.get i).comap U.ι) ^ a i).comap
              ((X'.homOfLE hWU) ≫ (π ∣_ U)) := w634754 _ _
      _ = ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [Scheme.IdealSheafData.w074049, hg]
  have w728137 : (T.ideal.comap π).comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((w138317 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [w484564]
    have w220495 : ∀ i : Fin T.boundary.length,
        (((T.boundary.get i).comap π).comap W.ι) ^ a i
          = ((w138317 π Z (T.boundary.get i)).comap W.ι) ^ a i
              * (((Z.comap π).comap W.ι) ^ (w160708 i * a i)) := by
      intro i
      rw [w521748 i, mul_pow, ← pow_mul]
    rw [Finset.prod_congr rfl (fun i _ => w220495 i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have w846563 : w700544 ((Z.comap π).comap W.ι) := by
    have h0 : w700544 (Z.comap π) := by
      have hc := w861720 w289653
      rwa [w319826] at hc
    exact h0.w664295 W.ι
  have w083465 : ((Z.comap π).comap W.ι) ^ T.mult * J.comap W.ι
      = (T.ideal.comap π).comap W.ι := by
    rw [← Scheme.IdealSheafData.w074049, ← Scheme.IdealSheafData.w918994, w513829]
  have hrw : ((Z.comap π).comap W.ι) ^ T.mult *
      ((∏ i : Fin T.boundary.length,
          ((w138317 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult))
      = (∏ i : Fin T.boundary.length,
          ((w138317 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [← mul_assoc, mul_comm (((Z.comap π).comap W.ι) ^ T.mult), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' w049095]
  have w471838 : J.comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((w138317 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult) := by
    refine w919331 w846563 T.mult ?_
    rw [w083465, hrw, w728137]
  refine ⟨W, hxW, fun i => if hi : (i : ℕ) < T.boundary.length then a ⟨i, hi⟩ else e - T.mult, ?_⟩
  rw [w415171,
    w563596 π Z T.boundary W a (e - T.mult), w319826]
  exact w471838

theorem w791774 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w067216.w006461 (w292612 T) := by
  refine ⟨?_, ?_⟩
  · have key := w012606.w857543 T hT.valid
      (w519411.w107147 T.w011900 T.ideal T.mult T.boundary
        (w842287 T.ideal T.mult T.boundary)
        (w036516 w012606 hT h) (w536827 w012606 hT h)
        (w471561 w012606 hT h)
        (w423655 w012606 hT h)).w134221 1
      (by rw [w519411.w610928]; exact Nat.le_refl 1)
    exact key
  · intro x' hx'
    refine w400751 w012606 hT
      (w686946.proj (w842287 T.ideal T.mult T.boundary))
      (w842287 T.ideal T.mult T.boundary)
      (w686946.w200027 _)
      (w036516 w012606 hT h)
      (w536827 w012606 hT h)
      (w471561 w012606 hT h)
      (by
        rw [w927588 w012606 hT h, w016026])
      (v224228 (T.ideal.comap (w686946.proj (w842287 T.ideal T.mult T.boundary)))
        ((w842287 T.ideal T.mult T.boundary).comap
          (w686946.proj (w842287 T.ideal T.mult T.boundary))) T.mult)
      (w925659 _ _ _ (w423655 w012606 hT h))
      x' hx'

private theorem w921443 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (d : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hlen : 1 ≤ d.length) :
    w217395 (d.obj 1) ≤ T.dim := by
  have key := w012606.w031506 T hT.valid d.w134221 1
    (by rw [w519411.w610928]; exact hlen)
  rwa [w519411.w967116] at key

theorem w311525 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w217395 (w292612 T).scheme ≤ T.dim :=
  w921443 w012606 hT
    (w519411.w107147 T.w011900 T.ideal T.mult T.boundary
      (w842287 T.ideal T.mult T.boundary)
      (w036516 w012606 hT h) (w536827 w012606 hT h)
      (w471561 w012606 hT h)
      (w423655 w012606 hT h))
    (Nat.le_refl 1)

private theorem w631864 (w012606 : w565862.{u})
    {T : w933046.{u}}
    (hT : w067216.w006461 T) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (Z : T.scheme.IdealSheafData) (hπ : w718279 π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π) (x' : ↥X')
    (hx' : x' ∉ (Z.comap π).support) :
    w900427 I' x' = w900427 T.ideal (π x') := by
  have h1 : w787969 (Z.comap π) x' = 1 := by
    rw [Ideal.one_eq_top]
    by_contra hc
    exact hx' ((w784718 _ _).2 hc)
  have h2 : w787969 (T.ideal.comap π) x' = w787969 I' x' := by
    rw [← hI', w826513, w519673, h1, one_pow, one_mul]
  have h3 : w900427 I' x' = w900427 (T.ideal.comap π) x' :=
    w653286 h2.symm
  rw [h3]
  exact w012606.w696851 T hT.valid _ π Z hπ x'
    (by rw [w319826]; exact hx') T.ideal

private theorem w619314 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (w442340 π Z L).get (w141035 π Z L j) = w138317 π Z (L.get j) := by
  simp [w442340, List.get_eq_getElem, w293569, j.isLt]

private theorem w931571 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (w442340 π Z L).get (w690447 π Z L) = Z.comap π := by
  have hlen : (w442340 π Z L).length = L.length + 1 :=
    w011648 π Z L
  have hg2 : (w442340 π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = w642662 π Z := by
    simp [w442340, List.get_eq_getElem]
  have hfin : w690447 π Z L = Fin.cast hlen.symm (Fin.last L.length) := by
    apply Fin.val_injective
    simp [w533821]
  rw [hfin, hg2, w319826]

private theorem w879655 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (w141035 π Z L) := by
  intro i j hij
  apply Fin.val_injective
  have h := congrArg (fun z : Fin (w442340 π Z L).length => (z : ℕ)) hij
  simpa [w293569] using h

private theorem w244282 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : StrictMono (w141035 π Z L) := by
  intro i j hij
  rw [Fin.lt_def, w293569, w293569]
  exact hij

private theorem w794595 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (S : Finset (Fin L.length)) :
    w067216.w797292 (Finset.image (w141035 π Z L) S)
      = w067216.w797292 S := by
  rw [w067216.w422099 (w141035 π Z L)
    (w244282 π Z L) S]
  simp only [w293569]
  rfl

private theorem w581432 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (w442340 π Z L).length)) :
    Finset.image (w141035 π Z L) (w102035 π Z L J') = J'.erase (w690447 π Z L) := by
  classical
  have hlen : (w442340 π Z L).length = L.length + 1 :=
    w011648 π Z L
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_erase.2 ⟨?_, (w055642 π Z L J' j).1 hj⟩
    intro hc
    have h1 : ((w141035 π Z L j : Fin (w442340 π Z L).length) : ℕ) = L.length := by
      rw [hc, w533821]
    rw [w293569] at h1
    exact absurd h1 (Nat.ne_of_lt j.isLt)
  · intro hi
    obtain ⟨w713276, hmem⟩ := Finset.mem_erase.1 hi
    have h1 : (i : ℕ) < (w442340 π Z L).length := i.isLt
    have h2 : (i : ℕ) ≠ L.length := by
      intro hc
      exact w713276 (Fin.val_injective (by rw [hc, w533821]))
    have hlt : (i : ℕ) < L.length := by omega
    have w759487 : w141035 π Z L ⟨(i : ℕ), hlt⟩ = i := Fin.val_injective (by rw [w293569])
    refine Finset.mem_image.2 ⟨⟨(i : ℕ), hlt⟩, ?_, w759487⟩
    exact (w055642 π Z L J' ⟨(i : ℕ), hlt⟩).2 (by rw [w759487]; exact hmem)

private theorem w670474 (w012606 : w565862.{u})
    {T : w933046.{u}}
    (hT : w067216.w006461 T) {x : ↥T.scheme} {U : T.scheme.Opens}
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (w295639 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (S : Finset (Fin T.boundary.length)) (hS : ∀ j ∈ S, x ∈ (T.boundary.get j).support)
    (hcard : S.card < w814858 T.ideal T.mult T.boundary) :
    ∑ j ∈ S, a j < T.mult := by
  classical
  by_contra hc
  push Not at hc
  have w431031 : x ∈ (↑(w265349 T.boundary S).support : Set ↥T.scheme) :=
    w834449 T.boundary S x hS
  obtain ⟨C, hxC, hC⟩ := w055557 T.boundary S x w431031
  have w472461 : w477513 T.ideal C = ((∑ j ∈ S, a j : ℕ) : ℕ∞) :=
    w494606 w012606 hT hC hxC U hxU a w295639
  have w000358 : w549788 T.ideal T.mult T.boundary S.card S C :=
    ⟨rfl, hC, by rw [w472461]; exact_mod_cast hc⟩
  have w313712 : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hp
    · exfalso
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      rw [hS0, Finset.sum_empty] at hc
      have hm1 : 1 ≤ T.mult := hT.valid.one_le_mult
      omega
    · exact hp
  have hle := (w539173 T.ideal T.mult T.boundary ⟨S.card, w313712, S, C, w000358⟩).2.2
    S.card w313712 S C w000358
  omega

private theorem w109967 (w012606 : w565862.{u})
    {T : w933046.{u}}
    (hT : w067216.w006461 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (w512847 : Z = w890471 T.boundary (w488380 T.ideal T.mult T.boundary)
      (w833911 T.ideal T.mult T.boundary)
      (w249848 w012606 hT))
    (hπ : w718279 π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π)
    (J' : Finset (Fin (w442340 π Z T.boundary).length))
    (hnew : w690447 π Z T.boundary ∉ J') {C' : Set ↥X'}
    (hC' : C' ∈ v932612 (w442340 π Z T.boundary) J') :
    ∃ C : Set ↥T.scheme,
      C ∈ v932612 T.boundary (w102035 π Z T.boundary J') ∧
        C ∉ w833911 T.ideal T.mult T.boundary ∧
        w477513 I' C' = w477513 T.ideal C := by
  classical
  have w102701 := (w581432 π Z T.boundary J').trans
    (Finset.erase_eq_of_notMem hnew)
  subst w512847
  obtain ⟨hoff, C, hC, w296080, -, hgen⟩ :=
    w012606.w481819 T hT.valid (w488380 T.ideal T.mult T.boundary)
      (w833911 T.ideal T.mult T.boundary)
      (w023270 _ _ _)
      (w249848 w012606 hT) X' π hπ
      (w102035 π _ T.boundary J') C' (by rw [w102701]; exact hC')
      (w740098 hC').genericPoint
      (w317474 hC')
  refine ⟨C, hC, w296080, ?_⟩
  have w877428 : π (w740098 hC').genericPoint
      = (w740098 hC).genericPoint :=
    hgen _ (w317474 hC)
  rw [w828090 I' hC', w828090 T.ideal hC,
    ← w877428]
  refine w631864 w012606 hT π _ hπ I' hI' _ ?_
  rw [w319826] at hoff
  exact hoff

private theorem w479529 (w012606 : w565862.{u})
    {T : w933046.{u}}
    (hT : w067216.w006461 T) (h : w814858 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : w718279 π (w842287 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((w842287 T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : w067216.w006461 (w990406 T π q I'))
    (J' : Finset (Fin (w442340 π (w842287 T.ideal T.mult T.boundary)
      T.boundary).length))
    (hnew : w690447 π (w842287 T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ v932612 (w442340 π (w842287 T.ideal T.mult T.boundary)
      T.boundary) J')
    (w472461 : (T.mult : ℕ∞) ≤ w477513 I' C') :
    w814858 T.ideal T.mult T.boundary
        ≤ (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card + 1 ∧
      ((w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card
          < w814858 T.ideal T.mult T.boundary →
        w477513 I' C' < w265872 T.ideal T.mult T.boundary) := by
  classical
  have w400856 : IsGenericPoint (w740098 hC').genericPoint C' :=
    w317474 hC'
  have w276298 : (w740098 hC').genericPoint ∈ C' := by
    have h0 : (w740098 hC').genericPoint ∈
        closure ({(w740098 hC').genericPoint} : Set ↥X') :=
      subset_closure rfl
    rwa [w400856] at h0
  have w157548 : ∀ i : Fin (w442340 π (w842287 T.ideal T.mult T.boundary)
      T.boundary).length, i ∈ J' →
      C' ⊆ (↑((w442340 π (w842287 T.ideal T.mult T.boundary)
        T.boundary).get i).support : Set ↥X') := by
    intro i hi
    exact (w012606.w285878 (w990406 T π q I') hT'.valid J' C' hC' i).2 hi
  have w813229 : (w740098 hC').genericPoint ∈
      ((w842287 T.ideal T.mult T.boundary).comap π).support := by
    have h1 := w157548 _ hnew
    rw [w931571] at h1
    exact h1 w276298
  have w333965 : π (w740098 hC').genericPoint ∈
      (w842287 T.ideal T.mult T.boundary).support :=
    Scheme.IdealSheafData.w987728.1 w813229
  have w932303 : π (w740098 hC').genericPoint ∈
      (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := w333965
  rw [w927588 w012606 hT h, w016026] at w932303
  obtain ⟨C₀, w124155, w489349⟩ := w932303
  have w971627 : π (w740098 hC').genericPoint ∈ w185976 T.ideal T.mult :=
    w471561 w012606 hT h w333965
  obtain ⟨U, hU, a, w295639⟩ := hT.w901108 _ w971627
  have w036682 := w185054 w012606 hT h π q hπ I' hI' hT' hnew hC'
    U hU a w295639 w124155 w489349
  have w238892 : C₀ ∈ v932612 T.boundary (w488380 T.ideal T.mult T.boundary) :=
    w023270 _ _ _ w124155
  have w456323 : w477513 T.ideal C₀
      = ((∑ j ∈ w488380 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    w494606 w012606 hT w238892 w489349 U hU a w295639
  have w419639 : w477513 T.ideal C₀ = w265872 T.ideal T.mult T.boundary :=
    ((w226698 _ _ _ C₀).1 w124155).2
  rw [w456323] at w036682
  obtain ⟨S1, hS1⟩ : ∃ s : ℕ, s = ∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary)
      T.boundary J', a i := ⟨_, rfl⟩
  obtain ⟨w649985, hS2⟩ : ∃ s : ℕ, s = ∑ j ∈ w488380 T.ideal T.mult T.boundary, a j :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2] at w036682
  have w788898 : w477513 I' C' < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (le_top : ((S1 : ℕ∞) + (w649985 : ℕ∞)) ≤ ⊤) ?_)
    · rw [← w036682]
      exact le_self_add
    · intro hc
      have hcc : ((S1 + w649985 : ℕ) : ℕ∞) = ⊤ := by rw [Nat.cast_add]; exact hc
      simp at hcc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt w788898)
  have hnm : n + T.mult = S1 + w649985 := by
    have w009678 : ((n + T.mult : ℕ) : ℕ∞) = ((S1 + w649985 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_add, hn]
      exact w036682
    exact_mod_cast w009678
  have hmn : T.mult ≤ n := by
    have hc3 : ((T.mult : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by rw [hn]; exact w472461
    exact_mod_cast hc3
  by_cases hk : (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card
      < w814858 T.ideal T.mult T.boundary
  · have w201049 : ∀ j ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J',
        π (w740098 hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      have h1 := w157548 _ ((w055642 _ _ _ _ j).1 hj)
      rw [w619314] at h1
      have h2 : (w740098 hC').genericPoint ∈
          (w138317 π (w842287 T.ideal T.mult T.boundary)
            (T.boundary.get j)).support := h1 w276298
      have h3 : (w740098 hC').genericPoint ∈
          ((T.boundary.get j).comap π).support :=
        Scheme.IdealSheafData.support_antitone (w828430 π _ _) h2
      exact Scheme.IdealSheafData.w987728.1 h3
    have hp : S1 < T.mult := by
      rw [hS1]
      exact w670474 w012606 hT hU a w295639 _ w201049 hk
    have w106843 : (w488380 T.ideal T.mult T.boundary).card
        = w814858 T.ideal T.mult T.boundary := w473536 w012606 hT h
    have w359356 : ∀ j ∈ w488380 T.ideal T.mult T.boundary,
        π (w740098 hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      exact (w588695 w012606 hT w238892 j).2 hj w489349
    obtain ⟨j₀, w281901, w840574⟩ : ∃ j₀ ∈ w488380 T.ideal T.mult T.boundary,
        j₀ ∉ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J' := by
      by_contra hc
      push Not at hc
      have hsub : w488380 T.ideal T.mult T.boundary
          ⊆ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J' :=
        fun j hj => hc j hj
      have hcc := Finset.card_le_card hsub
      omega
    have w335417 : (∑ j ∈ (w488380 T.ideal T.mult T.boundary).erase j₀, a j) < T.mult := by
      refine w670474 w012606 hT hU a w295639 _
        (fun j hj => w359356 j (Finset.mem_of_mem_erase hj)) ?_
      have hce := Finset.card_erase_of_mem w281901
      omega
    have hsplit : (∑ j ∈ (w488380 T.ideal T.mult T.boundary).erase j₀, a j) + a j₀ = w649985 := by
      rw [hS2]
      exact Finset.sum_erase_add _ _ w281901
    have w228254 : T.mult ≤ ∑ j ∈ insert j₀ (w102035 π (w842287 T.ideal T.mult T.boundary)
        T.boundary J'), a j := by
      rw [Finset.sum_insert w840574, ← hS1]
      omega
    have w127419 : π (w740098 hC').genericPoint ∈
        (↑(w265349 T.boundary (insert j₀ (w102035 π
          (w842287 T.ideal T.mult T.boundary) T.boundary J'))).support : Set ↥T.scheme) := by
      refine w834449 T.boundary _ _ ?_
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · exact w359356 _ w281901
      · exact w201049 _ hj2
    obtain ⟨C, hxC, w968920⟩ :=
      w055557 T.boundary _ _ w127419
    have w486666 : w477513 T.ideal C
        = ((∑ j ∈ insert j₀ (w102035 π (w842287 T.ideal T.mult T.boundary)
            T.boundary J'), a j : ℕ) : ℕ∞) :=
      w494606 w012606 hT w968920 hxC U hU a w295639
    have w000358 : w549788 T.ideal T.mult T.boundary
        (insert j₀ (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J')).card
        (insert j₀ (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J')) C :=
      ⟨rfl, w968920, by rw [w486666]; exact_mod_cast w228254⟩
    have w313712 : 1 ≤ (insert j₀ (w102035 π (w842287 T.ideal T.mult T.boundary)
        T.boundary J')).card := Finset.card_pos.2 ⟨j₀, Finset.mem_insert_self _ _⟩
    have w557740 := (w539173 T.ideal T.mult T.boundary ⟨_, w313712, _, _, w000358⟩).2.2
      _ w313712 _ _ w000358
    have w560680 : (insert j₀ (w102035 π (w842287 T.ideal T.mult T.boundary)
        T.boundary J')).card
        ≤ (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card + 1 :=
      Finset.card_insert_le _ _
    refine ⟨by omega, fun _ => ?_⟩
    rw [← hn, ← w419639, w456323, ← hS2]
    have hlt : n < w649985 := by omega
    exact_mod_cast hlt
  · exact ⟨by omega, fun hc => absurd hc hk⟩

private theorem w619378 (w012606 : w565862.{u})
    {T : w933046.{u}}
    (hT : w067216.w006461 T) (h : w814858 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (w253622 : w842287 T.ideal T.mult T.boundary =
      w890471 T.boundary (w488380 T.ideal T.mult T.boundary)
        (w833911 T.ideal T.mult T.boundary)
        (w249848 w012606 hT))
    (hπ : w718279 π (w842287 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((w842287 T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : w067216.w006461 (w990406 T π q I'))
    (h' : w814858 I' T.mult
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) ≠ 0) :
    w814858 T.ideal T.mult T.boundary
        < w814858 I' T.mult
          (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) ∨
      (w814858 T.ideal T.mult T.boundary
          = w814858 I' T.mult
            (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) ∧
        (w265872 I' T.mult
              (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
            < w265872 T.ideal T.mult T.boundary ∨
          (w265872 T.ideal T.mult T.boundary
              = w265872 I' T.mult
                (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) ∧
            List.Lex (· < ·)
              (w067216.w797292 (w488380 T.ideal T.mult T.boundary))
              (w067216.w797292
                (w488380 I' T.mult
                  (w442340 π (w842287 T.ideal T.mult T.boundary)
                    T.boundary)))))) := by
  classical
  have hA : ∀ (J' : Finset (Fin (w442340 π
        (w842287 T.ideal T.mult T.boundary) T.boundary).length)) (C' : Set ↥X'),
      C' ∈ v932612 (w442340 π (w842287 T.ideal T.mult T.boundary)
        T.boundary) J' →
      (T.mult : ℕ∞) ≤ w477513 I' C' → 1 ≤ J'.card →
      w814858 T.ideal T.mult T.boundary ≤ J'.card := by
    intro J' C' hmem w621433 w313712
    by_cases hnew : w690447 π (w842287 T.ideal T.mult T.boundary) T.boundary ∈ J'
    · have hx := w479529 w012606 hT h π q hπ I' hI' hT' J' hnew hmem
        w621433
      have w565753 := Finset.card_erase_of_mem hnew
      have w102701 := w581432 π (w842287 T.ideal T.mult T.boundary)
        T.boundary J'
      have w958782 : (Finset.image (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary)
            (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J')).card
          = (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (w879655 π (w842287 T.ideal T.mult T.boundary) T.boundary)
      rw [w102701] at w958782
      have h1 := hx.1
      omega
    · obtain ⟨C, hC, -, w030996⟩ :=
        w109967 w012606 hT π (w842287 T.ideal T.mult T.boundary)
          w253622 hπ I' hI' J' hnew hmem
      have w102701 := (w581432 π (w842287 T.ideal T.mult T.boundary) T.boundary
        J').trans (Finset.erase_eq_of_notMem hnew)
      have w958782 : (Finset.image (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary)
            (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J')).card
          = (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (w879655 π (w842287 T.ideal T.mult T.boundary) T.boundary)
      rw [w102701] at w958782
      have w000358 : w549788 T.ideal T.mult T.boundary
          (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card
          (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J') C :=
        ⟨rfl, hC, by rw [← w030996]; exact w621433⟩
      have w220635 : 1 ≤ (w102035 π (w842287 T.ideal T.mult T.boundary)
          T.boundary J').card := by omega
      have hle := (w539173 T.ideal T.mult T.boundary ⟨_, w220635, _, _, w000358⟩).2.2
        _ w220635 _ _ w000358
      omega
  obtain ⟨J₁, C₁, w573297⟩ := w786215 I' T.mult
    (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) h'
  have w006328 : J₁.card = w814858 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) ∧
      C₁ ∈ v932612 (w442340 π (w842287 T.ideal T.mult T.boundary)
        T.boundary) J₁ ∧ (T.mult : ℕ∞) ≤ w477513 I' C₁ := w573297
  obtain ⟨w595072, w970705, w045211⟩ := w006328
  have w125871 : 1 ≤ J₁.card := by
    rw [w595072]
    exact Nat.pos_of_ne_zero h'
  have w010422 : w814858 T.ideal T.mult T.boundary
      ≤ w814858 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) := by
    rw [← w595072]
    exact hA J₁ C₁ w970705 w045211 w125871
  rcases lt_or_eq_of_le w010422 with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  have w731227 : ∃ C : Set ↥X',
      w549788 I' T.mult
          (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
          (w814858 I' T.mult
            (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))
          (w488380 I' T.mult
            (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)) C ∧
        w477513 I' C = w265872 I' T.mult
          (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) :=
    (w590766 w012606 hT' h').1
  obtain ⟨C', w239094, w949029⟩ := w731227
  have w348997 : (w488380 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)).card
        = w814858 I' T.mult
          (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) ∧
      C' ∈ v932612 (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
        (w488380 I' T.mult
          (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)) ∧
      (T.mult : ℕ∞) ≤ w477513 I' C' := w239094
  obtain ⟨w075597, w746576, w886460⟩ := w348997
  by_cases hnew : w690447 π (w842287 T.ideal T.mult T.boundary) T.boundary ∈
      w488380 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
  · left
    have hx := w479529 w012606 hT h π q hπ I' hI' hT' _ hnew w746576
      w886460
    have w565753 := Finset.card_erase_of_mem hnew
    have w102701 := w581432 π (w842287 T.ideal T.mult T.boundary) T.boundary
      (w488380 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))
    have w958782 : (Finset.image (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary)
          (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
            (w488380 I' T.mult
              (w442340 π (w842287 T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
            (w488380 I' T.mult
              (w442340 π (w842287 T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (w879655 π (w842287 T.ideal T.mult T.boundary) T.boundary)
    rw [w102701] at w958782
    have w855199 : w814858 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) ≠ 0 := h'
    have hpos : 1 ≤ (w488380 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)).card := by
      rw [w075597]
      exact Nat.pos_of_ne_zero w855199
    have w501449 : (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
        (w488380 I' T.mult
          (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))).card
        < w814858 T.ideal T.mult T.boundary := by omega
    rw [← w949029]
    exact hx.2 w501449
  · obtain ⟨C, hC, w296080, w030996⟩ :=
      w109967 w012606 hT π (w842287 T.ideal T.mult T.boundary)
        w253622 hπ I' hI' _ hnew w746576
    have w453719 := (w581432 π (w842287 T.ideal T.mult T.boundary) T.boundary
      (w488380 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))).trans
      (Finset.erase_eq_of_notMem hnew)
    have w958782 : (Finset.image (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary)
          (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
            (w488380 I' T.mult
              (w442340 π (w842287 T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
            (w488380 I' T.mult
              (w442340 π (w842287 T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (w879655 π (w842287 T.ideal T.mult T.boundary) T.boundary)
    rw [w453719] at w958782
    have w332771 : (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
        (w488380 I' T.mult
          (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))).card
        = w814858 T.ideal T.mult T.boundary := by
      rw [← w958782, w075597]
      exact heq.symm
    have w618577 : (T.mult : ℕ∞) ≤ w477513 T.ideal C := by
      rw [← w030996]
      exact w886460
    have w314859 : w549788 T.ideal T.mult T.boundary
        (w814858 T.ideal T.mult T.boundary)
        (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
          (w488380 I' T.mult
            (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))) C :=
      ⟨w332771, hC, w618577⟩
    have w213830 : w265872 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
        ≤ w265872 T.ideal T.mult T.boundary := by
      rw [← w949029, w030996]
      exact (w259122 w012606 hT h).2.1 _ _ w314859
    rcases lt_or_eq_of_le w213830 with w573381 | w573381
    · exact Or.inl w573381
    refine Or.inr ⟨w573381.symm, ?_⟩
    have w677742 : w477513 T.ideal C = w265872 T.ideal T.mult T.boundary := by
      rw [← w030996, w949029, w573381]
    have w441072 : w912014 T.ideal T.mult T.boundary
        (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
          (w488380 I' T.mult
            (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))) :=
      ⟨C, w314859, w677742⟩
    have w033101 := (w590766 w012606 hT h).2 _ w441072
    have w217862 : w067216.w797292 (w488380 I' T.mult
          (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))
        = w067216.w797292
          (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
            (w488380 I' T.mult
              (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))) := by
      conv_lhs => rw [← w453719]
      exact w794595 π (w842287 T.ideal T.mult T.boundary)
        T.boundary _
    rcases trichotomous_of (List.Lex (· < ·))
        (w067216.w797292 (w488380 T.ideal T.mult T.boundary))
        (w067216.w797292
          (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
            (w488380 I' T.mult
              (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))))
      with w371607 | w801035 | w371607
    · rw [w217862]
      exact w371607
    · exfalso
      have w602171 : w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
            (w488380 I' T.mult
              (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))
          = w488380 T.ideal T.mult T.boundary := by
        ext j
        constructor
        · intro hj
          have h1 : (j : ℕ) ∈ w067216.w797292
              (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary
                (w488380 I' T.mult
                  (w442340 π (w842287 T.ideal T.mult T.boundary)
                    T.boundary))) := (w067216.w932174 _ _).2 ⟨j, hj, rfl⟩
          rw [← w801035] at h1
          obtain ⟨w367541, hj2, w920957⟩ := (w067216.w932174 _ _).1 h1
          have w862095 : w367541 = j := Fin.val_injective w920957
          rwa [w862095] at hj2
        · intro hj
          have h1 : (j : ℕ) ∈ w067216.w797292
              (w488380 T.ideal T.mult T.boundary) :=
            (w067216.w932174 _ _).2 ⟨j, hj, rfl⟩
          rw [w801035] at h1
          obtain ⟨w367541, hj2, w920957⟩ := (w067216.w932174 _ _).1 h1
          have w862095 : w367541 = j := Fin.val_injective w920957
          rwa [w862095] at hj2
      apply w296080
      refine (w226698 _ _ _ C).2 ⟨⟨?_, ?_, ?_⟩, w677742⟩
      · exact w473536 w012606 hT h
      · rw [← w602171]
        exact hC
      · exact w618577
    · exact absurd w371607 w033101

theorem w295357 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w814858 (w292612 T).ideal (w292612 T).mult
        (w292612 T).boundary = 0 ∨
      w067216.v870906.v574918 (w067216.v233583 T.ideal T.mult T.boundary)
        (w067216.v233583 (w292612 T).ideal (w292612 T).mult
          (w292612 T).boundary) := by
  classical
  by_cases h' : w814858 (w292612 T).ideal (w292612 T).mult
      (w292612 T).boundary = 0
  · exact Or.inl h'
  refine Or.inr ?_
  have hT' : w067216.w006461
      (w990406 T (w686946.proj (w842287 T.ideal T.mult T.boundary))
        (w686946.proj (w842287 T.ideal T.mult T.boundary) ≫ T.w011900)
        (v224228 (T.ideal.comap (w686946.proj (w842287 T.ideal T.mult T.boundary)))
          ((w842287 T.ideal T.mult T.boundary).comap
            (w686946.proj (w842287 T.ideal T.mult T.boundary))) T.mult)) :=
    w791774 w012606 hT h
  have hI' : ((w842287 T.ideal T.mult T.boundary).comap
        (w686946.proj (w842287 T.ideal T.mult T.boundary))) ^ T.mult *
      v224228 (T.ideal.comap (w686946.proj (w842287 T.ideal T.mult T.boundary)))
        ((w842287 T.ideal T.mult T.boundary).comap
          (w686946.proj (w842287 T.ideal T.mult T.boundary))) T.mult
      = T.ideal.comap (w686946.proj (w842287 T.ideal T.mult T.boundary)) :=
    w925659 _ _ _ (w423655 w012606 hT h)
  exact w619378 w012606 hT h
    (w686946.proj (w842287 T.ideal T.mult T.boundary))
    (w686946.proj (w842287 T.ideal T.mult T.boundary) ≫ T.w011900)
    (w525109 w012606 hT h) (w686946.w200027 _) _ hI' hT' h'

noncomputable def w359509 (T : w933046.{u}) : ℕ :=
  {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary) p.1 p.2 ∧
        w477513 T.ideal p.2 = w265872 T.ideal T.mult T.boundary}.ncard

noncomputable def w087211 (D : ℕ) (T : w933046.{u}) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (D - w814858 T.ideal T.mult T.boundary,
    toLex ((w265872 T.ideal T.mult T.boundary).toNat, w359509 T))

private theorem w929541 {a b : ℕ∞} (hab : a < b) (hb : b ≠ ⊤) :
    a.toNat < b.toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hab)
  subst hn
  subst hm
  have hmn : m < n := by exact_mod_cast hab
  simpa using hmn

private theorem w955868 {D : ℕ} {T1 w074002 : w933046.{u}}
    (w424931 :
      D - w814858 T1.ideal T1.mult T1.boundary
          < D - w814858 w074002.ideal w074002.mult w074002.boundary ∨
        (D - w814858 T1.ideal T1.mult T1.boundary
            = D - w814858 w074002.ideal w074002.mult w074002.boundary ∧
          ((w265872 T1.ideal T1.mult T1.boundary).toNat
              < (w265872 w074002.ideal w074002.mult w074002.boundary).toNat ∨
            ((w265872 T1.ideal T1.mult T1.boundary).toNat
                = (w265872 w074002.ideal w074002.mult w074002.boundary).toNat ∧
              w359509 T1 < w359509 w074002)))) :
    w087211 D T1 < w087211 D w074002 := by
  have hgen : ∀ {a b c a' b' c' : ℕ},
      (a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c')))) →
      (toLex (a, toLex (b, c)) : Lex (ℕ × Lex (ℕ × ℕ)))
        < toLex (a', toLex (b', c')) := by
    intro a b c a' b' c' hh
    rcases hh with h1 | ⟨rfl, h1⟩
    · exact Prod.Lex.left _ _ h1
    · refine Prod.Lex.right _ ?_
      rcases h1 with h2 | ⟨rfl, h2⟩
      · exact Prod.Lex.left _ _ h2
      · exact Prod.Lex.right _ h2
  exact hgen w424931

theorem w288114 (w012606 : w565862.{u}) {D : ℕ} {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0)
    (hD : w217395 T.scheme ≤ D)
    (h' : w814858 (w292612 T).ideal (w292612 T).mult
      (w292612 T).boundary ≠ 0) :
    w087211 D (w292612 T) < w087211 D T := by
  classical
  have w641754 : w067216.w006461 (w292612 T) :=
    w791774 w012606 hT h
  have w615004 := (w295357 w012606 hT h).resolve_left h'
  have w746275 :
      w814858 T.ideal T.mult T.boundary
          < w814858 (w292612 T).ideal (w292612 T).mult
              (w292612 T).boundary ∨
        (w814858 T.ideal T.mult T.boundary
            = w814858 (w292612 T).ideal (w292612 T).mult
                (w292612 T).boundary ∧
          (w265872 (w292612 T).ideal (w292612 T).mult
                (w292612 T).boundary
              < w265872 T.ideal T.mult T.boundary ∨
            (w265872 T.ideal T.mult T.boundary
                = w265872 (w292612 T).ideal (w292612 T).mult
                    (w292612 T).boundary ∧
              List.Lex (· < ·)
                (w067216.w797292 (w488380 T.ideal T.mult T.boundary))
                (w067216.w797292
                  (w488380 (w292612 T).ideal (w292612 T).mult
                    (w292612 T).boundary))))) := w615004
  refine w955868 ?_
  rcases w746275 with hrank | ⟨hrank, w220781⟩
  · left
    obtain ⟨J, C, w000358⟩ :=
      w786215 (w292612 T).ideal (w292612 T).mult
        (w292612 T).boundary h'
    unfold w549788 at w000358
    obtain ⟨hcard, w485066, -⟩ := w000358
    have hlt : J.card < w217395 (w292612 T).scheme :=
      w012606.w406406 (w292612 T) w641754.valid J ⟨C, w485066⟩
    have hdim : w217395 (w292612 T).scheme ≤ D :=
      le_trans (w311525 w012606 hT h) hD
    omega
  · right
    refine ⟨by rw [hrank], ?_⟩
    rcases w220781 with w107972 | ⟨w107972, hpos⟩
    · left
      exact w929541 w107972 (w259122 w012606 hT h).2.2.2.ne
    · right
      refine ⟨by rw [w107972], ?_⟩
      exact w398813 w012606 hT h
        (w686946.proj (w842287 T.ideal T.mult T.boundary))
        (w686946.proj (w842287 T.ideal T.mult T.boundary) ≫ T.w011900)
        (w686946.w200027 _)
        (v224228 (T.ideal.comap (w686946.proj (w842287 T.ideal T.mult T.boundary)))
          ((w842287 T.ideal T.mult T.boundary).comap
            (w686946.proj (w842287 T.ideal T.mult T.boundary))) T.mult)
        (w925659 _ _ _ (w423655 w012606 hT h))
        w641754 h' hrank.symm w107972.symm

private theorem w492294 {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (Z' : Y.IdealSheafData) (w512847 : Z' = Z.comap g)
    (I : X.IdealSheafData) (m : ℕ) (L : List X.IdealSheafData) (L' : List Y.IdealSheafData)
    (hL : w933046.w189128 (List.map (fun D => D.comap g) L) L')
    (w157548 : ∃ J : (w686946 Z).IdealSheafData,
      (Z.comap (w686946.proj Z)) ^ m * J = I.comap (w686946.proj Z))
    (w662915 : ∃ J : (w686946 Z').IdealSheafData,
      (Z'.comap (w686946.proj Z')) ^ m * J = (I.comap g).comap (w686946.proj Z'))
    (hBC : w718279 (CategoryTheory.Limits.pullback.snd (w686946.proj Z) g) (Z.comap g)) :
    ∃ φ : w686946 Z' ⟶ w686946 Z, AlgebraicGeometry.Flat φ ∧
      φ ≫ w686946.proj Z = w686946.proj Z' ≫ g ∧
        v224228 ((I.comap g).comap (w686946.proj Z')) (Z'.comap (w686946.proj Z')) m =
            (v224228 (I.comap (w686946.proj Z)) (Z.comap (w686946.proj Z)) m).comap φ ∧
          w933046.w189128
            (List.map (fun D => D.comap φ) (w442340 (w686946.proj Z) Z L))
            (w442340 (w686946.proj Z') Z' L') := by
  classical
  have : AlgebraicGeometry.IsNoetherian (w686946 Z) :=
    w090975 (w686946.w200027 Z)
  have : AlgebraicGeometry.IsNoetherian (w686946 Z') :=
    w090975 (w686946.w200027 Z')
  have w836486 : w718279 (w686946.proj Z') (Z.comap g) := by
    rw [← w512847]
    exact w686946.w200027 Z'
  obtain ⟨e, hsnd⟩ := w836486.w332316 hBC
  obtain ⟨φ, hφ⟩ : ∃ φ : w686946 Z' ⟶ w686946 Z, φ = e.hom ≫
      CategoryTheory.Limits.pullback.fst (w686946.proj Z) g := ⟨_, rfl⟩
  have hcomm : φ ≫ w686946.proj Z = w686946.proj Z' ≫ g := by
    rw [hφ, Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc, hsnd]
  have hsq : IsPullback φ (w686946.proj Z') (w686946.proj Z) g := by
    refine IsPullback.of_iso_pullback ⟨hcomm⟩ e ?_ hsnd
    exact hφ.symm
  have hF : (Z.comap (w686946.proj Z)).comap φ = Z'.comap (w686946.proj Z') := by
    have h1 : (Z.comap (w686946.proj Z)).comap φ = (Z.comap g).comap (w686946.proj Z') := by
      simp only [← Scheme.IdealSheafData.comap_comp]
      rw [hcomm]
    rw [h1, ← w512847]
  have hI : (I.comap (w686946.proj Z)).comap φ = (I.comap g).comap (w686946.proj Z') := by
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomm]
  refine ⟨φ, ?_, hcomm, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Flat) hsq.flip ‹AlgebraicGeometry.Flat g›
  · have hc1 : (Z.comap (w686946.proj Z)) ^ m *
        v224228 (I.comap (w686946.proj Z)) (Z.comap (w686946.proj Z)) m = I.comap (w686946.proj Z) :=
      w925659 _ _ _ w157548
    have w009678 : (Z'.comap (w686946.proj Z')) ^ m *
        v224228 ((I.comap g).comap (w686946.proj Z')) (Z'.comap (w686946.proj Z')) m =
          (I.comap g).comap (w686946.proj Z') := w925659 _ _ _ w662915
    have hc3 : (Z'.comap (w686946.proj Z')) ^ m *
        (v224228 (I.comap (w686946.proj Z)) (Z.comap (w686946.proj Z)) m).comap φ =
          (I.comap g).comap (w686946.proj Z') := by
      have h4 := congrArg (fun J : (w686946 Z).IdealSheafData => J.comap φ) hc1
      simpa only [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049, hF, hI]
        using h4
    exact (((w686946.w200027 Z').w925933).pow m).w345241
      (w009678.trans hc3.symm)
  · have hst : ∀ D : X.IdealSheafData, (w138317 (w686946.proj Z) Z D).comap φ =
        w138317 (w686946.proj Z') Z' (D.comap g) := by
      intro D
      have hD := w711354 (w686946.proj Z) g
        (w686946.proj Z') φ hsq Z D (w686946.w200027 Z)
      rw [← w512847] at hD
      exact hD
    have w647923 : (w642662 (w686946.proj Z) Z).comap φ =
        w642662 (w686946.proj Z') Z' := by
      rw [w319826, w319826]
      exact hF
    have htop : w138317 (w686946.proj Z') Z' (⊤ : Y.IdealSheafData) = ⊤ := by
      have h0 := w828430 (w686946.proj Z') Z' (⊤ : Y.IdealSheafData)
      rw [Scheme.IdealSheafData.comap_top] at h0
      exact top_le_iff.mp h0
    have w428092 : List.map (fun D => D.comap φ) (List.map (w138317 (w686946.proj Z) Z) L) =
        List.map (w138317 (w686946.proj Z') Z') (List.map (fun D => D.comap g) L) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro D _
      simp only [Function.comp_apply]
      exact hst D
    simp only [w442340, List.map_append, List.map_cons, List.map_nil, w428092, w647923]
    exact w067216.w998750
      (w933046.w189128.map (w138317 (w686946.proj Z') Z') htop hL)
      (w067216.w977349 _)

theorem w347852 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0)
    {Y : Scheme.{u}} {k' : Type u} [Field k']
    {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme} [AlgebraicGeometry.Flat g]
    {E' : List (T.w375917 Y k' q g).scheme.IdealSheafData}
    (w745764 : w933046.w189128 (T.w375917 Y k' q g).boundary E')
    (hT' : w067216.w006461 ((T.w375917 Y k' q g).w430183 E'))
    (h' : w814858 ((T.w375917 Y k' q g).w430183 E').ideal
        ((T.w375917 Y k' q g).w430183 E').mult
        ((T.w375917 Y k' q g).w430183 E').boundary ≠ 0)
    (w189019 : w067216.w640592 T Y k' q g)
    (w270206 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary = w814858 T.ideal T.mult T.boundary)
    (w743655 : w265872 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary = w265872 T.ideal T.mult T.boundary)
    (w550578 : w488380 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary =
      Finset.image (w067216.w449067 T Y k' q g)
        (w488380 T.ideal T.mult T.boundary)) :
    ∃ g' : (w292612 ((T.w375917 Y k' q g).w430183 E')).scheme ⟶
        (w292612 T).scheme,
      AlgebraicGeometry.Flat g' ∧
        g' ≫ w686946.proj (w842287 T.ideal T.mult T.boundary) =
            w686946.proj (w842287 ((T.w375917 Y k' q g).w430183 E').ideal
              ((T.w375917 Y k' q g).w430183 E').mult
              ((T.w375917 Y k' q g).w430183 E').boundary) ≫ g ∧
          (w292612 ((T.w375917 Y k' q g).w430183 E')).ideal =
              (w292612 T).ideal.comap g' ∧
            w933046.w189128
              ((w292612 T).w375917
                  (w292612 ((T.w375917 Y k' q g).w430183 E')).scheme k'
                  (w292612 ((T.w375917 Y k' q g).w430183 E')).w011900
                  g').boundary
              (w292612 ((T.w375917 Y k' q g).w430183 E')).boundary := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.v980632
  have : AlgebraicGeometry.IsNoetherian Y := hT'.valid.v980632
  have w337249 : w067216.w006461 (T.w375917 Y k' q g) :=
    w067216.w004460 w012606
      ((T.w375917 Y k' q g).w430183 E') hT' (T.w375917 Y k' q g).boundary w745764.symm
  have w362383 : w842287 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary = (w842287 T.ideal T.mult T.boundary).comap g :=
    w067216.w435569 w012606 T Y k' q g hT w337249 w189019 w270206 w743655
      w550578
  have w512847 : w842287 ((T.w375917 Y k' q g).w430183 E').ideal
      ((T.w375917 Y k' q g).w430183 E').mult
      ((T.w375917 Y k' q g).w430183 E').boundary =
      (w842287 T.ideal T.mult T.boundary).comap g :=
    ((w067216.w106817 (T.w375917 Y k' q g).ideal
      (T.w375917 Y k' q g).mult w745764).symm).trans w362383
  have hL : w933046.w189128 (List.map (fun D => D.comap g) T.boundary) E' := w745764
  have hBC : w718279 (CategoryTheory.Limits.pullback.snd
      (w686946.proj (w842287 T.ideal T.mult T.boundary)) g)
      ((w842287 T.ideal T.mult T.boundary).comap g) :=
    (w686946.w200027 (w842287 T.ideal T.mult T.boundary)).w624383 g
  obtain ⟨φ, w947021, hcomm, w547959, w700477⟩ :=
    w492294 g (w842287 T.ideal T.mult T.boundary)
      (w842287 ((T.w375917 Y k' q g).w430183 E').ideal
        ((T.w375917 Y k' q g).w430183 E').mult
        ((T.w375917 Y k' q g).w430183 E').boundary) w512847 T.ideal T.mult T.boundary E' hL
      (w423655 w012606 hT h)
      (w423655 w012606 hT' h') hBC
  exact ⟨φ, w947021, hcomm, w547959, w700477⟩

end w947660

end
