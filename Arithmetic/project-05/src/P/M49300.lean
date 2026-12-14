module
public import P.M11172
public import P.M50869
public import P.M48487
public import P.M53672
public import P.M89989
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w990336

theorem w705993 {ι : Type} [Fintype ι] {h : ℕ} (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    v992012 (h + 1 + Fintype.card ι) (∑ i, C (s i) * X i : MvPolynomial ι ℤ) := by
  classical
  have key : ∀ u : Finset ι, v992012 (h + 1 + u.card) (∑ i ∈ u, C (s i) * X i : MvPolynomial ι ℤ) := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simpa using (w951798 ι ι (h + 1) 0 0 0).2.1
    | cons a u ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
      have hC := (w951798 ι ι h 0 0 0).2.2.2.1 (s a) (hs a)
      have hX := (w951798 ι ι 0 0 0 0).2.2.1 a
      have w220495 := (w951798 ι ι h 1 (C (s a)) (X a)).2.2.2.2.2.2.1 hC hX
      have w102426 := (w951798 ι ι (h + 1) (h + 1 + u.card) (C (s a) * X a) 0).1 (by omega) w220495
      exact (w951798 ι ι (h + 1 + u.card) 0 (C (s a) * X a) (∑ i ∈ u, C (s i) * X i)).2.2.2.2.2.1 w102426 ih
  simpa using key Finset.univ

theorem w869887 {G : ℕ → ℕ} (hR : v074912.v801307 G) (E : w198150) {ι : Type} [Fintype ι] {h : ℕ}
    (w : ι → E.K) (hw : ∀ i, w854558 h E.y (w i)) (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    w854558 (G (h + 1 + Fintype.card ι)) E.y (∑ i, (s i : E.K) * w i) := by
  have h1 : v992012 (h + 1 + Fintype.card ι) (1 : MvPolynomial ι ℤ) := by
    simpa using (w951798 ι ι (h + 1 + Fintype.card ι) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  refine (hR E (h + 1 + Fintype.card ι) ι).1 w _ (fun i => w968506 (by omega) (hw i))
    ⟨∑ i, C (s i) * X i, 1, w705993 s hs, h1, by simp, by simp⟩

end w990336

open w990336 in
theorem w783432 : w990336 := by
  intro G G' w513829 hT hN E g ι _ w hw L _ _ x hx
  classical
  have hG := w513829.1
  have hL := hT.1
  have w890316 := hL.2.1
  have w531083 := hL.2.2.1
  let L' := AlgebraicClosure L
  letI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  let x' : ι → L' := fun i => algebraMap L L' (x i)
  suffices hs : w440010 w x' by
    intro f hf
    apply (algebraMap L L').injective
    rw [map_zero, w104209 (algebraMap L L')]
    exact hs f hf
  have hx' : ∀ h : MvPolynomial ι ℤ, v992012 (G' g) h → aeval w h = 0 → aeval x' h = 0 := fun h hb hw0 => by
    have := w104209 (algebraMap L L') x h
    rw [hx h hb hw0, map_zero] at this
    exact this.symm
  obtain ⟨r, ℓ, hr, hℓ, hind, hint⟩ := w396939 hG hL hN E g w hw
  set n := Fintype.card ι with hn
  set y : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with hy
  set y' : Fin r → L' := fun k => ∑ i, (ℓ k i : L') * x' i with hy'
  have w839725 : g ≤ G g := w398365 hG g
  set w324465 := G (n * G^[4] g + g + 1 + n) with w774199
  have hY : ∀ k, w854558 w324465 E.y (y k) := fun k =>
    w869887 w890316 E w (fun i => w968506 (Nat.le_add_left _ _) (hw.2.2 i)) (ℓ k)
      (fun i => (hℓ k i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have w248040 : ∀ (h : ℕ) (u : E.K), w854558 h E.y u → IsIntegral (Algebra.adjoin ℚ (Set.range y)) u →
      ∃ P : MvPolynomial (Option (Fin r)) ℤ, v992012 ((G (h + w324465 + G g + 1) + 2) ^ (r + 3)) P ∧
        aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
        (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
          P.map (Int.castRingHom ℚ) ∣ Q) ∧
        ∃ s : Finset L', s.card ≤ G (h + w324465 + G g + 1) ∧
          ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
    intro h u hu hui
    have w887369 : E.w889322 (h + w324465 + G g + 1) (fun o : Option (Fin r) => o.elim u y) := by
      refine ⟨by have := hw.1; omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, ?_⟩
      rintro (_ | k)
      · exact w968506 (by omega) hu
      · exact w968506 (by omega) (hY k)
    have w578199 : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin r) => o.elim u y) := fun hi =>
      (AlgebraicIndependent.option_iff.mp hi).2 hui.isAlgebraic
    obtain ⟨R, w221876, hRb, w286941⟩ := w531083 E _ _ _ w887369 w578199
    obtain ⟨P, hPb, w577635, w301485, w835540⟩ := w907654 y hind u hui hRb w221876 w286941
    obtain ⟨s, hs, hsr⟩ := w835540 L' y'
    exact ⟨P, hPb, w577635, w301485, s, hs, hsr⟩
  have w721131 : ∀ i, ∃ P : MvPolynomial (Option (Fin r)) ℤ, aeval (fun o : Option (Fin r) => o.elim (w i) y) P = 0 ∧
      ∃ s : Finset L', s.card ≤ G (g + w324465 + G g + 1) ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := fun i => by
    obtain ⟨P, -, w577635, -, s, hs, hsr⟩ := w248040 g (w i) (hw.2.2 i) (hint i)
    exact ⟨P, w577635, s, hs, hsr⟩
  choose w719490 hPc sc w890153 w418193 using w721131
  set w966260 := G (g + w324465 + G g + 1) with hN1
  let Spec : (ι → L') → Prop := fun v => w440010 (Sum.elim y w) (Sum.elim y' v)
  let S : Finset (ι → L') := (Fintype.piFinset sc).filter Spec
  have w609939 : ∀ v, Spec v → v ∈ S := fun v w573381 => by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => w418193 i (v i) ?_, w573381⟩
    have w990265 : (Sum.elim y w ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (w i) y := by
      funext o
      cases o <;> rfl
    have w387987 : (Sum.elim y' v ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (v i) y' := by
      funext o
      cases o <;> rfl
    have w994600 := w573381 (rename (fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) (w719490 i))
      (by rw [aeval_rename, w990265]; exact hPc i)
    rw [aeval_rename, w387987] at w994600
    exact w994600
  have w279961 : S.card ≤ w966260 ^ n :=
    (Finset.card_filter_le _ _).trans (by
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_pow_card _ _ _ fun i _ => w890153 i).trans_eq (by rw [Finset.card_univ]))
  by_cases hxS : Spec x'
  · intro f hf
    have := hxS (rename Sum.inr f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at this
  exfalso
  have w713276 : ∀ d ∈ S.image (fun v => v - x'), d ≠ 0 := by
    intro d hd h0
    obtain ⟨v, w573381, rfl⟩ := Finset.mem_image.mp hd
    apply hxS
    rw [← sub_eq_zero.mp h0]
    exact (Finset.mem_filter.mp w573381).2
  obtain ⟨t, ht, htS⟩ := w034500 _ w713276
  have w802162 : ∀ i, ((t i : ℤ)).natAbs ≤ 2 ^ (n * w966260) := fun i => by
    rw [Int.natAbs_natCast]
    calc t i ≤ (S.image fun v => v - x').card := ht i
      _ ≤ S.card := Finset.card_image_le
      _ ≤ w966260 ^ n := w279961
      _ ≤ (2 ^ w966260) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * w966260) := by rw [← pow_mul, mul_comm]
  set w317680 : ι → ℤ := fun i => (t i : ℤ) with w285409
  set u : E.K := ∑ i, (w317680 i : E.K) * w i with w428303
  have hu : w854558 (G (n * w966260 + g + 1 + n)) E.y u :=
    w869887 w890316 E w (fun i => w968506 (Nat.le_add_left _ _) (hw.2.2 i)) w317680
      (fun i => (w802162 i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hcast : ∀ z : ℤ, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (z : E.K) := fun z => by
    simpa using (isIntegral_algebraMap (R := Algebra.adjoin ℚ (Set.range y)) (A := E.K) (x := (z : _)))
  have hui : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u :=
    IsIntegral.sum _ fun i _ => (hcast (w317680 i)).mul (hint i)
  obtain ⟨P, hPb, w577635, w301485, -⟩ := w248040 _ u hu hui
  let F : Option (Fin r) → MvPolynomial ι ℤ := fun o => o.elim (∑ i, C (w317680 i) * X i) fun k => ∑ i, C (ℓ k i) * X i
  have hcomp : ∀ {A : Type} [CommRing A] (z : ι → A), aeval z (aeval F P) = aeval (fun o => aeval z (F o)) P :=
    fun z => by rw [← AlgHom.comp_apply, comp_aeval]
  have w168374 : (fun o => aeval w (F o)) = fun o : Option (Fin r) => o.elim u y := by
    funext o
    cases o <;> simp [F, u, y]
  have w644548 : (fun o => aeval x' (F o)) = fun o : Option (Fin r) => o.elim (∑ i, (w317680 i : L') * x' i) y' := by
    funext o
    cases o <;> simp [F, y']
  have w376021 : aeval w (aeval F P) = 0 := by rw [hcomp, w168374]; exact w577635
  have w513270 : v992012 (G' g) (aeval F P) := by
    have hF : ∀ o, v992012 (n * w966260 + n * G^[4] g + g + 1 + n) (F o) := by
      rintro (_ | k)
      · refine (w951798 ι ι _ _ (F none) 0).1 ?_ (w705993 w317680 w802162)
        rw [← hn]
        have := Nat.le_add_right (n * w966260) (n * G^[4] g)
        omega
      · refine (w951798 ι ι _ _ (F (some k)) 0).1 ?_ (w705993 (ℓ k) (hℓ k))
        rw [← hn]
        have := Nat.le_add_left (n * G^[4] g) (n * w966260)
        omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w372025, -⟩ :=
      w951798 (Option (Fin r)) ι ((G (G (n * w966260 + g + 1 + n) + w324465 + G g + 1) + 2) ^ (r + 3))
        (n * w966260 + n * G^[4] g + g + 1 + n) P P
    refine (w951798 ι ι _ _ (aeval F P) 0).1 ?_ (w372025 hPb F hF)
    obtain ⟨hlt, -, -, hmono, w005232, -, -, -, w832365, -, -⟩ := w174552 G hG
    have up : ∀ {a i j : ℕ}, a ≤ G^[i] g → i ≤ j → a ≤ G^[j] g := fun ha hij => ha.trans (hmono _ _ g g hij le_rfl)
    have A : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a + b ≤ G^[i + 1] g :=
      fun i a b ha hb => (w005232 i g a b ha hb).1
    have M : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a * b ≤ G^[i + 1] g :=
      fun i a b ha hb => (w005232 i g a b ha hb).2.1
    have w353565 : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a ^ b ≤ G^[i + 1] g :=
      fun i a b ha hb => (w005232 i g a b ha hb).2.2.1
    have w639849 : ∀ i {a : ℕ}, a ≤ G^[i] g → G a ≤ G^[i + 1] g := fun i a ha => (w005232 i g a a ha ha).2.2.2.2.2
    have w905775 : 4 ≤ G^[1] g := by
      refine le_trans ?_ (hG.2 g)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have w220534 : ∀ c ≤ 4, ∀ i, 1 ≤ i → c ≤ G^[i] g := fun c hc i hi => up (hc.trans w905775) hi
    have w419975 : g ≤ G^[0] g := le_rfl
    have w022357 : n ≤ G^[0] g := hw.2.1
    have w592875 : G g ≤ G^[1] g := le_rfl
    have w874863 : r ≤ G^[1] g := hr
    have w924829 : n * G^[4] g ≤ G^[5] g := M 4 (up w022357 (by norm_num)) le_rfl
    have w568345 : n * G^[4] g + g ≤ G^[6] g := A 5 w924829 (up w419975 (by norm_num))
    have w180261 : n * G^[4] g + g + 1 ≤ G^[7] g := A 6 w568345 (w220534 1 (by norm_num) 6 (by norm_num))
    have w412565 : n * G^[4] g + g + 1 + n ≤ G^[8] g := A 7 w180261 (up w022357 (by norm_num))
    have w369714 : w324465 ≤ G^[9] g := w639849 8 w412565
    have w485162 : g + w324465 ≤ G^[10] g := A 9 (up w419975 (by norm_num)) w369714
    have w811016 : g + w324465 + G g ≤ G^[11] g := A 10 w485162 (up w592875 (by norm_num))
    have w599009 : g + w324465 + G g + 1 ≤ G^[12] g := A 11 w811016 (w220534 1 (by norm_num) 11 (by norm_num))
    have w780922 : w966260 ≤ G^[13] g := w639849 12 w599009
    have w371841 : n * w966260 ≤ G^[14] g := M 13 (up w022357 (by norm_num)) w780922
    have w059456 : n * w966260 + g ≤ G^[15] g := A 14 w371841 (up w419975 (by norm_num))
    have w236176 : n * w966260 + g + 1 ≤ G^[16] g := A 15 w059456 (w220534 1 (by norm_num) 15 (by norm_num))
    have w759213 : n * w966260 + g + 1 + n ≤ G^[17] g := A 16 w236176 (up w022357 (by norm_num))
    have w013148 : G (n * w966260 + g + 1 + n) ≤ G^[18] g := w639849 17 w759213
    have w402200 : G (n * w966260 + g + 1 + n) + w324465 ≤ G^[19] g := A 18 w013148 (up w369714 (by norm_num))
    have w431512 : G (n * w966260 + g + 1 + n) + w324465 + G g ≤ G^[20] g := A 19 w402200 (up w592875 (by norm_num))
    have w292261 : G (n * w966260 + g + 1 + n) + w324465 + G g + 1 ≤ G^[21] g := A 20 w431512 (w220534 1 (by norm_num) 20 (by norm_num))
    have w282208 : G (G (n * w966260 + g + 1 + n) + w324465 + G g + 1) ≤ G^[22] g := w639849 21 w292261
    have l23 : G (G (n * w966260 + g + 1 + n) + w324465 + G g + 1) + 2 ≤ G^[23] g :=
      A 22 w282208 (w220534 2 (by norm_num) 22 (by norm_num))
    have w841325 : r + 3 ≤ G^[23] g := up (A 1 w874863 (w220534 3 (by norm_num) 1 le_rfl)) (by norm_num)
    have w221362 : (G (G (n * w966260 + g + 1 + n) + w324465 + G g + 1) + 2) ^ (r + 3) ≤ G^[24] g := w353565 23 l23 w841325
    have w343279 : n * w966260 + n * G^[4] g ≤ G^[15] g := A 14 w371841 (up w924829 (by norm_num))
    have w120548 : n * w966260 + n * G^[4] g + g ≤ G^[16] g := A 15 w343279 (up w419975 (by norm_num))
    have w353101 : n * w966260 + n * G^[4] g + g + 1 ≤ G^[17] g := A 16 w120548 (w220534 1 (by norm_num) 16 (by norm_num))
    have w916653 : n * w966260 + n * G^[4] g + g + 1 + n ≤ G^[18] g := A 17 w353101 (up w022357 (by norm_num))
    have w490170 := M 24 w221362 (up w916653 (by norm_num))
    have w737994 := A 25 (up w221362 (by norm_num)) w490170
    calc _ ≤ G^[26] g := w737994
      _ ≤ G^[99] g := hmono 26 99 g g (by norm_num) le_rfl
      _ ≤ w126701 G g := by simpa using w832365 1 (by norm_num) g
      _ ≤ G' g := by simpa using w513829.2 g
  have hhx := hx' _ w513270 w376021
  rw [← AlgHom.comp_apply, comp_aeval, w644548] at hhx
  obtain ⟨v, w573381, hvt⟩ := w182429 y hind w hint w317680 (P.map (Int.castRingHom ℚ))
    (by rw [w014352]; exact w577635) w301485 y' _ (by
      rw [w014352]
      have e : algebraMap ℤ L' = Int.castRingHom L' := RingHom.ext_int _ _
      rw [aeval_def, e] at hhx
      simpa only [aeval_def, algebraMap_int_eq] using hhx)
  refine htS (v - x') (Finset.mem_image_of_mem _ (w609939 v w573381)) ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  simpa [w317680] using hvt

end w387988.w430892
