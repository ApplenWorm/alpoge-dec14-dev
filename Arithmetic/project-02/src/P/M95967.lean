import P.M83051
import P.M50120

namespace w439130.w902588

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w749531 (hM : w458836) (hA : w290944) (P : w877358 k F) {u w : F} {m : ℤ}
    (hu : u ≠ 0) (hum : P.v121985 u = m) (hw : P.v494659 (m + 1) w) :
    u + w ≠ 0 ∧ P.v121985 (u + w) = m := by
  have key : ¬ P.v494659 (m + 1) (u + w) := by
    intro h
    have h2 : P.v494659 (m + 1) (u + w - w) := P.w305260 hM hA h hw
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact hu h2
    · omega
  have w713276 : u + w ≠ 0 := fun h => key (Or.inl h)
  refine ⟨w713276, ?_⟩
  have w112245 : P.v494659 m (u + w) := hA k F P m u w (Or.inr hum.ge) (P.w826404 (by omega) hw)
  have h1 := (P.w428718 w713276).mp w112245
  have h3 : ¬ (m + 1 ≤ P.v121985 (u + w)) := fun h => key (Or.inr h)
  omega

private theorem w433400 (hM : w458836) (hC : w620385) (P : w877358 k F) {t : F}
    (ht : P.v494659 0 t) (n : ℕ) : P.v494659 0 (t ^ n) := by
  induction n with
  | zero => simpa using P.w133803 hC 1
  | succ n ih => simpa [pow_succ] using P.w058150 hM ih ht

private theorem w702774 (hM : w458836) (hA : w290944) (hC : w620385) (P : w877358 k F) {x : F}
    (hx : P.v494659 0 x) (q : k[X]) : P.v494659 0 (aeval x q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hA k F P 0 _ _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simpa using P.w058150 hM (P.w133803 hC c) (w433400 hM hC P hx n)

omit [w030724 k F] in
private theorem w923917 (x : F) (p : k[X]) :
    aeval x p = algebraMap k F (p.coeff 0) + x * aeval x p.divX := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]

private theorem v089154 (hM : w458836) (hA : w290944) (hC : w620385) {x : F}
    {ι : Type} [Fintype ι] (pl : ι → w877358 k F) (a : ι → ℕ) (N : w877358 k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).v494659 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (w472461 : ∀ i, (pl i).v121985 (e i) = a i)
    (w077111 : ∀ i j, pl j ≠ pl i → (pl i).v494659 (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i)
    (p : ι → k[X]) (hp : ∑ i, aeval x (p i) * e i = 0) (i : ι) : (p i).coeff 0 = 0 := by
  by_contra w802658
  obtain ⟨i, hi, w159613⟩ :=
    (Finset.univ.filter fun j => pl j = pl i ∧ (p j).coeff 0 ≠ 0).exists_min_image
      a ⟨i, by simp [w802658]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi w159613
  obtain ⟨w728142, hc⟩ := hi
  set P := pl i
  set m : ℤ := (a i : ℤ)
  have hx0 : P.v494659 0 x := P.w826404 (by have := ha i; omega) (hx i)
  have hreg : ∀ q : k[X], P.v494659 0 (aeval x q) := w702774 hM hA hC P hx0
  have w220781 : ∀ j ∈ Finset.univ.erase i, P.v494659 (m + 1) (aeval x (p j) * e j) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hm : m + 1 ≤ N P := ha i
    by_cases w618899 : pl j = P
    · have w977828 : P.v494659 0 (e j) := by
        rw [← w618899]; exact Or.inr (by rw [w472461 j]; omega)
      by_cases hcj : (p j).coeff 0 = 0
      · have hxq : P.v494659 (N P) (aeval x (p j)) := by
          rw [w923917, hcj, map_zero, zero_add]
          simpa using P.w058150 hM (hx i) (hreg (p j).divX)
        have h' : P.v494659 (N P) (aeval x (p j) * e j) := by simpa using P.w058150 hM hxq w977828
        exact P.w826404 (by omega) h'
      · have hle : a i ≤ a j := w159613 j ⟨w618899.trans w728142, hcj⟩
        have w713276 : a j ≠ a i := fun h => hji (hinj i j w618899 h)
        have w235585 : P.v494659 (a j) (e j) := by rw [← w618899]; exact Or.inr (w472461 j).ge
        have h' : P.v494659 (a j) (aeval x (p j) * e j) := by simpa using P.w058150 hM (hreg (p j)) w235585
        exact P.w826404 (by omega) h'
    · have h' : P.v494659 (N P) (aeval x (p j) * e j) := by
        simpa using P.w058150 hM (hreg (p j)) (w077111 i j w618899)
      exact P.w826404 (by omega) h'
  have hsum := P.w479887 hA (Finset.univ.erase i) (m + 1) _ w220781
  have w254376 : P.v494659 (N P) (x * aeval x (p i).divX) := by
    simpa using P.w058150 hM (hx i) (hreg (p i).divX)
  have hx1 : P.v494659 1 (x * aeval x (p i).divX) := P.w826404 (by have h : (a i : ℤ) + 1 ≤ N P := ha i; omega) w254376
  obtain ⟨w190203, w693257⟩ := w749531 hM hA P ((_root_.map_ne_zero _).mpr hc)
    (hC k F P _ hc) (by simpa using hx1)
  rw [← w923917] at w190203 w693257
  have w220495 : P.v121985 (aeval x (p i) * e i) = m := by
    rw [hM k F P _ _ w190203 (he i), w693257, w472461 i, zero_add]
  obtain ⟨w713276, -⟩ := w749531 hM hA P (mul_ne_zero w190203 (he i)) w220495 hsum
  have hsplit : aeval x (p i) * e i + ∑ j ∈ Finset.univ.erase i, aeval x (p j) * e j =
      ∑ j, aeval x (p j) * e j :=
    Finset.add_sum_erase _ (fun j => aeval x (p j) * e j) (Finset.mem_univ i)
  exact w713276 (hsplit.trans hp)

private theorem v821012 (hM : w458836) (hA : w290944) (hC : w620385) {x : F} (hx0 : x ≠ 0)
    {ι : Type} [Fintype ι] (pl : ι → w877358 k F) (a : ι → ℕ) (N : w877358 k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).v494659 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (w472461 : ∀ i, (pl i).v121985 (e i) = a i)
    (w077111 : ∀ i j, pl j ≠ pl i → (pl i).v494659 (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) (n : ℕ) :
    ∀ p : ι → k[X], ∑ i, aeval x (p i) * e i = 0 → ∀ i, (p i).coeff n = 0 := by
  induction n with
  | zero => exact v089154 hM hA hC pl a N e hx ha he w472461 w077111 hinj
  | succ n ih =>
    intro p hp i
    have h0 := v089154 hM hA hC pl a N e hx ha he w472461 w077111 hinj p hp
    have hsplit : ∀ j, aeval x (p j) = x * aeval x (p j).divX := fun j => by
      rw [w923917, h0 j, map_zero, zero_add]
    have hp' : ∑ j, aeval x (p j).divX * e j = 0 := by
      have h : x * ∑ j, aeval x (p j).divX * e j = 0 := by
        rw [Finset.mul_sum, ← hp]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit j]; ring
      exact (mul_eq_zero.mp h).resolve_left hx0
    rw [← Polynomial.coeff_divX]
    exact ih (fun j => (p j).divX) hp' i

private theorem w023193 (hM : w458836) (hA : w290944) (hC : w620385) {x : F}
    (hx0 : x ≠ 0) {ι : Type} [Fintype ι] (pl : ι → w877358 k F) (a : ι → ℕ) (N : w877358 k F → ℤ)
    (e : ι → F) (hx : ∀ i, (pl i).v494659 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (w472461 : ∀ i, (pl i).v121985 (e i) = a i)
    (w077111 : ∀ i j, pl j ≠ pl i → (pl i).v494659 (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) :
    LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hrep : ∀ y : IntermediateField.adjoin k ({x} : Set F),
      ∃ r s : k[X], aeval x s ≠ 0 ∧ (y : F) = aeval x r / aeval x s := by
    intro y
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (y : F)).mp y.2
    by_cases hs : aeval x s = 0
    · exact ⟨0, 1, by simp, by rw [h, hs]; simp⟩
    · exact ⟨r, s, hs, h⟩
  choose r s hs hrs using hrep
  have hD : ∏ j, aeval x (s (g j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs (g j)
  have key : ∀ j, (g j : F) * ∏ l, aeval x (s (g l)) =
      aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) := by
    intro j
    rw [map_mul, map_prod, hrs (g j),
      ← Finset.mul_prod_erase Finset.univ (fun l => aeval x (s (g l))) (Finset.mem_univ j)]
    have := hs (g j)
    field_simp
  have hsum : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j = 0 := by
    have h : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j =
        (∑ j, g j • e j) * ∏ l, aeval x (s (g l)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← key j, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [h, hg, zero_mul]
  have w579418 : r (g i) * ∏ l ∈ Finset.univ.erase i, s (g l) = 0 :=
    Polynomial.ext fun n => by
      simpa using v821012 hM hA hC hx0 pl a N e hx ha he w472461 w077111 hinj n _ hsum i
  have h1 : (g i : F) * ∏ l, aeval x (s (g l)) = 0 := by rw [key, w579418, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h1).resolve_right hD)

private theorem w494281 (hW : w014210) (hM : w458836) (hA : w290944)
    (T : Finset (w877358 k F)) (P : w877358 k F) (hP : P ∈ T) (N : w877358 k F → ℤ) {u : F}
    (hu : u ≠ 0) : ∃ f : F, f ≠ 0 ∧ P.v121985 f = P.v121985 u ∧ ∀ Q ∈ T, Q ≠ P → Q.v494659 (N Q) f := by
  obtain ⟨f, hf⟩ := hW k F T (fun Q => if Q = P then u else 0)
    (fun Q => if Q = P then P.v121985 u + 1 else N Q)
  have hfP := hf P hP
  simp only [↓reduceIte] at hfP
  obtain ⟨w713276, w472461⟩ := w749531 hM hA P hu rfl hfP
  rw [add_sub_cancel] at w713276 w472461
  refine ⟨f, w713276, w472461, fun Q hQ hQP => ?_⟩
  simpa [hQP] using hf Q hQ

theorem w454160 : w896512 := by
  intro hW hN hM hA hC _ hP _ k F _ _ _ _ x S hx
  have hx0 : x ≠ 0 := by simpa using hx 0
  have := (hN k F x hx).2
  set T := S.filter fun P => 0 < P.v121985 x
  have hT : ∀ P ∈ T, 0 < P.v121985 x := fun P hP => (Finset.mem_filter.mp hP).2
  have hst : ∀ P : T, ∃ st : F × F, st.1 ≠ 0 ∧ P.1.v121985 st.1 = 0 ∧ st.2 ≠ 0 ∧
      P.1.v121985 st.2 = 1 ∧ ∀ Q ∈ T, Q ≠ P.1 → Q.v494659 (Q.v121985 x) st.1 ∧ Q.v494659 (Q.v121985 x) st.2 := by
    intro P
    obtain ⟨s, hs0, hsP, w034466⟩ :=
      w494281 hW hM hA T P.1 P.2 (fun Q => Q.v121985 x) (one_ne_zero (α := F))
    obtain ⟨t, w846707, htP, w351318⟩ :=
      w494281 hW hM hA T P.1 P.2 (fun Q => Q.v121985 x) (P.1.w211839 hP)
    refine ⟨(s, t), hs0, ?_, w846707, ?_, fun Q hQ hQP => ⟨w034466 Q hQ hQP, w351318 Q hQ hQP⟩⟩
    · rw [hsP, P.1.v976526 hM]
    · rw [htP, P.1.w768506 hP]
  choose st hst using hst
  let ι := Σ P : T, Fin (P.1.v121985 x).toNat
  let e : ι → F := fun i => (st i.1).1 * (st i.1).2 ^ (i.2 : ℕ)
  have hli : LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
    refine w023193 hM hA hC hx0 (fun i => i.1.1) (fun i => i.2)
      (fun Q => Q.v121985 x) e (fun i => Or.inr le_rfl) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i j hij => ?_) (fun i j w618899 ha => ?_)
    · have h1 := i.2.isLt
      have h2 := hT _ i.1.2
      omega
    · obtain ⟨h1, -, h3, -⟩ := hst i.1
      exact mul_ne_zero h1 (pow_ne_zero _ h3)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hst i.1
      show i.1.1.v121985 (_ * _) = _
      rw [hM k F _ _ _ h1 (pow_ne_zero _ h3), i.1.1.v182947 hM h3, h2, h4]
      ring
    · obtain ⟨hs, ht⟩ := (hst j.1).2.2.2.2 i.1.1 i.1.2 (Ne.symm hij)
      have w846707 : i.1.1.v494659 0 (st j.1).2 := i.1.1.w826404 (hT _ i.1.2).le ht
      simpa using i.1.1.w058150 hM hs (w433400 hM hC i.1.1 w846707 (j.2 : ℕ))
    · obtain ⟨⟨P, hP⟩, a⟩ := i
      obtain ⟨⟨Q, hQ⟩, b⟩ := j
      simp only at w618899 ha
      subst w618899
      cases Fin.ext ha
      rfl
  have hcard := hli.fintype_card_le_finrank
  have w179842 : (Fintype.card ι : ℤ) = ∑ P ∈ S, max 0 (P.v121985 x) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    rw [Finset.sum_coe_sort T (fun P => ((P.v121985 x).toNat : ℤ)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with h <;> omega
  rw [← w179842]
  exact_mod_cast hcard

end w439130.w902588
