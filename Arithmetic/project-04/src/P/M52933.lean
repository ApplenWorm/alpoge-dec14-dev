module
public import P.M72557
import P.M35996
import P.M11521

@[expose] public section

noncomputable section
namespace w439130.v875870.w911961
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230
open MvPolynomial

def w328027 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : w198150 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

def shift {P : Pair} {s : ℕ} (t : Fin s → P.K) (I : Fin P.n → Fin s) (S : Finset (Fin P.n)) : Fin P.n → P.K :=
  fun i => if i ∈ S then 1 + t (I i) else t (I i)

private theorem w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (1 : K) := by
  classical
  have w713276 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right w713276.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair w713276, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem w124667 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w077248 h (hP.2.2.1 b),
    fun j => ⟨(hP.2.2.2 j).1.trans h, (hP.2.2.2 j).2.trans (Nat.pow_le_pow_right two_pos h)⟩⟩

theorem v818318 {G G' : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {s : ℕ} {t : Fin s → P.K} {b : P.K}
    (hG : Lift G G') (hS : v074912.v602443 G) (hP : w260337 g P T) (hD : w798481.w360299 P T) (hs : s ≤ g)
    (ht : ∀ j, w854558 g (P.x ∘ T) (t j)) (hb : w854558 g (P.x ∘ T) b) :
    (w328027 P T hP.2.1).w889322 (G^[3] g) t ∧
      (w328027 P T hP.2.1).w889322 (G^[3] g) (fun I : Fin P.n → Fin s => b * v511422 P.w107538 (t ∘ I)) ∧
      G (G^[3] g) + (P.n + 1) * g ≤ G' g ∧ w854558 (G' g) (P.x ∘ T) b ∧
      (∀ j, w854558 (G' g) (P.x ∘ T) (t j)) ∧
      ∀ (I : Fin P.n → Fin s) (S : Finset (Fin P.n)), (∀ i, w854558 (G' g) (P.x ∘ T) (shift t I S i)) ∧
        w854558 (G' g) (P.x ∘ T) (v511422 P.w107538 (t ∘ I)) ∧
        w854558 (G' g) (P.x ∘ T) (P.w965591 (shift t I S)) := by
  classical
  have w926297 := hG.1
  have hn : P.n ≤ g := w037203.w293780 hP
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hlift : ∀ {i x}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hG.le hx hi
  have w974735 : ∀ i, g ≤ G^[i] g := fun i => w926297.w016201 i g
  set E := w328027 P T hP.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have w887369 : ∀ l, E.w889322 g fun i => P.w107538 l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn, by rw [hcard]; exact hn, fun i => ?_⟩
    change w854558 g (P.x ∘ T) (P.w107538 l (P.x (T i)))
    rw [hD i l]
    split_ifs
    · exact w354289 _ hg
    · exact w568469 _ hg
  have w083319 : ∀ I : Fin P.n → Fin s, w854558 (G^[2] g) (P.x ∘ T) (v511422 P.w107538 (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hS.2.1 E (G g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; exact hn.trans (w974735 1))
      fun i l => hS.2.2.2.2.2.2.2.1 E g (P.w107538 l) (t (I i)) (w887369 l) (ht (I i))
  have w861898 : ∀ I : Fin P.n → Fin s, w854558 (G^[3] g) (P.x ∘ T) (b * v511422 P.w107538 (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply']
    exact (hS.1 E (G^[2] g) _ _ (w077248 (w974735 2) hb) (w083319 I)).2.1
  have hshift : ∀ I S i, w854558 (G g) (P.x ∘ T) (shift t I S i) := by
    intro I S i
    unfold shift
    split_ifs
    · exact (hS.1 E g _ _ (w354289 _ hg) (ht (I i))).1
    · exact w077248 (w974735 1) (ht (I i))
  refine ⟨⟨by rw [hcard]; exact hn.trans (w974735 3), by rw [Fintype.card_fin]; exact hs.trans (w974735 3),
    fun j => w077248 (w974735 3) (ht j)⟩, ⟨by rw [hcard]; exact hn.trans (w974735 3), ?_, w861898⟩, ?_,
    w077248 (hlift (w974735 0) (by norm_num)) hb, fun j => w077248 (hlift (w974735 0) (by norm_num)) (ht j),
    fun I S => ⟨fun i => w077248 (hlift (i := 1) (by rw [Function.iterate_one]) (by norm_num)) (hshift I S i),
      ?_, ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact w926297.up (w926297.v049081 (i := 0) (by simpa using hs) (by simpa using hn)) (by norm_num)
  · have h4 : G (G^[3] g) ≤ G^[4] g := by rw [← Function.iterate_succ_apply' G 3]
    have h2 : (P.n + 1) * g ≤ G^[2] g :=
      w926297.v904578 (i := 1) (by have := w926297.v269580 g; simp only [Function.iterate_one]; omega) (w974735 1)
    exact hlift (w926297.v707039 h4 (w926297.up h2 (by norm_num))) (by norm_num)
  · exact w077248 (hlift le_rfl (by norm_num)) (w083319 I)
  · have h := (w037203.w533009 w926297 hS (w124667 (w974735 1) hP) hD
      (w077248 (w974735 1) hb) (hshift I S)).1
    rw [← Function.iterate_add_apply] at h
    exact w077248 (hlift le_rfl (by norm_num)) h

end w439130.v875870.w911961
