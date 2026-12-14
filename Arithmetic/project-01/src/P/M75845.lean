import Mathlib
import P.M07233

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.C

open w099071 w211692 w160848 MvPolynomial
open w598703 (w627172)

noncomputable section

abbrev w213579 (n : ℕ) : Type := (Fin n × Fin 9) ⊕ Option (Fin n)

def w527818 {n : ℕ} (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (g : Fin n → Fin 4 → ℂ) : w213579 n → ℂ :=
  Sum.elim (fun p => ![t p.1, P p.1, Q p.1, R p.1, w178212 Q R p.1, g p.1 0, g p.1 1, g p.1 2, g p.1 3] p.2) w

def w079127 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    have h0 : D (c : ℂ) = 0 := D.map_algebraMap (⟨c, h c.2⟩ : k)
    rw [Derivation.leibniz, h0]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem w499093 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) (z : ℂ) :
    w079127 h D z = D z := rfl

section w943908
variable {σ R : Type} [CommRing R]
theorem w960631 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p - q).totalDegree ≤ a := (totalDegree_sub p q).trans (max_le hp hq)
theorem w423351 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)
theorem w288762 {p q : MvPolynomial σ R} (a b : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b)
    (h : a + b ≤ c) : (p * q).totalDegree ≤ c := (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)
theorem w524589 {p : MvPolynomial σ R} (a m : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (h : m * a ≤ c) :
    (p ^ m).totalDegree ≤ c := (totalDegree_pow p m).trans ((Nat.mul_le_mul_left m hp).trans h)
theorem w274269 [Nontrivial R] (j : σ) {c : ℕ} (h : 1 ≤ c) : (X j : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_X]
  exact h
theorem w577482 (r : R) {c : ℕ} : (C r : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_C]
  exact Nat.zero_le _
end w943908

theorem w404940 (n δ : ℕ) (hδ : 2 ≤ δ) :
    (δ + 2 * (10 * n + 1) + 4) ^ (4 * (2 * (10 * n + 1)) + 8) ^ 2 ^ (2 * (10 * n + 1)) ≤ δ ^ ex n := by
  have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  set a := 2 * (10 * n + 1) with ha
  have w522544 : 0 < δ := by omega
  have hB : δ + a + 4 ≤ δ ^ (a + 5) := by
    have h3 : a + 4 + 1 ≤ 2 ^ (a + 4) := h2 _
    calc δ + a + 4 ≤ δ * (a + 5) := by nlinarith
      _ ≤ δ * 2 ^ (a + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ δ * δ ^ (a + 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ _)
      _ = δ ^ (a + 5) := by ring
  have hn := h2 n
  have hc : 4 * a + 8 ≤ 2 ^ (n + 7) := by
    rw [pow_add]
    norm_num
    omega
  have hE : (4 * a + 8) ^ 2 ^ a ≤ 2 ^ ((n + 7) * 2 ^ a) := by
    rw [pow_mul 2 (n + 7) (2 ^ a)]
    exact Nat.pow_le_pow_left hc _
  have hd : (n + 7) * (2 ^ a + 1) ≤ 2 ^ 2 ^ (n + 8) := by
    have h4 : n + 7 ≤ 2 ^ (n + 3) := by rw [pow_add]; norm_num; omega
    have h5 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    have w911673 : n + 3 + (a + 1) ≤ 2 ^ (n + 8) := by rw [pow_add]; norm_num; omega
    calc (n + 7) * (2 ^ a + 1) ≤ 2 ^ (n + 3) * 2 ^ (a + 1) := Nat.mul_le_mul h4 h5
      _ = 2 ^ (n + 3 + (a + 1)) := (pow_add 2 (n + 3) (a + 1)).symm
      _ ≤ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) w911673
  have hex : w510821.ex n = 2 ^ 2 ^ 2 ^ (n + 8) := rfl
  calc (δ + a + 4) ^ (4 * a + 8) ^ 2 ^ a ≤ (δ ^ (a + 5)) ^ (4 * a + 8) ^ 2 ^ a := Nat.pow_le_pow_left hB _
    _ = δ ^ ((a + 5) * (4 * a + 8) ^ 2 ^ a) := by rw [← pow_mul]
    _ ≤ δ ^ w510821.ex n := Nat.pow_le_pow_right w522544 (by
        rw [hex]
        calc (a + 5) * (4 * a + 8) ^ 2 ^ a ≤ 2 ^ (n + 7) * 2 ^ ((n + 7) * 2 ^ a) := Nat.mul_le_mul (by omega) hE
          _ = 2 ^ ((n + 7) * (2 ^ a + 1)) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hd)

theorem w185099 (w221015 : w466424) (w463900 : w938007) : w021820 := by
  intro n δ K k x J T1 I w284538 pos hδ
  classical
  have w860707 := pos.w361913
  have hKc : Countable K :=
    Function.Injective.countable (f := fun c : K => (⟨c, w284538 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨D, t, P, Q, R, w, a, g, hxr, hper⟩ := w463900 n k x J T1 I pos
  have hcard : 2 * Fintype.card (w213579 n) ≤ 2 * (10 * n + 1) := by
    simp only [w213579, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  obtain ⟨w930011, η, D', w617976, hδ1, w471870⟩ := w221015 K (w213579 n) (2 * (10 * n + 1)) (δ + 2 * (10 * n + 1) + 4)
    (w527818 t P Q R w g) (w079127 w284538 D) hKc hcard (by omega) (by omega)
  obtain ⟨w771072, D'', hC, w431364, w238380, w706239⟩ := w510821.R.w804717 D'
  set y := w527818 t P Q R w g with w198322
  set w570507 : w213579 n ⊕ w213579 n → ℂ := Sum.elim η fun j => D' (η j) with w294601
  set w091238 : w213579 n ⊕ w213579 n → ℂ := Sum.elim y fun j => w079127 w284538 D (y j) with w518767
  have fwd : ∀ G : MvPolynomial (w213579 n ⊕ w213579 n) K, G.totalDegree ≤ 4 → aeval w091238 G = 0 → aeval w570507 G = 0 :=
    fun G hG hz => w471870.2.1 G (hG.trans (by omega)) hz
  have bwd : ∀ G : MvPolynomial (w213579 n ⊕ w213579 n) K, aeval w570507 G = 0 → aeval w091238 G = 0 := fun G hz => w471870.1 G hz
  let w543558 : w213579 n → MvPolynomial (w213579 n ⊕ w213579 n) K := fun j => X (Sum.inl j)
  let dX : w213579 n → MvPolynomial (w213579 n ⊕ w213579 n) K := fun j => X (Sum.inr j)
  have w482259 : ∀ j, aeval w570507 (w543558 j) = η j := fun j => by simp [w543558, w570507]
  have w879496 : ∀ j, aeval w570507 (dX j) = D' (η j) := fun j => by simp [dX, w570507]
  have w334929 : ∀ j, aeval w091238 (w543558 j) = y j := fun j => by simp [w543558, w091238]
  have w522437 : ∀ j, aeval w091238 (dX j) = D (y j) := fun j => by simp [dX, w091238, w499093]
  let w858088 : Fin n → Fin 9 → w213579 n := fun i e => Sum.inl (i, e)
  have w491099 : ∀ i, y (w858088 i 0) = t i ∧ y (w858088 i 1) = P i ∧ y (w858088 i 2) = Q i ∧ y (w858088 i 3) = R i ∧
      y (w858088 i 4) = w178212 Q R i ∧ y (w858088 i 5) = g i 0 ∧ y (w858088 i 6) = g i 1 ∧ y (w858088 i 7) = g i 2 ∧
      y (w858088 i 8) = g i 3 := fun i => by simp [w198322, w527818, w858088]
  have w885804 : ∀ o, y (Sum.inr o) = w o := fun o => rfl
  have w122776 : ∀ i, η (w858088 i 2) ^ 3 ≠ η (w858088 i 3) ^ 2 := by
    intro i h0
    have h1 := bwd (w543558 (w858088 i 2) ^ 3 - w543558 (w858088 i 3) ^ 2) (by
      simp only [map_sub, map_pow, w482259]
      rw [h0, sub_self])
    simp only [map_sub, map_pow, w334929, (w491099 i).2.2.1, (w491099 i).2.2.2.1] at h1
    exact (hper i).1.1 (sub_eq_zero.mp h1)
  have w850485 : ∀ i, i ∉ J → D' (η (w858088 i 0)) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (dX (w858088 i 0)) (by rw [w879496]; exact h0)
    rw [w522437, (w491099 i).1] at h1
    exact hi (((hper i).2.1).mp h1)
  have w594804 : ∀ i, i ∉ J → η (w858088 i 7) * η (Sum.inr (a i)) + η (w858088 i 8) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (w543558 (w858088 i 7) * w543558 (Sum.inr (a i)) + w543558 (w858088 i 8)) (by
      simp only [map_add, map_mul, w482259]
      exact h0)
    simp only [map_add, map_mul, w334929, (w491099 i).2.2.2.2.2.2.2.1, (w491099 i).2.2.2.2.2.2.2.2, w885804] at h1
    exact ((hper i).2.2.2 hi).2.1 h1
  have hx' : ∀ i, η (w858088 i 4) * (η (w858088 i 2) ^ 3 - η (w858088 i 3) ^ 2) - 1728 * η (w858088 i 2) ^ 3 = 0 := by
    intro i
    have w795580 : (w543558 (w858088 i 4) * (w543558 (w858088 i 2) ^ 3 - w543558 (w858088 i 3) ^ 2) -
        MvPolynomial.C 1728 * w543558 (w858088 i 2) ^ 3).totalDegree ≤ 4 := by
      apply w960631
      · refine w288762 1 3 (w274269 _ le_rfl) ?_ le_rfl
        exact w960631 (w524589 1 3 (w274269 _ le_rfl) le_rfl) (w524589 1 2 (w274269 _ le_rfl) (by norm_num))
      · exact w288762 0 3 (w577482 _) (w524589 1 3 (w274269 _ le_rfl) le_rfl) (by norm_num)
    have hz : aeval w091238 (w543558 (w858088 i 4) * (w543558 (w858088 i 2) ^ 3 - w543558 (w858088 i 3) ^ 2) -
        MvPolynomial.C 1728 * w543558 (w858088 i 2) ^ 3) = 0 := by
      simp only [map_sub, map_mul, map_pow, w334929, aeval_C, (w491099 i).2.2.1, (w491099 i).2.2.2.1, (w491099 i).2.2.2.2.1]
      have w713276 : Q i ^ 3 - R i ^ 2 ≠ 0 := sub_ne_zero.mpr (hper i).1.1
      rw [w178212, div_mul_cancel₀ _ w713276]
      have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
      simp only [IntermediateField.algebraMap_apply, e]
      ring
    have h1 := fwd _ w795580 hz
    simp only [map_sub, map_mul, map_pow, w482259, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
    rw [e] at h1
    exact h1
  have w033666 : ((4 : K) : ℂ) = 4 := map_ofNat (algebraMap K ℂ) 4
  have w727708 : ((6 : K) : ℂ) = 6 := map_ofNat (algebraMap K ℂ) 6
  have r1 : ∀ i, D' (η (w858088 i 1)) = D' (η (w858088 i 0)) * (η (w858088 i 1) ^ 2 - η (w858088 i 2)) := by
    intro i
    have h1 := fwd (dX (w858088 i 1) - dX (w858088 i 0) * (w543558 (w858088 i 1) ^ 2 - w543558 (w858088 i 2)))
      (w960631 (w274269 _ (by norm_num)) (w288762 1 2 (w274269 _ le_rfl)
        (w960631 (w524589 1 2 (w274269 _ le_rfl) le_rfl) (w274269 _ (by norm_num))) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, w334929, w522437, (w491099 i).1, (w491099 i).2.1, (w491099 i).2.2.1]
        rw [(hper i).1.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, w482259, w879496] at h1
    exact sub_eq_zero.mp h1
  have r2 : ∀ i, D' (η (w858088 i 2)) = D' (η (w858088 i 0)) * (4 * (η (w858088 i 1) * η (w858088 i 2) - η (w858088 i 3))) := by
    intro i
    have h1 := fwd (dX (w858088 i 2) - dX (w858088 i 0) * (MvPolynomial.C 4 * (w543558 (w858088 i 1) * w543558 (w858088 i 2) - w543558 (w858088 i 3))))
      (w960631 (w274269 _ (by norm_num)) (w288762 1 2 (w274269 _ le_rfl)
        (w288762 0 2 (w577482 _) (w960631 (w288762 1 1 (w274269 _ le_rfl) (w274269 _ le_rfl) le_rfl) (w274269 _ (by norm_num)))
          le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, w334929, w522437, aeval_C, IntermediateField.algebraMap_apply, w033666,
          (w491099 i).1, (w491099 i).2.1, (w491099 i).2.2.1, (w491099 i).2.2.2.1]
        rw [(hper i).1.2.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, w482259, w879496, aeval_C, IntermediateField.algebraMap_apply, w033666] at h1
    exact sub_eq_zero.mp h1
  have w080042 : ∀ i, D' (η (w858088 i 3)) = D' (η (w858088 i 0)) * (6 * (η (w858088 i 1) * η (w858088 i 3) - η (w858088 i 2) ^ 2)) := by
    intro i
    have h1 := fwd (dX (w858088 i 3) - dX (w858088 i 0) * (MvPolynomial.C 6 * (w543558 (w858088 i 1) * w543558 (w858088 i 3) - w543558 (w858088 i 2) ^ 2)))
      (w960631 (w274269 _ (by norm_num)) (w288762 1 2 (w274269 _ le_rfl)
        (w288762 0 2 (w577482 _) (w960631 (w288762 1 1 (w274269 _ le_rfl) (w274269 _ le_rfl) le_rfl)
          (w524589 1 2 (w274269 _ le_rfl) le_rfl)) le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, w334929, w522437, aeval_C, IntermediateField.algebraMap_apply, w727708,
          (w491099 i).1, (w491099 i).2.1, (w491099 i).2.2.1, (w491099 i).2.2.2.1]
        rw [(hper i).1.2.2.2]
        ring)
    simp only [map_sub, map_mul, map_pow, w482259, w879496, aeval_C, IntermediateField.algebraMap_apply, w727708] at h1
    exact sub_eq_zero.mp h1
  have hg' : ∀ i (e : Fin 4), D' (η (w858088 i (e.natAdd 5))) = 0 := by
    intro i e
    have h1 := fwd (dX (w858088 i (e.natAdd 5))) (w274269 _ (by norm_num)) (by
      rw [w522437]
      fin_cases e
      · show D (y (w858088 i 5)) = 0
        rw [(w491099 i).2.2.2.2.2.1]; exact (hper i).2.2.1 0
      · show D (y (w858088 i 6)) = 0
        rw [(w491099 i).2.2.2.2.2.2.1]; exact (hper i).2.2.1 1
      · show D (y (w858088 i 7)) = 0
        rw [(w491099 i).2.2.2.2.2.2.2.1]; exact (hper i).2.2.1 2
      · show D (y (w858088 i 8)) = 0
        rw [(w491099 i).2.2.2.2.2.2.2.2]; exact (hper i).2.2.1 3)
    rwa [w879496] at h1
  have w114136 : ∀ i, i ∉ J → η (w858088 i 0) * (η (w858088 i 7) * η (Sum.inr (a i)) + η (w858088 i 8)) =
      η (w858088 i 5) * η (Sum.inr (a i)) + η (w858088 i 6) := by
    intro i hi
    have h1 := fwd (w543558 (w858088 i 0) * (w543558 (w858088 i 7) * w543558 (Sum.inr (a i)) + w543558 (w858088 i 8)) -
        (w543558 (w858088 i 5) * w543558 (Sum.inr (a i)) + w543558 (w858088 i 6)))
      (w960631 (w288762 1 2 (w274269 _ le_rfl) (w423351 (w288762 1 1 (w274269 _ le_rfl) (w274269 _ le_rfl) le_rfl)
        (w274269 _ (by norm_num))) (by norm_num))
        (w423351 (w288762 1 1 (w274269 _ le_rfl) (w274269 _ le_rfl) (by norm_num)) (w274269 _ (by norm_num))))
      (by
        simp only [map_sub, map_mul, map_add, w334929, w885804, (w491099 i).1, (w491099 i).2.2.2.2.2.1, (w491099 i).2.2.2.2.2.2.1,
          (w491099 i).2.2.2.2.2.2.2.1, (w491099 i).2.2.2.2.2.2.2.2]
        rw [((hper i).2.2.2 hi).2.2]
        ring)
    simp only [map_sub, map_mul, map_add, w482259] at h1
    exact sub_eq_zero.mp h1
  have hx0 : ∀ i, i ∈ J → D' (η (w858088 i 4)) = 0 := by
    intro i hi
    obtain ⟨C0, -, w819175, -⟩ := w510821.R.w804717 D
    have w307709 : D (t i) = 0 := ((hper i).2.1).mpr hi
    have w307765 : Q i ∈ C0 := (w819175 _).mpr (by rw [(hper i).1.2.2.1, w307709, zero_mul])
    have w221876 : R i ∈ C0 := (w819175 _).mpr (by rw [(hper i).1.2.2.2, w307709, zero_mul])
    have hxm : w178212 Q R i ∈ C0 := by
      rw [w178212]
      exact div_mem (mul_mem (ofNat_mem C0 1728) (pow_mem w307765 3)) (sub_mem (pow_mem w307765 3) (pow_mem w221876 2))
    have h1 := fwd (dX (w858088 i 4)) (w274269 _ (by norm_num)) (by
      rw [w522437, (w491099 i).2.2.2.2.1]
      exact (w819175 _).mp hxm)
    rwa [w879496] at h1
  have hc := w510821.R.w025380 (f := fun i : Fin n => (Sum.inl (w858088 i 4) : w213579 n ⊕ w213579 n))
    (fun i j h => by simpa [w858088] using h) w471870
  have e1 : (w570507 ∘ fun i : Fin n => (Sum.inl (w858088 i 4) : w213579 n ⊕ w213579 n)) = fun i => η (w858088 i 4) := rfl
  have e2 : (w091238 ∘ fun i : Fin n => (Sum.inl (w858088 i 4) : w213579 n ⊕ w213579 n)) = w178212 Q R :=
    funext fun i => (w491099 i).2.2.2.2.1
  rw [e1, e2] at hc
  refine ⟨w930011, w771072, D'', fun i => η (w858088 i 0), fun i => η (w858088 i 1), fun i => η (w858088 i 2), fun i => η (w858088 i 3),
    fun o => η (Sum.inr o), a, fun i => η (w858088 i 4), hδ1.trans (w404940 n δ hδ), ?_, w706239, ?_, ?_, ?_, ?_,
    w122776, ?_, ?_, ?_⟩
  · intro z
    rw [hC z, w431364]
  · intro c
    exact (hC _).mpr (D'.map_algebraMap c)
  · refine ⟨fun G hG => ?_, fun G hd hG => ?_, hc.2.2⟩
    · have h1 := hc.1 G hG
      have h2 := (hxr (MvPolynomial.map (IntermediateField.inclusion w284538 : K →+* k) G)).mp
        (by rw [w211692.Z.w100673.w218385]; exact h1)
      rwa [w211692.Z.w100673.w218385] at h2
    · have h1 := (hxr (MvPolynomial.map (IntermediateField.inclusion w284538 : K →+* k) G)).mpr
        (by rw [w211692.Z.w100673.w218385]; exact hG)
      rw [w211692.Z.w100673.w218385] at h1
      exact hc.2.1 G (hd.trans (by omega)) h1
  · funext i
    show η (w858088 i 4) = 1728 * η (w858088 i 2) ^ 3 / (η (w858088 i 2) ^ 3 - η (w858088 i 3) ^ 2)
    rw [eq_div_iff (sub_ne_zero.mpr (w122776 i))]
    linear_combination hx' i
  · intro i hi
    rw [w431364]
    exact w850485 i hi
  · intro i
    rw [w431364]
    exact ⟨r1 i, r2 i, w080042 i⟩
  · intro i hi
    exact (hC _).mpr (hx0 i hi)
  · intro i hi
    refine ⟨((hper i).2.2.2 hi).1, ?_⟩
    have w747348 : ∀ e : Fin 4, η (w858088 i (e.natAdd 5)) ∈ IntermediateField.adjoin w771072 {η (Sum.inr (a i))} := fun e =>
      IntermediateField.algebraMap_mem _ (⟨_, (hC _).mpr (hg' i e)⟩ : w771072)
    have w583709 := IntermediateField.mem_adjoin_simple_self w771072 (η (Sum.inr (a i)))
    have ht : η (w858088 i 0) = (η (w858088 i 5) * η (Sum.inr (a i)) + η (w858088 i 6)) /
        (η (w858088 i 7) * η (Sum.inr (a i)) + η (w858088 i 8)) := eq_div_of_mul_eq (w594804 i hi) (w114136 i hi)
    show η (w858088 i 0) ∈ _
    rw [ht]
    exact div_mem (add_mem (mul_mem (w747348 0) w583709) (w747348 1)) (add_mem (mul_mem (w747348 2) w583709) (w747348 3))

theorem w625724 : w466424 → w275580 → w938007 → w364640 → w166946 := w516948 w185099

end

end w510821.C
