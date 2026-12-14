import P.M80614
import P.M50092
import P.M14500
import P.M93981

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)

section Weights

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ} (ω : w439130.v896959.v574918 r × Fin d → ℝ)

private theorem w786542 (x : w439130.v896959.v574918 r × Fin d) :
    w199037 p (w463384 d r m) K (X x) ∈ w271546 p (w463384 d r m) K ω (ω x) := by
  rw [w199037, aeval_X, w711854.w181528 (dep := w463384 d r m) (l := x)
    (Nat.succ_pos m), X_pow_eq_monomial, w271546, monomial_mem_restrictSupport]
  left
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  change v957260 p ω (Finsupp.single _ _) ≤ ω x
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
  simp only [w269440, w711854.v538665, w463384, Nat.add_sub_cancel, zero_add, pow_one,
    Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

private theorem w812951 {M : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) (ha : ω (w439130.v896959.v574918.a, i) ≤ M) (hc : ω
        (w439130.v896959.v574918.c, i) ≤ M) :
    w199037 p (w463384 d r m) K (w298893 K d r h i) ∈
      w271546 p (w463384 d r m) K ω (δ * M) := by
  have hX (x) (hx : ω x ≤ M) := w282860 (w786542 (p := p) (K := K) (m := m) ω x) hx
  rw [w298893, ← AlgHom.comp_apply]
  refine w280786 _ (fun k => ?_) hh
  fin_cases k
  · simpa using hX _ ha
  · simpa using Submodule.sub_mem _ (hX _ hc) (hX _ ha)

private theorem w019503 (κ δ : ℕ) (i : Fin d) :
    w199037 p (w463384 d r m) K (w026800 K d r κ δ i) ∈
      w271546 p (w463384 d r m) K ω (δ * ω (w439130.v896959.v574918.c, i) + w687989 d κ i *
        (ω (w439130.v896959.v574918.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (w439130.v896959.v574918.c, i'))) :=
            by
  have hX (x) := w786542 (p := p) (K := K) (m := m) ω x
  simp only [w026800, map_mul, map_pow, map_prod]
  convert w294710 (w294710 (w539713 (hX _) δ) (w539713 (hX _) _))
    (w539713 (w923681 _ _ _
        fun i' _ => hX (w439130.v896959.v574918.c, i')) (w687989 d κ i)) using 2
  ring

private theorem w443892 {M E : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (κ j : ℕ) (w080892 : j ≤ d) (ha : ∀ i, ω (w439130.v896959.v574918.a, i) ≤ M)
    (hc : ∀ i, ω (w439130.v896959.v574918.c, i) ≤ M)
    (hE : ∀ i, ω (w439130.v896959.v574918.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (w439130.v896959.v574918.c,
        i') ≤ E) :
    w199037 p (w463384 d r m) K (w249105 K d r h κ δ j) ∈
      w271546 p (w463384 d r m) K ω
        (d * δ * M + E * ∑ k ∈ Finset.range j, (w439130.v896959.w354531 d κ (k + 1) : ℝ)) := by
  rw [w249105, map_mul, map_prod, map_prod]
  refine w282860 (w294710
    (w923681 _ _ (fun _ => δ * M) fun i _ => w812951 ω hh i (ha i) (hc i))
    (w923681 _ _ (fun i => δ * M + w687989 d κ i * E) fun i _ =>
      w282860 (w019503 ω κ δ i) (by gcongr; exacts [hc i, hE i]))) ?_
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j),
      (w687989 d κ i : ℝ) * E = E * ∑ k ∈ Finset.range j, (w439130.v896959.w354531 d κ (k + 1) : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    congr 1
    refine (Fin.sum_univ_eq_sum_range
      (fun k => if k < j then (w439130.v896959.w354531 d κ (k + 1) : ℝ) else 0) d).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d => j ≤ (i : ℕ))
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have w439582 : ((Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ)).card : ℝ) +
      (Finset.univ.filter fun i : Fin d => (i : ℕ) < j).card = d := by exact_mod_cast hcard
  apply le_of_eq
  linear_combination (δ * M) * w439582

end Weights

private theorem w638668 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ ∑ i ∈ Finset.univ.erase j, g i := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm' fun i j => by simp [ne_comm]

theorem w480970 (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (p : ℕ) [Fact p.Prime]
    (h : MvPolynomial (Fin 2) (w702044 p)) (δ : ℕ) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (τ : w439130.v896959.v574918 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) (hj1 : 1 ≤ j) (w080892 : j ≤ d) :
    w199037 p (w463384 d r m) _ (w249105 (w702044 p) d r h κ δ j) ∈
            w271546 p (w463384 d r m) _ 1 (w439130.v896959.w500368 d r s l m κ : ℝ) ∧
      w199037 p (w463384 d r m) _ (w249105 (w702044 p) d r h κ δ j) ∈
        w271546 p (w463384 d r m) _ (fun x => τ x.1) (w439130.v896959.w868153 d r s l m κ τ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have w553790 (c : ℝ) (i : Fin d) : ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
  constructor
  · refine w282860 (w443892 (M := 1) (E := d) 1 hh κ (j + 1) w080892
      (fun _ => le_rfl) (fun _ => le_rfl) fun i => by simp [w553790]) ?_
    have h1 := w652662 hd κ (j + 1)
    have h2 := w943519 hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := w146035 hd κ d
    have h4 : 2 * w439130.v896959.w354531 d κ (d + 1) ≤ w439130.v896959.w500368 d r s l m κ := by
      have : 2 ≤ 100 * d * r ^ 4 := by nlinarith [Nat.one_le_pow 4 r (by omega)]
      calc 2 * w439130.v896959.w354531 d κ (d + 1) ≤ 100 * d * r ^ 4 * w439130.v896959.w354531 d κ (d + 1) :=
          Nat.mul_le_mul_right _ this
        _ ≤ w439130.v896959.w500368 d r s l m κ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : d * δ + d * ∑ k ∈ Finset.range (j + 1), w439130.v896959.w354531 d κ (k + 1) ≤ w439130.v896959.w500368 d r s l
        m κ := by
      nlinarith [Nat.mul_le_mul_left d hδ]
    rw [mul_one]
    exact_mod_cast this
  · have hM : 0 ≤ max (τ w439130.v896959.v574918.a) (max (τ w439130.v896959.v574918.b) (τ w439130.v896959.v574918.c)) := (hτ
      _).trans (le_max_left _ _)
    refine w282860 (w443892 (M := max (τ w439130.v896959.v574918.a) (max (τ
        w439130.v896959.v574918.b) (τ w439130.v896959.v574918.c)))
      (E := (d - 1) * τ w439130.v896959.v574918.c + τ w439130.v896959.v574918.m) (fun x => τ x.1) hh
      κ (j + 1) w080892 (fun _ => le_max_left _ _)
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      fun i => by simp [w553790]; linarith) ?_
    rw [w439130.v896959.w868153]
    gcongr

theorem w998526 (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K) :
    w249105 K d r h κ δ d =
      ∏ i, X (w439130.v896959.v574918.c, i) ^ w231380 d κ δ i * X (w439130.v896959.v574918.m, i) ^
          w423997 d κ i := by
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_le.2 i.isLt
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [w249105, h0, h1, Finset.prod_empty, one_mul, w026800, w231380,
    w423997, Finset.prod_mul_distrib, pow_add, w638668]
  ring

end w403962.w278415
