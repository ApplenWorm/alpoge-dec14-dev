module
public import P.M76318
public import P.M46276
public import P.M19267

@[expose] public section

noncomputable section

namespace w387988.w703637

open Finset

variable {n : ℕ}

private lemma w822773 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma w976970 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    w019881 F q ≤ q ^ n := by
  unfold w019881
  rw [← w822773 q]
  exact card_filter_le _ _

private lemma w721184 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ w008802 F k p := by
  unfold w008802
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (w019881 F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := w976970 F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma w202274 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ w659851 F k z :=
  prod_nonneg fun _ hp => w721184 F k (mem_filter.1 hp).2

private lemma w761634 (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma w072466 (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply w761634
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private def w768939 (k w : ℕ) : ℕ := ∏ p ∈ (range (w + 1)).filter Nat.Prime, p ^ k

private lemma w241790 (k w : ℕ) : 0 < w768939 k w :=
  prod_pos fun _ hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _

private def w719103 (F : MvPolynomial (Fin n) ℤ) (k w : ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ p ∈ (range (w + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F

open scoped Classical in
private lemma w787122 (F : MvPolynomial (Fin n) ℤ) (k w : ℕ)
    (a b : Fin n → ℤ) (L : ℝ) (hL : 0 < L) (w910240 : ∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) :
    |(#{x ∈ Icc a b | w719103 F k w x} : ℝ) -
        w659851 F k w * #(Icc a b)| ≤
      2 * n * w768939 k w / L * #(Icc a b) := by
  have w332728 := w241790 k w
  have w669846 : ∀ (x : Fin n → ℤ) (i : Fin n),
      w719103 F k w (x + Pi.single i (w768939 k w : ℤ)) ↔
        w719103 F k w x := by
    intro x i
    refine forall₂_congr fun _ hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (w072466 F (w768939 k w : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (w768939 k w : ℤ) - 1) |
      w719103 F k w x} : ℝ) =
      (w768939 k w : ℝ) ^ n * w659851 F k w := by
    unfold w719103 w768939
    convert w232262 n F k w
  have w398051 : (0 : ℝ) < (w768939 k w : ℝ) ^ n := pow_pos (by exact_mod_cast w332728) n
  have w460165 := w861326 n _ _ w332728 w669846 a b L hL w910240
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ w398051.ne', mul_comm (#(Icc a b) : ℝ)] at w460165
  exact w460165

open scoped Classical in
private lemma w918261 (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ} (hk : 2 ≤ k)
    (a b : Fin n → ℤ) :
    #{x ∈ Icc a b | w719103 F k z x} ≤
      #{x ∈ Icc a b | w719103 F k w x} + w384475 F z a b := by
  unfold w384475
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  obtain ⟨hxB, hxz⟩ := hx
  by_cases hxw : w719103 F k w x
  · exact Or.inl ⟨hxB, hxw⟩
  · refine Or.inr ⟨hxB, ?_⟩
    unfold w719103 at hxw hxz
    push Not at hxw
    obtain ⟨p, hp, hd⟩ := hxw
    obtain ⟨w683248, hpp⟩ := mem_filter.1 hp
    refine ⟨p, hpp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
    by_contra hpz
    push Not at hpz
    exact hxz p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hpp⟩) hd

private lemma w730193 {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : η ≤ 1) :
    w915541 (L : ℝ) η (0 : Fin n → ℤ) (fun _ => (L : ℤ)) := by
  intro i
  have w831488 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by simp, by simp, ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le w831488 hη
  rw [Real.rpow_one] at h
  simpa using h

private lemma w900198 (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ}
    (hk : 2 ≤ k) {δ η X₁ : ℝ} (hη : η ≤ 1)
    (hT : ∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, w915541 X η lo hi →
      (w384475 F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) :
    w659851 F k z - w659851 F k w ≤ δ := by
  classical
  by_contra hlt
  push Not at hlt
  set ε := w659851 F k z - w659851 F k w - δ with w657258
  have hε : 0 < ε := by linarith
  set M : ℝ := 2 * n * w768939 k z + 2 * n * w768939 k w with hM
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max X₁ 1) (M / ε))
  have w831488 : (1 : ℝ) < L := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have w898405 : X₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL.le
  have w944725 : M / ε < L := lt_of_le_of_lt (le_max_right _ _) hL
  have w445726 : (0 : ℝ) < L := by linarith
  have w452441 : 1 ≤ L := by exact_mod_cast w831488.le
  have w910240 : ∀ i : Fin n, (L : ℝ) ≤ ((((fun _ => (L : ℤ)) : Fin n → ℤ) i -
      (0 : Fin n → ℤ) i : ℤ) : ℝ) := by
    intro i
    simp
  have w279884 := abs_le.1 (w787122 F k z 0 (fun _ => (L : ℤ)) L w445726 w910240)
  have w088162 := abs_le.1 (w787122 F k w 0 (fun _ => (L : ℤ)) L w445726 w910240)
  have w762939 := hT L w898405 0 (fun _ => (L : ℤ)) (w730193 w452441 hη)
  have hC : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | w719103 F k z x} : ℝ) ≤
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | w719103 F k w x} +
        w384475 F z 0 (fun _ => (L : ℤ)) := by
    exact_mod_cast w918261 F hk 0 (fun _ => (L : ℤ))
  have w128625 : (0 : ℝ) < #(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) := by
    have : (Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))).Nonempty :=
      nonempty_Icc.2 fun i => by simp
    exact_mod_cast this.card_pos
  set N : ℝ := ((#(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) : ℕ) : ℝ)
  have w036682 : ε * N ≤ M / L * N := by
    have e : M / L * N = 2 * n * w768939 k z / L * N + 2 * n * w768939 k w / L * N := by
      rw [hM]
      ring
    rw [e, w657258]
    linarith
  have h1 : ε ≤ M / L := le_of_mul_le_mul_right w036682 w128625
  have h2 : M < L * ε := (div_lt_iff₀ hε).1 w944725
  have h3 : M / L < ε := (div_lt_iff₀ w445726).2 (by linarith)
  linarith

theorem w257338 : w558360 := by
  intro n F k z δ η X₁ hk _ w387727 hT
  have hbdd : BddBelow (Set.range fun w => w659851 F k w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact w202274 F k w⟩
  have w800715 : w659851 F k z - δ ≤ w491412 F k := by
    unfold w491412
    refine le_ciInf fun w => ?_
    have h := w900198 F (w := w) hk w387727 hT
    linarith
  have w974735 : w491412 F k ≤ w659851 F k z := ciInf_le hbdd z
  exact ⟨by linarith, by linarith⟩

end w387988.w703637
