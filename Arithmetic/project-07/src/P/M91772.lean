module
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

namespace w387988

noncomputable def w072594 {ι R : Type} [Fintype ι] [CommRing R] (E : Finset (Equiv.Perm ι))
    (y : ι → R) : MvPolynomial (Option ι) R :=
  ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))

section Gauss

variable {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))

private def w798991 : Subring Ω where
  carrier := {x | 0 ≤ ν x}
  mul_mem' {x y} hx hy := by
    change 0 ≤ ν (x * y)
    rw [ν.map_mul]
    exact add_nonneg hx hy
  one_mem' := (ν.map_one).ge
  add_mem' {x y} hx hy := le_trans (le_min hx hy) (ν.map_add x y)
  zero_mem' := by
    change 0 ≤ ν 0
    rw [ν.map_zero]
    exact le_top
  neg_mem' {x} hx := by
    change 0 ≤ ν (-x)
    rw [ν.map_neg]
    exact hx

private lemma w620159 (x : w798991 ν) : 0 ≤ ν (x : Ω) := x.2

private def w129029 : Ideal (w798991 ν) where
  carrier := {x | 0 < ν (x : Ω)}
  add_mem' {x y} hx hy := by
    change 0 < ν ((x : Ω) + y)
    exact lt_of_lt_of_le (lt_min hx hy) (ν.map_add _ _)
  zero_mem' := by
    change 0 < ν ((0 : w798991 ν) : Ω)
    simp
  smul_mem' c x hx := by
    change 0 < ν ((c : Ω) * x)
    rw [ν.map_mul]
    exact lt_of_lt_of_le hx (le_add_of_nonneg_left (w620159 ν c))

private lemma w191408 : (w129029 ν).IsPrime where
  ne_top' h := by
    have h1 : (1 : w798991 ν) ∈ w129029 ν := h ▸ Submodule.mem_top
    change 0 < ν ((1 : w798991 ν) : Ω) at h1
    simp at h1
  mem_or_mem' {x y} hxy := by
    by_contra hn
    rcases not_or.1 hn with ⟨hx, hy⟩
    change ¬ 0 < ν (x : Ω) at hx
    change ¬ 0 < ν (y : Ω) at hy
    change 0 < ν ((x : Ω) * y) at hxy
    have hx0 : ν (x : Ω) = 0 := le_antisymm (not_lt.1 hx) (w620159 ν x)
    have hy0 : ν (y : Ω) = 0 := le_antisymm (not_lt.1 hy) (w620159 ν y)
    rw [ν.map_mul, hx0, hy0, add_zero] at hxy
    exact lt_irrefl _ hxy

private lemma w942452 {κ ι : Type} (D : MvPolynomial κ Ω)
    (σ : κ → MvPolynomial ι (w798991 ν)) {Λ : WithTop ℝ} (hD : ∀ m, Λ ≤ ν (D.coeff m))
    (m : ι →₀ ℕ) :
    Λ ≤ ν ((MvPolynomial.eval₂Hom MvPolynomial.C
      (fun k => MvPolynomial.map (w798991 ν).subtype (σ k)) D).coeff m) := by
  have key : ∀ (s : κ →₀ ℕ) (c : Ω),
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun k => MvPolynomial.map (w798991 ν).subtype (σ k)) (MvPolynomial.monomial s c) =
      MvPolynomial.C c * MvPolynomial.map (w798991 ν).subtype
        (MvPolynomial.eval₂Hom MvPolynomial.C σ (MvPolynomial.monomial s 1)) := by
    intro s c
    simp [MvPolynomial.eval₂_monomial, map_finsuppProd, map_pow]
  rw [MvPolynomial.as_sum D, map_sum, MvPolynomial.coeff_sum]
  refine ν.map_le_sum fun s _ => ?_
  rw [key, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, ν.map_mul]
  calc Λ = Λ + 0 := (add_zero Λ).symm
    _ ≤ _ := add_le_add (hD s) (w620159 ν _)

private lemma w883708 {R : ℝ} {q : WithTop ℝ} (h : (R : WithTop ℝ) ≤ R + q) :
    0 ≤ q := by
  induction q using WithTop.recTopCoe with
  | top => exact le_top
  | coe s =>
    have h' : (R : WithTop ℝ) ≤ ((R + s : ℝ) : WithTop ℝ) := by exact_mod_cast h
    have h'' : R ≤ R + s := WithTop.coe_le_coe.1 h'
    exact_mod_cast (show (0 : ℝ) ≤ s by linarith)

private lemma w013297 {ι P : Type} [Fintype ι] {E : Finset P}
    (hE : E.Nonempty) (d : P → ι → Ω) {Λ : ℝ}
    (h : ∀ m, (Λ : WithTop ℝ) ≤
      ν ((∏ e ∈ E, ∑ a, MvPolynomial.X a * MvPolynomial.C (d e a)).coeff m)) :
    ∃ e ∈ E, ∀ a, ((Λ / E.card : ℝ) : WithTop ℝ) ≤ ν (d e a) := by
  classical
  by_contra w713276
  push Not at w713276
  obtain ⟨e₁, he₁⟩ := hE
  have : Nonempty ι := ⟨(w713276 e₁ he₁).choose⟩
  have w159613 : ∀ e ∈ E, ∃ a, ν (d e a) < ((Λ / E.card : ℝ) : WithTop ℝ) ∧
      ∀ b, ν (d e a) ≤ ν (d e b) := by
    intro e he
    obtain ⟨a₀, ha₀⟩ := w713276 e he
    obtain ⟨a, -, ha⟩ :=
      Finset.exists_min_image Finset.univ (fun b => ν (d e b)) Finset.univ_nonempty
    exact ⟨a, lt_of_le_of_lt (ha a₀ (Finset.mem_univ _)) ha₀, fun b => ha b (Finset.mem_univ _)⟩
  choose! A hA using w159613
  set c : P → Ω := fun e => d e (A e) with hc
  have hc0 : ∀ e ∈ E, c e ≠ 0 := fun e he h0 => by
    have hlt := (hA e he).1
    rw [show d e (A e) = 0 from h0, ν.map_zero] at hlt
    exact not_top_lt hlt
  have hR : ∀ e ∈ E, ∃ r : ℝ, (r : WithTop ℝ) = ν (c e) :=
    fun e he => WithTop.ne_top_iff_exists.1 ((ν.ne_top_iff).2 (hc0 e he))
  choose! R hR using hR
  have hq : ∀ e ∈ E, ∀ a, 0 ≤ ν (d e a / c e) := by
    intro e he a
    refine w883708 (R := R e) ?_
    rw [hR e he, ← ν.map_mul, mul_div_assoc', mul_div_cancel_left₀ _ (hc0 e he)]
    exact (hA e he).2 a
  let O := w798991 ν
  let w741447 : P → ι → O := fun e a => if he : e ∈ E then ⟨d e a / c e, hq e he a⟩ else 0
  let ℓ : P → MvPolynomial ι O := fun e => ∑ a, MvPolynomial.X a * MvPolynomial.C (w741447 e a)
  have hfac : ∏ e ∈ E, ∑ a, MvPolynomial.X a * MvPolynomial.C (d e a) =
      MvPolynomial.C (∏ e ∈ E, c e) * MvPolynomial.map O.subtype (∏ e ∈ E, ℓ e) := by
    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he => ?_
    simp only [ℓ, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w741447, he, ↓reduceDIte, Subring.coe_subtype]
    rw [mul_left_comm, ← map_mul, mul_div_assoc', mul_div_cancel_left₀ _ (hc0 e he)]
  have := w191408 ν
  let red := Ideal.Quotient.mk (w129029 ν)
  have hℓ : ∀ e ∈ E, MvPolynomial.map red (ℓ e) ≠ 0 := by
    intro e he h0
    have h1 := congrArg
      (MvPolynomial.eval fun b => if b = A e then (1 : O ⧸ w129029 ν) else 0) h0
    simp only [ℓ, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, MvPolynomial.eval_X,
      MvPolynomial.eval_C, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, map_zero] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.1 h1
    change 0 < ν ((w741447 e (A e) : O) : Ω) at h2
    simp only [w741447, he, ↓reduceDIte] at h2
    rw [show d e (A e) / c e = 1 from div_self (hc0 e he), ν.map_one] at h2
    exact lt_irrefl _ h2
  have w183632 : MvPolynomial.map red (∏ e ∈ E, ℓ e) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 hℓ
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 w183632
  rw [MvPolynomial.coeff_map] at hm
  have hunit : ν (((∏ e ∈ E, ℓ e).coeff m : O) : Ω) = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => hm ?_) (w620159 ν _)
    exact Ideal.Quotient.eq_zero_iff_mem.2 hlt
  have hsum : ∀ s ⊆ E, ν (∏ e ∈ s, c e) = ((∑ e ∈ s, R e : ℝ) : WithTop ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert b s hb ih =>
      intro hs
      rw [Finset.prod_insert hb, Finset.sum_insert hb, ν.map_mul, ih ((Finset.subset_insert _ _).trans hs),
        ← hR b (hs (Finset.mem_insert_self _ _)), WithTop.coe_add]
  have hΛ := h m
  rw [hfac, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, ν.map_mul, Subring.coe_subtype,
    hunit, add_zero, hsum E subset_rfl] at hΛ
  have w827815 : Λ ≤ ∑ e ∈ E, R e := WithTop.coe_le_coe.1 hΛ
  have hlt : ∑ e ∈ E, R e < ∑ e ∈ E, Λ / E.card := by
    refine Finset.sum_lt_sum_of_nonempty ⟨e₁, he₁⟩ fun e he => ?_
    have h1 := lt_of_le_of_lt ((hA e he).2 (A e)) (hA e he).1
    rw [← hR e he] at h1
    exact WithTop.coe_lt_coe.1 h1
  have hcard : (E.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨e₁, he₁⟩).ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard] at hlt
  linarith

private lemma w094111 {ι : Type} [Fintype ι]
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) {w x : ι → Ω} (hw : ∀ a, 0 ≤ ν (w a)) {Λ : ℝ}
    (h : ∀ m, (Λ : WithTop ℝ) ≤
      ν ((w072594 E x).coeff m - (w072594 E w).coeff m)) :
    ∃ e ∈ E, ∀ a, ((Λ / E.card : ℝ) : WithTop ℝ) ≤ ν (w a - x (e a)) := by
  let O := w798991 ν
  let σ : Option ι → MvPolynomial ι O := fun o =>
    o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (⟨w a, hw a⟩ : O)) MvPolynomial.X
  have w000881 : ∀ x : ι → Ω, MvPolynomial.eval₂Hom MvPolynomial.C
      (fun k => MvPolynomial.map O.subtype (σ k)) (w072594 E x) =
      ∏ e ∈ E, ∑ a, MvPolynomial.X a * MvPolynomial.C (w a - x (e a)) := by
    intro x
    simp only [w072594, map_prod, map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, σ, Option.elim, MvPolynomial.map_X, MvPolynomial.map_C,
      Subring.coe_subtype]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    simp [mul_sub]
  have hD := w942452 ν (w072594 E x - w072594 E w) σ
    (Λ := (Λ : WithTop ℝ)) (fun m => by rw [MvPolynomial.coeff_sub]; exact h m)
  have h0 : ∏ e ∈ E, ∑ a, MvPolynomial.X a * MvPolynomial.C (w a - w (e a)) = 0 :=
    Finset.prod_eq_zero hE (by simp)
  rw [map_sub, w000881 x, w000881 w, h0, sub_zero] at hD
  exact w013297 ν ⟨1, hE⟩ (fun e a => w a - x (e a)) hD

end Gauss

theorem w821130 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {ι : Type} [Fintype ι] {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) {y z : ι → Ω}
    (hz : ∀ a, 0 ≤ ν (z a)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ m, ((Λ : ℝ) : WithTop ℝ) ≤
      ν ((w072594 E y).coeff m - (w072594 E z).coeff m)) :
    ∃ e ∈ E, ∀ a, ((Λ / E.card : ℝ) : WithTop ℝ) ≤ ν (y a - z (e a)) := by
  have w126733 : (0 : WithTop ℝ) ≤ ((Λ / E.card : ℝ) : WithTop ℝ) := by
    exact_mod_cast div_nonneg hΛ (Nat.cast_nonneg _)
  obtain ⟨e₀, -, he₀⟩ := w094111 ν hE hz h
  have hy : ∀ a, 0 ≤ ν (y a) := by
    intro a
    have e1 : y a = z (e₀.symm a) - (z (e₀.symm a) - y (e₀ (e₀.symm a))) := by simp
    rw [e1]
    exact le_trans (le_min (hz _) (w126733.trans (he₀ _))) (ν.map_sub _ _)
  exact w094111 ν hE hy fun m => by
    rw [ν.map_sub_swap]
    exact h m

end w387988
