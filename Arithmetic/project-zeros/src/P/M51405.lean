module

public import P.M75980

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

def w357466 (P : ℕ) (v : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := fun i j => (v + P * (i : ℕ)) ^ (j : ℕ)

def w526723 (P q i : ℕ) : Polynomial ℤ :=
  ∏ j ∈ (Finset.range q).erase i, (Polynomial.X - Polynomial.C ((P : ℤ) * (j : ℕ)))

def w425212 (P q : ℕ) : Polynomial ℤ := ∏ j ∈ Finset.range q, (Polynomial.X - Polynomial.C ((P : ℤ) * (j : ℕ)))

def w762295 (q i : ℕ) : ℤ := (-1) ^ (q - 1 - i) * ((q - 1).choose i : ℤ)

theorem w756580 (i : ℕ) : ∏ j ∈ Finset.range i, ((i : ℤ) - j) = (i.factorial : ℤ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    have h : ∀ j ∈ Finset.range i, (((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) = (i : ℤ) - j := by
      intro j _; push_cast; ring
    rw [Finset.prod_congr rfl h, ih]
    push_cast; ring

theorem w503153 (i : ℕ) : ∀ q, i < q →
    ∏ j ∈ (Finset.range q).erase i, ((i : ℤ) - j) =
      (-1) ^ (q - 1 - i) * (i.factorial : ℤ) * ((q - 1 - i).factorial : ℤ) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    have : (Finset.range (i + 1)).erase i = Finset.range i := by
      rw [Finset.range_add_one, Finset.erase_insert (by simp)]
    rw [this, w756580]
    simp
  | succ q hq ih =>
    have w751579 : q ≠ i := by omega
    have : (Finset.range (q + 1)).erase i = insert q ((Finset.range q).erase i) := by
      rw [Finset.range_add_one, Finset.erase_insert_of_ne w751579]
    rw [this, Finset.prod_insert (by simp), ih]
    have h1 : q + 1 - 1 - i = (q - 1 - i) + 1 := by omega
    have h2 : q - i = (q - 1 - i) + 1 := by omega
    rw [h1, pow_succ, Nat.factorial_succ]
    have h3 : ((i : ℤ) - (q : ℕ)) = -(((q - 1 - i + 1 : ℕ) : ℤ)) := by
      rw [← h2]; push_cast [Nat.cast_sub (show i ≤ q by omega)]; ring
    rw [h3]; push_cast; ring

theorem w268204 (P : ℕ) {q i : ℕ} (hi : i < q) :
    (w526723 P q i).eval ((P : ℤ) * i) * w762295 q i = (P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) := by
  have hcard : ((Finset.range q).erase i).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]
  have w000881 : (w526723 P q i).eval ((P : ℤ) * i) = (P : ℤ) ^ (q - 1) * ∏ j ∈ (Finset.range q).erase i, ((i : ℤ) - j) := by
    rw [w526723, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [w000881, w503153 i q hi, w762295]
  have hc : (((q - 1).choose i : ℕ) : ℤ) * (i.factorial : ℤ) * ((q - 1 - i).factorial : ℤ) = ((q - 1).factorial : ℤ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i ≤ q - 1 by omega)
  have hs : ((-1 : ℤ) ^ (q - 1 - i)) * (-1) ^ (q - 1 - i) = 1 := by
    rw [← mul_pow]; simp
  calc (P : ℤ) ^ (q - 1) * ((-1) ^ (q - 1 - i) * (i.factorial : ℤ) * ((q - 1 - i).factorial : ℤ)) *
        ((-1) ^ (q - 1 - i) * ((q - 1).choose i : ℤ))
      = (P : ℤ) ^ (q - 1) * (((-1 : ℤ) ^ (q - 1 - i)) * (-1) ^ (q - 1 - i)) *
          ((((q - 1).choose i : ℕ) : ℤ) * (i.factorial : ℤ) * ((q - 1 - i).factorial : ℤ)) := by ring
    _ = (P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) := by rw [hs, hc]; ring

theorem w903840 {p : Polynomial ℤ} {q : ℕ} (h : p.natDegree < q) :
    p ∈ Polynomial.degreeLT ℤ q := by
  rw [Polynomial.mem_degreeLT]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast h)

theorem w834953 (P : ℕ) {q i : ℕ} (hi : i < q) : (w526723 P q i).natDegree < q := by
  refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
  have h : ∀ j ∈ (Finset.range q).erase i,
      (Polynomial.X - Polynomial.C ((P : ℤ) * (j : ℕ))).natDegree = 1 :=
    fun j _ => Polynomial.natDegree_X_sub_C _
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]
  omega

theorem w710848 (P : ℕ) (hP : P ≠ 0) {q : ℕ} {m : ℕ} (hm : m < q) :
    Polynomial.C ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) * Polynomial.X ^ m =
      ∑ i : Fin q, Polynomial.C (w762295 q i * ((P : ℤ) * (i : ℕ)) ^ m) * w526723 P q i := by
  classical
  have hinj : Function.Injective (fun i : Fin q => (P : ℤ) * (i : ℕ)) := by
    intro a b h
    have hP' : (P : ℤ) ≠ 0 := by exact_mod_cast hP
    have h' := mul_left_cancel₀ hP' h
    exact Fin.ext (by exact_mod_cast h')
  have hs : (Finset.univ.image (fun i : Fin q => (P : ℤ) * (i : ℕ))).card = q := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    (Finset.univ.image (fun i : Fin q => (P : ℤ) * (i : ℕ))) ?_ ?_
  · rw [hs, ← Polynomial.mem_degreeLT]
    refine Submodule.sub_mem _ ?_ ?_
    · exact w903840 (lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) hm)
    · refine Submodule.sum_mem _ fun i _ => ?_
      exact w903840
        (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (w834953 P i.2))
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Polynomial.eval_finset_sum, Finset.sum_eq_single k]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have h := w268204 P k.2
      linear_combination (-(((P : ℤ) * ((k : ℕ) : ℤ)) ^ m)) * h
    · intro i _ hik
      have h0 : (w526723 P q i).eval ((P : ℤ) * ((k : ℕ) : ℤ)) = 0 := by
        rw [w526723, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (i := (k : ℕ)) ?_ ?_
        · rw [Finset.mem_erase]
          exact ⟨fun h => hik (Fin.ext h).symm, Finset.mem_range.2 k.2⟩
        · simp
      rw [Polynomial.eval_mul, h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h

theorem w833275 (v : ℤ) {q e : ℕ} (i : Fin q) (j : Fin e) :
    (trunc ℤ q e * w741098 !![(1 : ℤ), v; 0, 1] e) i j =
      ((Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff i := by
  rw [Matrix.mul_apply]
  simp only [trunc]
  by_cases h : (i : ℕ) < e
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp [w741098, w881701]
    · intro k _ hk
      rw [if_neg, zero_mul]
      intro hik; exact hk (Fin.ext hik.symm)
    · intro hk; exact absurd (Finset.mem_univ _) hk
  · rw [Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [(Polynomial.monic_X_add_C v).natDegree_pow, Polynomial.natDegree_X_add_C]
      have := j.2
      omega
    · intro k _
      have := k.2
      rw [if_neg, zero_mul]
      omega

theorem w565020 (P : ℕ) (hP : P.Prime) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    ∃ (w167535 : Matrix (Fin q) (Fin e) ℤ) (V L : Matrix (Fin q) (Fin q) ℤ),
      w357466 P v q e = V * w167535 ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : ℤ) ∣ w167535 i j - (trunc ℤ q e * w741098 !![(1 : ℤ), v; 0, 1] e) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  classical
  haveI : Fact P.Prime := ⟨hP⟩
  have hP0 : P ≠ 0 := hP.ne_zero
  have w295639 : (w425212 P q).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have w617716 : (w425212 P q).natDegree = q := by
    rw [w425212, Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    rw [Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C _]
    simp
  have hr : ∀ j : Fin e,
      (((Polynomial.X + Polynomial.C v) ^ (j : ℕ)) %ₘ w425212 P q).natDegree < q := by
    intro j
    by_cases h0 : ((Polynomial.X + Polynomial.C v) ^ (j : ℕ)) %ₘ w425212 P q = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
      have h := Polynomial.degree_modByMonic_lt ((Polynomial.X + Polynomial.C v) ^ (j : ℕ)) w295639
      rwa [Polynomial.degree_eq_natDegree w295639.ne_zero, w617716] at h
  refine ⟨Matrix.of fun i j => (((Polynomial.X + Polynomial.C v) ^ (j : ℕ)) %ₘ w425212 P q).coeff i,
    Matrix.of fun i k => ((P : ℤ) * (i : ℕ)) ^ (k : ℕ), Matrix.of fun k i => w762295 q i * (w526723 P q i).coeff k,
    ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have hN : (w425212 P q).eval ((P : ℤ) * (i : ℕ)) = 0 := by
      rw [w425212, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 i.2) (by simp)
    have w000881 : w357466 P v q e i j =
        (((Polynomial.X + Polynomial.C v) ^ (j : ℕ)) %ₘ w425212 P q).eval ((P : ℤ) * (i : ℕ)) := by
      have h1 : w357466 P v q e i j = ((Polynomial.X + Polynomial.C v) ^ (j : ℕ)).eval ((P : ℤ) * (i : ℕ)) := by
        simp only [w357466, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [h1]
      conv_lhs => rw [← Polynomial.modByMonic_add_div ((Polynomial.X + Polynomial.C v) ^ (j : ℕ)) (w425212 P q)]
      rw [Polynomial.eval_add, Polynomial.eval_mul, hN, zero_mul, add_zero]
    rw [w000881, Polynomial.eval_eq_sum_range' (hr j),
      ← Fin.sum_univ_eq_sum_range (fun k => (((Polynomial.X + Polynomial.C v) ^ (j : ℕ)) %ₘ
        w425212 P q).coeff k * ((P : ℤ) * (i : ℕ)) ^ k) q]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · ext k m
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have h := congrArg (fun p => Polynomial.coeff p k) (w710848 P hP0 (q := q) m.2)
    simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul] at h
    calc ∑ i : Fin q, w762295 q i * (w526723 P q i).coeff k * ((P : ℤ) * (i : ℕ)) ^ (m : ℕ)
        = ∑ i : Fin q, w762295 q i * ((P : ℤ) * (i : ℕ)) ^ (m : ℕ) * (w526723 P q i).coeff k :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = if (k : ℕ) = (m : ℕ) then (P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) else 0 := by
          rw [h.symm, Polynomial.coeff_X_pow]; split_ifs <;> simp
      _ = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (if k = m then (1 : ℤ) else 0) := by
          by_cases w815056 : k = m <;> simp [w815056, Fin.val_inj]
  · intro i j
    rw [w833275]
    simp only [Matrix.of_apply]
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have w236949 : (w425212 P q).map (Int.castRingHom (ZMod P)) = Polynomial.X ^ q := by
      rw [w425212, Polynomial.map_prod]
      simp
    have e1 : ((((Polynomial.X + Polynomial.C v) ^ (j : ℕ)) %ₘ w425212 P q).map
        (Int.castRingHom (ZMod P))).coeff i =
        (((Polynomial.X + Polynomial.C v) ^ (j : ℕ)).map (Int.castRingHom (ZMod P))).coeff i := by
      rw [Polynomial.map_modByMonic _ w295639, w236949]
      have hd := congrArg (fun p => Polynomial.coeff p (i : ℕ)) (Polynomial.modByMonic_add_div
        (((Polynomial.X + Polynomial.C v) ^ (j : ℕ)).map (Int.castRingHom (ZMod P))) (Polynomial.X ^ q))
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (not_le.2 i.2), add_zero] at hd
      exact hd
    simp only [Polynomial.coeff_map, eq_intCast] at e1
    exact e1.symm
  · rw [padicValNat.mul (pow_ne_zero _ hP0) (Nat.factorial_ne_zero _), padicValNat.prime_pow]
    have h1 := sub_one_mul_padicValNat_factorial (p := P) (q - 1)
    have h2 : 1 ≤ P - 1 := by have := hP.two_le; omega
    have h3 : padicValNat P (q - 1).factorial ≤ q - 1 :=
      calc padicValNat P (q - 1).factorial ≤ (P - 1) * padicValNat P (q - 1).factorial :=
            Nat.le_mul_of_pos_left _ h2
        _ = q - 1 - (P.digits (q - 1)).sum := h1
        _ ≤ q - 1 := Nat.sub_le _ _
    omega

end w883580
