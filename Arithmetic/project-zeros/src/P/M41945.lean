module

public import P.M06834
public import P.M47436
public import P.M50673

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial
open scoped ENNReal

variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w968108 (ℓ : Nat.Primes) {P : Matrix κ ι ℤ} (hP : Function.Injective P.mulVec)
    {S S' : A.M.Sub ι} (h : S' ≤ S) : A.w546686 ℓ P S' ≤ A.w546686 ℓ P S := by
  classical
  have w441061 : S ⊓ v747052.Sub.v663963 (w837720 ℚ P) ⊥ = ⊥ := by
    have hb : A.w199037 ℓ (S ⊓ v747052.Sub.v663963 (w837720 ℚ P) ⊥) = ⊥ := by
      rw [v746865.w178566 ℓ P S]
      exact w357961.w257410.w603125 A ℓ hP (A.w087250 ℓ S).1.1
    have hlg : w322504.w553964 (S ⊓ v747052.Sub.v663963 (w837720 ℚ P) ⊥) = 0 := by
      rw [← (A.w087250 ℓ _).2, hb]
      exact ((A.pl ℓ).T.w762388 (ι := ι)).2
    by_contra w713276
    have hlt := w322504.w367611 (bot_lt_iff_ne_bot.mpr w713276)
    rw [w322504.w629957, hlg] at hlt
    exact lt_irrefl _ hlt
  have hS : S ⊓ (S' ⊔ v747052.Sub.v663963 (w837720 ℚ P) ⊥) = S' := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm, w441061, sup_bot_eq]
  have key : (A.w199037 ℓ S).map P ⊓ A.w199037 ℓ (S'.map (w837720 ℚ P)) = (A.w199037 ℓ S').map P := by
    rw [← v747052.Sub.w394889, ← A.w373948 ℓ P S (S'.map (w837720 ℚ P)), v747052.Sub.v466605, hS]
  have hm : A.w199037 ℓ (S'.map (w837720 ℚ P)) ≤ A.w199037 ℓ (S.map (w837720 ℚ P)) :=
    (A.w199037 ℓ).monotone (v747052.Sub.v146988 _ h)
  have hle := w924590.w800780 _ (A.w199037 ℓ (S.map (w837720 ℚ P))) ((A.w199037 ℓ S).map P)
    (A.w199037 ℓ (S'.map (w837720 ℚ P)))
  rw [inf_eq_right.mpr hm, key] at hle
  exact hle

theorem w910595 (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (w513829 : (J.map (w837720 ℚ (w165934 (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.w199037 ℓ J) ((A.w199037 ℓ J).map (w165934 f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * w322504.w553964 J) :=
  Loc.w139252.w435838 ℓ w513829 hf

theorem w264220 (T : v556251) {I J : T.Sub ι} (hI : I ∈ T.C ι) (w513829 : J ∈ T.C ι) (h : I ≤ J) (e : ℕ) :
    T.rel J (I ⊔ T.w857491 e J) ≤ e * T.rel J (I ⊔ T.w857491 1 J) := by
  classical
  induction e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [T.w033000 w513829, sup_eq_right.mpr h]
    exact T.w644840 le_rfl
  | succ n ih =>
    push_cast
    have hle : I ⊔ T.w857491 ((n : ℝ) + 1) J ≤ I ⊔ T.w857491 (n : ℝ) J :=
      sup_le_sup_left (T.w884251 (by linarith) w513829) I
    have w815212 : I ⊔ T.w857491 (n : ℝ) J ≤ J := sup_le h (T.w181628 _ (Nat.cast_nonneg n) J w513829)
    rw [T.rel_add hle w815212]
    have e1 : T.rel (I ⊔ T.w857491 (n : ℝ) J) (I ⊔ T.w857491 ((n : ℝ) + 1) J) =
        T.rel (T.w857491 (n : ℝ) J) (I ⊔ T.w857491 ((n : ℝ) + 1) J) := by
      have e0 := T.rel_map (1 : Matrix ι ι ℤ) (T.w857491 (n : ℝ) J) (I ⊔ T.w857491 ((n : ℝ) + 1) J)
      rw [v747052.Sub.v117787, v747052.Sub.w814341] at e0
      rw [← e0]
      congr 1
      exact le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) (sup_le le_sup_right hle)
    have w683248 : T.w857491 (n : ℝ) (I ⊔ T.w857491 1 J) ≤ I ⊔ T.w857491 ((n : ℝ) + 1) J := by
      rw [T.w268126 _ hI (T.w647272 1 J w513829), ← T.w571527 _ _ w513829]
      exact sup_le_sup_right (T.w181628 _ (Nat.cast_nonneg n) I hI) _
    have step : T.rel (I ⊔ T.w857491 (n : ℝ) J) (I ⊔ T.w857491 ((n : ℝ) + 1) J) ≤ T.rel J (I ⊔ T.w857491 1 J) := by
      rw [e1, ← T.w530617 (n : ℝ) w513829 (Sublattice.sup_mem hI (T.w647272 1 J w513829))]
      calc T.rel (T.w857491 (n : ℝ) J) (I ⊔ T.w857491 ((n : ℝ) + 1) J)
          ≤ T.rel (T.w857491 (n : ℝ) J) (T.w857491 (n : ℝ) (I ⊔ T.w857491 1 J)) +
            T.rel (T.w857491 (n : ℝ) (I ⊔ T.w857491 1 J)) (I ⊔ T.w857491 ((n : ℝ) + 1) J) := w924590.w668624 _ _ _ _
        _ = T.rel (T.w857491 (n : ℝ) J) (T.w857491 (n : ℝ) (I ⊔ T.w857491 1 J)) := by rw [T.w644840 w683248, add_zero]
    calc T.rel J (I ⊔ T.w857491 (n : ℝ) J) + T.rel (I ⊔ T.w857491 (n : ℝ) J) (I ⊔ T.w857491 ((n : ℝ) + 1) J)
        ≤ n * T.rel J (I ⊔ T.w857491 1 J) + T.rel J (I ⊔ T.w857491 1 J) := add_le_add ih step
      _ = ((n : ℝ≥0∞) + 1) * T.rel J (I ⊔ T.w857491 1 J) := by ring

theorem w460342 (T : v556251) {I J : T.Sub ι} (hI : T.v229830 I) (w513829 : T.v229830 J) (h : I ≤ J) :
    T.rel J (I ⊔ T.w857491 1 J) = ENNReal.ofReal (T.v857391 J - T.v857391 I) := by
  classical
  have hJ1 := w513829.w530617 (t := 1) zero_le_one
  have hI1 := hI.w530617 (t := 1) zero_le_one
  rw [one_mul] at hJ1 hI1
  have w081924 := T.rel_add (le_sup_right : T.w857491 1 J ≤ I ⊔ T.w857491 1 J) (sup_le h (T.w181628 1 zero_le_one J w513829.1))
  have e2 : T.rel (I ⊔ T.w857491 1 J) (T.w857491 1 J) = T.rel I (T.w857491 1 I) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.w857491 1 J)
    rw [v747052.Sub.v117787, v747052.Sub.w814341] at e0
    rw [e0, ← T.w961613 I (T.w857491 1 J)]
    congr 1
    rw [← w513829.2.2 1 zero_le_one, ← hI.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2, hI1] at w081924
  have hrk : 0 ≤ T.v857391 I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hrk, w081924, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem w014718 (T : v556251) {I J : T.Sub ι} (hI : I ∈ T.C ι) (w513829 : T.v229830 J) (h : I ≤ J) :
    T.rel J (I ⊔ T.w857491 1 J) = ENNReal.ofReal (T.v857391 J - T.v857391 I) := by
  classical
  have hJ1 := w513829.w530617 (t := 1) zero_le_one
  rw [one_mul] at hJ1
  have w081924 := T.rel_add (le_sup_right : T.w857491 1 J ≤ I ⊔ T.w857491 1 J) (sup_le h (T.w181628 1 zero_le_one J w513829.1))
  have e2 : T.rel (I ⊔ T.w857491 1 J) (T.w857491 1 J) = T.rel I (T.w857491 1 (T.o.pow ι)) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.w857491 1 J)
    rw [v747052.Sub.v117787, v747052.Sub.w814341] at e0
    rw [e0, ← T.w961613 I (T.w857491 1 J), ← T.w961613 I (T.w857491 1 (T.o.pow ι))]
    congr 1
    rw [← w513829.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2] at w081924
  have w713276 : T.rel I (T.w857491 1 (T.o.pow ι)) ≠ ⊤ := fun ht =>
    ENNReal.ofReal_ne_top (w081924.trans (by rw [ht]; exact add_top _))
  have hrk : ENNReal.ofReal (T.v857391 I) = T.rel I (T.w857491 1 (T.o.pow ι)) := ENNReal.ofReal_toReal w713276
  have w426728 : 0 ≤ T.v857391 I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ w426728, w081924, hrk, ENNReal.add_sub_cancel_right w713276]

theorem w471872 {σ : Type} [Fintype σ] (w396367 : σ → ℤ) (hd : ∀ s, w396367 s ≠ 0) (n : σ → ℕ)
    (b : ℕ) : ∃ f' : ℤ[X], ∀ i < b,
      ((∏ s, (Polynomial.X + Polynomial.C (w396367 s)) ^ n s) * f').coeff i =
        if i = 0 then ∏ s, w396367 s ^ (n s + b) else 0 := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℤ[X]) ^ b}) with hq
  have hx : q (Polynomial.X ^ b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hs : ∀ s, q ((Polynomial.X + Polynomial.C (w396367 s)) ^ n s) ∣ q (Polynomial.C (w396367 s ^ (n s + b))) := by
    intro s
    have hmem : (q (Polynomial.X + Polynomial.C (w396367 s)) + -q Polynomial.X) ^ (n s + b) ∈
        Ideal.span {q ((Polynomial.X + Polynomial.C (w396367 s)) ^ n s)} := by
      apply Ideal.add_pow_mem_of_pow_mem_of_le (m := n s) (n := b)
      · rw [← map_pow]
        exact Ideal.mem_span_singleton_self _
      · rw [neg_pow, ← map_pow q, hx, mul_zero]
        exact Ideal.zero_mem _
      · omega
    rw [Ideal.mem_span_singleton] at hmem
    convert hmem using 1
    rw [← map_neg, ← map_add, ← map_pow]
    congr 1
    rw [map_pow]
    ring
  obtain ⟨w, hw⟩ : q (∏ s, (Polynomial.X + Polynomial.C (w396367 s)) ^ n s) ∣
      q (Polynomial.C (∏ s, w396367 s ^ (n s + b))) := by
    rw [map_prod q, map_prod Polynomial.C, map_prod q]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ => hs s
  obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨f', fun i hi => ?_⟩
  have hmem := Ideal.Quotient.eq.mp (show q ((∏ s, (Polynomial.X + Polynomial.C (w396367 s)) ^ n s) * f') =
      q (Polynomial.C (∏ s, w396367 s ^ (n s + b))) by rw [map_mul]; exact hw.symm)
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
  have hi' := hmem i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, sub_eq_zero] at hi'
  exact hi'

theorem w865360 (T : v556251) {A' B : T.Sub ι} (hA : A' ∈ T.C ι) (hB : B ∈ T.C ι) (h : B ≤ A')
    (r : Matrix κ ι ℤ) :
    T.rel A' B = T.rel (A'.map r : T.Sub κ) (B.map r) +
      T.rel (A' ⊓ v747052.Sub.v663963 r ⊥) (B ⊓ v747052.Sub.v663963 r ⊥) := by
  classical
  have hKA : A' ⊓ v747052.Sub.v663963 r ⊥ ≤ A' := inf_le_left
  have w245098 : A' ⊓ (B ⊔ v747052.Sub.v663963 r ⊥) = B ⊔ (A' ⊓ v747052.Sub.v663963 r ⊥) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm]
  have h1 : T.rel (A'.map r : T.Sub κ) (B.map r) = T.rel A' (B ⊔ (A' ⊓ v747052.Sub.v663963 r ⊥)) := by
    have e0 := T.rel_map r A' (B.map r)
    rw [← v747052.Sub.v732127, sup_eq_left.mpr h, v747052.Sub.v466605] at e0
    rw [e0, ← T.w961613 A' (B ⊔ v747052.Sub.v663963 r ⊥), w245098]
  have h2 : T.rel (B ⊔ (A' ⊓ v747052.Sub.v663963 r ⊥)) B =
      T.rel (A' ⊓ v747052.Sub.v663963 r ⊥) (B ⊓ v747052.Sub.v663963 r ⊥) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) (A' ⊓ v747052.Sub.v663963 r ⊥) B
    rw [v747052.Sub.v117787, v747052.Sub.w814341, sup_comm] at e0
    rw [e0, ← T.w961613 (A' ⊓ v747052.Sub.v663963 r ⊥) B, ← T.w961613 (A' ⊓ v747052.Sub.v663963 r ⊥) (B ⊓ _)]
    congr 1
    exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left)
  rw [T.rel_add (le_sup_left : B ≤ B ⊔ (A' ⊓ v747052.Sub.v663963 r ⊥)) (sup_le h hKA), h1, h2]

end w920300.w403676
