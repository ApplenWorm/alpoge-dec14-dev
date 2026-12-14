module

public import P.M79036
public import P.M13931
public import P.M15021

@[expose] public section

noncomputable section

namespace w920300.w403676.w618940

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w137891 (m i : ℕ) (v : Fin k) : Matrix (Fin i) (Fin (2 * F.w669257) × Fin k) ℤ :=
  Matrix.of fun j p => if p.2 = v ∧ (p.1 : ℕ) = j + m then 1 else 0

theorem w930287 {m i : ℕ} (hmi : m + i = 2 * F.w669257) (v : Fin k) :
    w165934 ((Polynomial.X : ℤ[X]) ^ m) i (2 * F.w669257) * w137891 F m i v =
      w996693 ℤ (fun r : Fin (2 * F.w669257) => (r, v)) * w155258 F m := by
  ext r p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, w165934, w137891, w996693, w155258, Matrix.of_apply, Matrix.diagonal_apply, ← pow_add,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : (r : ℕ) < m + i := by have := r.2; omega
  by_cases h : m ≤ (r : ℕ)
  · rw [Finset.sum_eq_single ⟨(r : ℕ) - m, by omega⟩]
    · simp only [Fin.val_mk, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (exfalso; tauto) | skip
      all_goals omega
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      rw [if_neg (by omega)]

theorem w801539 (b : ℕ) {m i : ℕ} (hmi : m + i = 2 * F.w669257) (v : Fin k) :
    w165934 (((F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b *
        (trunc ℤ b i * w137891 F m i v) =
      Matrix.of fun j p => w447979 F b m (j, v) p := by
  have w082701 : trunc ℤ b i * w137891 F m i v =
      Matrix.of fun (a : Fin b) (p : Fin (2 * F.w669257) × Fin k) => if p.2 = v ∧ (p.1 : ℕ) = a + m then 1 else 0 := by
    ext a p
    obtain ⟨j', v'⟩ := p
    simp only [Matrix.mul_apply, trunc, w137891, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hj' : (j' : ℕ) < m + i := by have := j'.2; omega
    by_cases ha : (a : ℕ) < i
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h'
        exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [if_neg]
        omega
      · intro j _
        rw [if_neg (by omega)]
  rw [w082701]
  ext j p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, w165934, w447979, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hc : v' = v ∧ m ≤ (j' : ℕ)
  · obtain ⟨rfl, hm⟩ := hc
    rw [if_pos ⟨by simp, hm⟩]
    by_cases hb : (j' : ℕ) - m < b
    · rw [Finset.sum_eq_single ⟨(j' : ℕ) - m, hb⟩]
      · simp only [Fin.val_mk]
        rw [if_pos ⟨by simp, by omega⟩, show i = 2 * F.w669257 - m by omega]
      · intro a _ ha
        rw [if_neg]
        intro h'
        exact ha (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        have := j.2
        omega
      · intro a _
        rw [if_neg]
        intro h'
        have := a.2
        omega
  · rw [Finset.sum_eq_zero, if_neg]
    · intro h'
      exact hc ⟨h'.1.symm, h'.2⟩
    · intro a _
      rw [if_neg]
      intro h'
      exact hc ⟨h'.1, by omega⟩

theorem w745239 (b i : ℕ) : w837720 ℚ (trunc ℤ b i) = trunc ℚ b i := by
  ext a j
  simp only [w837720, trunc, Matrix.map_apply]
  split_ifs <;> simp

theorem w361061 {ι κ : Type} [DecidableEq ι] (f : κ → ι) : w837720 ℚ (w996693 ℤ f) = w996693 ℚ f := by
  ext a j
  simp only [w837720, w996693, Matrix.map_apply]
  split_ifs <;> simp

theorem w718461 (m i e : ℕ) :
    w837720 ℚ (w165934 ((Polynomial.X : ℤ[X]) ^ m) i e) = w165934 ((Polynomial.X : ℚ[X]) ^ m) i e := by
  rw [show (Polynomial.X : ℚ[X]) ^ m = ((Polynomial.X : ℤ[X]) ^ m).map (Int.castRingHom ℚ) by simp,
    ← w904492.w095231]
  rfl

theorem w504823 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257)
    {B : ℕ → w657597 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).w015542) {t : ℕ} (ht : t < 2 * F.w669257 / b) :
    (A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w587591 F (t * b)) ⊥).map (w447979 F b (t * b)) ≤
      F.w646086 ℓ (B (2 * F.w669257 - t * b)) b (2 * F.w669257 - t * b) := by
  have hm : t * b + b ≤ 2 * F.w669257 := by
    have h1 : t + 1 ≤ 2 * F.w669257 / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.w669257 / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.w669257 := Nat.div_mul_le_self _ _
  have hmi : t * b + (2 * F.w669257 - t * b) = 2 * F.w669257 := by omega
  have w384496 : 2 * F.w669257 - (2 * F.w669257 - t * b) = t * b := by omega
  have w378092 : 2 * F.w669257 - t * b ∈ w897269 F.w669257 b := by
    unfold w897269
    rw [Finset.mem_image]
    refine ⟨2 * F.w669257 / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_mul, Nat.div_mul_cancel w457901]
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have w950397 : w155258 F (t * b) = 1 - w587591 F (t * b) := by
    unfold w155258 w587591
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨c, hc, rfl⟩ := v747052.Sub.v501117.1 hy
  have hc1 : c ∈ (A.w199037 ℓ (F.w255194 b B)).1 := v747052.Sub.v186788.1 inf_le_left hc
  have hc0 := v747052.Sub.v205885.1 (v747052.Sub.v186788.1 inf_le_right hc)
  simp only [v747052.Sub.v254729, Submodule.mem_bot] at hc0
  have w539582 : v089970 (A.pl ℓ).T.W (w155258 F (t * b)) c = c := by
    rw [w950397, w234840, v834731, hc0, sub_zero]
  unfold w831772.w646086
  rw [v747052.Sub.v089462]
  intro v
  rw [v747052.Sub.v501117]
  set i := 2 * F.w669257 - t * b with hi
  set d := v089970 (A.pl ℓ).T.W (w137891 F (t * b) i v) c with w760176
  have w829616 : (F.w255194 b B).map (w837720 ℚ (w996693 ℤ fun r : Fin (2 * F.w669257) => (r, v))) ≤ F.w758987 b B v := by
    rw [w361061, v747052.Sub.v186788]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := v747052.Sub.w708436.1 hx
    exact (v747052.Sub.v089462.1 hz) v
  have hd : d ∈ (A.w199037 ℓ ((F.w758987 b B v).v663963 (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - i)) i (2 * F.w669257)))).1 := by
    have e1 := A.w373948 ℓ (w165934 ((Polynomial.X : ℤ[X]) ^ (t * b)) i (2 * F.w669257)) ⊤ (F.w758987 b B v)
    rw [top_inf_eq, w718461] at e1
    rw [w384496, e1, v747052.Sub.v105341]
    refine ⟨?_, ?_⟩
    · have h1 : d ∈ ((A.w199037 ℓ (F.w255194 b B)).map (w137891 F (t * b) i v)).1 := v747052.Sub.v501117.2 ⟨c, hc1, rfl⟩
      exact v747052.Sub.v186788.1 ((A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone le_top)) h1
    · apply v747052.Sub.v205885.2
      rw [w760176, ← w963817, w930287 F hmi v, w963817, w539582]
      have h2 : v089970 (A.pl ℓ).T.W (w996693 ℤ fun r : Fin (2 * F.w669257) => (r, v)) c ∈
          ((A.w199037 ℓ (F.w255194 b B)).map (w996693 ℤ fun r : Fin (2 * F.w669257) => (r, v))).1 :=
        v747052.Sub.v501117.2 ⟨c, hc1, rfl⟩
      exact v747052.Sub.v186788.1 ((A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone w829616)) h2
  refine ⟨v089970 (A.pl ℓ).T.W (trunc ℤ b i) d, ?_, ?_⟩
  · have h3 : v089970 (A.pl ℓ).T.W (trunc ℤ b i) d ∈ ((A.w199037 ℓ ((F.w758987 b B v).v663963
        (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - i)) i (2 * F.w669257)))).map (trunc ℤ b i)).1 :=
      v747052.Sub.v501117.2 ⟨d, hd, rfl⟩
    have h4 := A.w536965 ℓ (trunc ℤ b i)
      ((F.w758987 b B v).v663963 (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - i)) i (2 * F.w669257)))
    rw [w745239, w831772.w033504 F hb w457901 hB hfin v w378092] at h4
    exact v747052.Sub.v186788.1 h4 h3
  · rw [w760176, ← w963817, ← w963817, Matrix.mul_assoc, w801539 F b hmi v]
    funext j
    simp only [w830422, Matrix.of_apply]

end w920300.w403676.w618940
