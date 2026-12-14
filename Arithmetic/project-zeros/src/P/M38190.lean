module

public import P.M52812

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w883580 w357961 w357961.v746865 w357961.w904492 w357961.w080701 w903466

theorem w322159 {A : v746865} {k : ℕ} (F : w403676.w831772 A k) (v : Fin k) :
    F.w739387 v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  simp [w403676.w831772.w739387, w403676.w831772.w313477, Polynomial.eval_prod]

theorem w154907 {A : v746865} {k : ℕ} (F : w403676.w831772 A k) (v : Fin k) : F.w739387 v ≠ 0 := by
  rw [w322159]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem w121969 {A : v746865} {k : ℕ} (F : w403676.w831772 A k) (v : Fin k) : 0 ≤ F.w156585 v := by
  unfold w403676.w831772.w156585
  apply Real.log_nonneg
  have h := w154907 F v
  have : (1 : ℤ) ≤ |F.w739387 v| := Int.one_le_abs h
  exact_mod_cast this

theorem w084376 {A : v746865} {k : ℕ} (F : w403676.w831772 A k) (H : ℕ) (hH : 1 ≤ H)
    (w925635 : ∀ v, |F.node v| ≤ H) (v : Fin k) : F.w156585 v ≤ k * Real.log (2 * H) := by
  have hL : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  unfold w403676.w831772.w156585
  rw [w322159]
  push_cast
  rw [Finset.abs_prod, Real.log_prod]
  · calc ∑ w ∈ Finset.univ.erase v, Real.log |(F.node v : ℝ) - F.node w|
        ≤ ∑ w ∈ Finset.univ.erase v, Real.log (2 * H) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have w713276 : (F.node v : ℝ) - F.node w ≠ 0 := by
            have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h =>
              (Finset.ne_of_mem_erase hw) (F.inj h).symm
            exact_mod_cast this
          apply Real.log_le_log (abs_pos.mpr w713276)
          have h1 : |(F.node v : ℝ)| ≤ H := by exact_mod_cast w925635 v
          have h2 : |(F.node w : ℝ)| ≤ H := by exact_mod_cast w925635 w
          calc |(F.node v : ℝ) - F.node w| ≤ |(F.node v : ℝ)| + |(F.node w : ℝ)| := abs_sub _ _
            _ ≤ 2 * H := by linarith
      _ = ((Finset.univ.erase v).card : ℝ) * Real.log (2 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * Real.log (2 * H) := by
          apply mul_le_mul_of_nonneg_right _ hL
          have : (Finset.univ.erase v).card ≤ k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast this
  · intro w hw
    have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm
    exact abs_ne_zero.mpr (by exact_mod_cast this)

theorem w423087 {A : v746865} {k : ℕ} (F : w403676.w831772 A k) (H : ℕ) (hH : 1 ≤ H)
    (w925635 : ∀ v, |F.node v| ≤ H) : ∑ v, F.w156585 v ≤ k ^ 2 * Real.log (2 * H) := by
  calc ∑ v, F.w156585 v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
        Finset.sum_le_sum fun v _ => w084376 F H hH w925635 v
    _ = k ^ 2 * Real.log (2 * H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem w861364 {A : v746865} {k : ℕ} (F : w403676.w831772 A k) (v : Fin k) (ℓ : Nat.Primes) :
    0 ≤ F.w415796 v ℓ := by
  unfold w403676.w831772.w415796
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem w063699 {A : v746865} {k : ℕ} (F : w403676.w831772 A k) (v : Fin k) :
    ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs, F.w415796 v ℓ = F.w156585 v := by
  set n := (F.w739387 v).natAbs with hn
  have habs : |(F.w739387 v : ℝ)| = (n : ℝ) := by rw [hn, Nat.cast_natAbs, Int.cast_abs]
  unfold w403676.w831772.w156585
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p
      = ∑ p ∈ n.primeFactors.filter Nat.Prime, (n.factorization p : ℝ) * Real.log p := by
        rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    _ = ∑ p ∈ (n.primeFactors.subtype Nat.Prime).map (Function.Embedding.subtype _),
          (n.factorization p : ℝ) * Real.log p := by rw [Finset.subtype_map]
    _ = ∑ ℓ ∈ n.primeFactors.subtype Nat.Prime, (n.factorization ℓ : ℝ) * Real.log ℓ :=
        Finset.sum_map _ _ _
    _ = _ := Finset.sum_congr rfl fun ℓ _ => by
        unfold w403676.w831772.w415796
        rw [Nat.factorization_def _ ℓ.2]
        rfl

theorem w634869 {k' : ℕ} {A : v746865} (D' : w904492.v999155 A.M k') (ℓ : Nat.Primes) (x : ZMod ℓ) (q : ℕ) :
    0 ≤ w883580.v166931 ℓ D'.v565840 x q := by
  unfold w883580.v166931
  exact MeasureTheory.integral_nonneg fun a => w883580.w866371 ℓ (D'.v565840.deg a) x q

theorem w953042 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (F : w403676.w831772 A k) (a H k' : ℕ)
    (D' : w904492.v999155 A.M k') (b : ℕ) (err w833574 : ℝ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.w669257 →
    (∀ v, D'.w932892 (w110438 (F.E.g v))) → 0 ≤ w833574 → 0 ≤ err →
    (∀ v, dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 (F.E.g v))) ≤ w833574) →
    (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, w883580.v166931 ℓ D'.v565840 v q ≤ err) →
    ∃ w : Fin k, d.D (F.E.v892529 (v385319 (F.v749107 a w))) ≤
      ∑ v, d.D (F.E.z v) + Real.log a * F.w931005 +
        12 * F.w669257 * k ^ 2 * Real.log (2 * H) * (2 * w833574 + b) +
        4 * F.w669257 * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) +
        C * k * (2 * F.w669257 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        C * k ^ 2 * (2 * F.w669257 : ℕ) * Real.log (2 * a * H * k * (2 * F.w669257 : ℕ)) := by
  obtain ⟨C, hC⟩ := w403676.w831772.w202334
  refine ⟨C, ?_⟩
  intro A d k F a H k' D' b err w833574 ha hH w925635 hu hk' hb w457901 hoff w441784 w032394 hdist w472461
  have w850081 := hC A d k F a H k' D' b ha hH w925635 hu hk' hb w457901 hoff
  have w532320 : (0 : ℝ) < k := by
    have := F.two_le
    exact_mod_cast (by omega : 0 < k)
  obtain ⟨w, -, hw⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun w => d.D (F.E.v892529 (v385319 (F.v749107 a w))))
    (g := fun _ => (1 / k : ℝ) * ∑ w, d.D (F.E.v892529 (v385319 (F.v749107 a w))))
    ⟨⟨0, by have := F.two_le; omega⟩, Finset.mem_univ _⟩
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel w532320.ne', one_mul])
  have hw' : d.D (F.E.v892529 (v385319 (F.v749107 a w))) ≤ (1 / k : ℝ) * ∑ w, d.D (F.E.v892529 (v385319 (F.v749107 a w))) := hw
  refine ⟨w, ?_⟩
  have hS := w423087 F H hH w925635
  have w055743 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hA : 6 * ((2 * F.w669257 : ℕ) : ℝ) * ∑ v, F.w156585 v *
      (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 (F.E.g v))) + b) ≤
      12 * F.w669257 * k ^ 2 * Real.log (2 * H) * (2 * w833574 + b) := by
    have h1 : ∑ v, F.w156585 v *
        (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 (F.E.g v))) + b) ≤
        (∑ v, F.w156585 v) * (2 * w833574 + b) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by linarith [hdist v]) (w121969 F v)
    have h2 : (∑ v, F.w156585 v) * (2 * w833574 + b) ≤ (k ^ 2 * Real.log (2 * H)) * (2 * w833574 + b) :=
      mul_le_mul_of_nonneg_right hS (by linarith)
    have hR : (0 : ℝ) ≤ 6 * ((2 * F.w669257 : ℕ) : ℝ) := by positivity
    calc _ ≤ 6 * ((2 * F.w669257 : ℕ) : ℝ) * ((k ^ 2 * Real.log (2 * H)) * (2 * w833574 + b)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hR
      _ = _ := by push_cast; ring
  have hB : 2 * ((2 * F.w669257 : ℕ) : ℝ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
      F.w415796 v ℓ * w883580.v166931 ℓ D'.v565840 (F.node v : ZMod ℓ) b ≤
      4 * F.w669257 * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) := by
    have h1 : ∀ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
        F.w415796 v ℓ * w883580.v166931 ℓ D'.v565840 (F.node v : ZMod ℓ) b ≤ F.w156585 v * err := by
      intro v
      rw [← w063699 F v, Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (w861364 F v ℓ)
      exact le_trans (Finset.single_le_sum (f := fun x => w883580.v166931 ℓ D'.v565840 x b)
        (fun x _ => w634869 D' ℓ x b) (Finset.mem_univ (F.node v : ZMod ℓ))) (w472461 ℓ b)
    have h2 : ∑ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
        F.w415796 v ℓ * w883580.v166931 ℓ D'.v565840 (F.node v : ZMod ℓ) b ≤ (k ^ 2 * Real.log (2 * H)) * err :=
      calc _ ≤ ∑ v, F.w156585 v * err := Finset.sum_le_sum fun v _ => h1 v
        _ = (∑ v, F.w156585 v) * err := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hS w032394
    have hc : (0 : ℝ) ≤ 2 * ((2 * F.w669257 : ℕ) : ℝ) / ((k' : ℝ) * b) := by positivity
    calc _ ≤ 2 * ((2 * F.w669257 : ℕ) : ℝ) / ((k' : ℝ) * b) * ((k ^ 2 * Real.log (2 * H)) * err) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by push_cast; ring
  linarith [w850081, hw', hA, hB]

end w920300.w502244.w767491
