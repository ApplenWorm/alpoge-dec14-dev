module
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Algebraic.Denominator
public import Mathlib.RingTheory.Localization.Integral
public import P.M50592

@[expose] public section

noncomputable section
namespace w387988.w430892.w306279
open NumberField MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem w439816 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) (x := (⟨x, hx⟩ : 𝓞 F))
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

def v803488.v755979 (w : FinitePlace F) : ValuationSubring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one₀ ha (apply_nonneg w b) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_setOf_eq, map_inv₀]
    rcases le_total (w x) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)

theorem w266678 {ι : Type} (w : FinitePlace F) (s : Finset ι) (g : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ i ∈ s, w (g i) ≤ c) : w (∑ i ∈ s, g i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (FinitePlace.add_le w _ _).trans
      (max_le (hg i (Finset.mem_insert_self i s)) (ih fun j hj => hg j (Finset.mem_insert_of_mem hj)))

theorem w728762 {E : Type} [Field E] [Algebra F E] (w : FinitePlace F) :
    ∃ O : ValuationSubring E, ∀ x : F, algebraMap F E x ∈ O ↔ w x ≤ 1 := by
  obtain ⟨O, hO⟩ := w458448.w792549 (L := E) (v803488.v755979 w)
  refine ⟨O, fun x => ?_⟩
  rw [← ValuationSubring.mem_comap, hO]
  rfl

theorem w778337 (x : F) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : F) * x) := by
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  refine ⟨Algebra.natDenominator x, Nat.pos_of_ne_zero hx.natDenominator_ne_zero, ?_⟩
  simpa [nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul x

theorem w658893 (w : FinitePlace F) {d R : ℕ} (hd : d ∣ R) (hR : w (R : F) = 1) :
    w (d : F) = 1 := by
  obtain ⟨e, rfl⟩ := hd
  have w110546 : w (d : F) ≤ 1 := w439816 w (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (d : ℤ)))
  have he1 : w (e : F) ≤ 1 := w439816 w (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (e : ℤ)))
  push_cast at hR
  rw [map_mul] at hR
  refine le_antisymm w110546 ?_
  calc (1 : ℝ) = w (d : F) * w (e : F) := hR.symm
    _ ≤ w (d : F) * 1 := mul_le_mul_of_nonneg_left he1 (apply_nonneg w _)
    _ = w (d : F) := mul_one _

theorem w770785 {k σ : Type} [Field k] [Algebra k F] (w : FinitePlace F) (d : F)
    (c : MvPolynomial σ k) (x : σ → F) (hc : ∀ m, w (d * algebraMap k F (c.coeff m)) ≤ 1) (hx : ∀ l, w (x l) ≤ 1) :
    w (d * aeval x c) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine w266678 w _ _ zero_le_one fun m _ => ?_
  rw [← mul_assoc, map_mul]
  have w295639 : w (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hx l)
  exact mul_le_one₀ (hc m) (apply_nonneg w _) w295639

theorem w371948 {k σ : Type} [Field k] [Algebra k F] (v : InfinitePlace F) (c : MvPolynomial σ k)
    (x : σ → F) (hx : ∀ l, v (x l) ≤ 1) : v (aeval x c) ≤ ∑ m ∈ c.support, v (algebraMap k F (c.coeff m)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (AbsoluteValue.sum_le v.1 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← InfinitePlace.coe_apply, map_mul]
  have w295639 : v (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg v _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hx l)
  exact mul_le_of_le_one_right (apply_nonneg v _) w295639

theorem w743080 (w : FinitePlace F) {Θ S : Type} [Fintype Θ] [Nonempty Θ] (f : S → F)
    (a : S → Θ → F) (L : Θ → F) (ha : ∀ s θ, w (a s θ) ≤ 1) (hf : ∀ s, f s = ∑ θ, a s θ * L θ) :
    ∃ θ, ∀ s, w (f s) ≤ w (L θ) := by
  obtain ⟨w930615, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨w930615, fun s => ?_⟩
  rw [hf s]
  refine w266678 w _ _ (apply_nonneg w _) fun θ _ => ?_
  rw [map_mul]
  calc w (a s θ) * w (L θ) ≤ 1 * w (L w930615) :=
        mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ θ)) (apply_nonneg w _) zero_le_one
    _ = w (L w930615) := one_mul _

theorem w710551 (v : InfinitePlace F) {Θ S : Type} [Fintype Θ] [Nonempty Θ] (f : S → F)
    (a : S → Θ → F) (L : Θ → F) (B : ℝ) (ha : ∀ s θ, v (a s θ) ≤ B) (hf : ∀ s, f s = ∑ θ, a s θ * L θ) :
    ∃ θ, ∀ s, v (f s) ≤ Fintype.card Θ * B * v (L θ) := by
  obtain ⟨w930615, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => v (L θ)) Finset.univ_nonempty
  refine ⟨w930615, fun s => ?_⟩
  rw [hf s]
  calc v (∑ θ, a s θ * L θ) ≤ ∑ θ, v (a s θ * L θ) := AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ w217599 : Θ, B * v (L w930615) := Finset.sum_le_sum fun θ _ => by
        rw [map_mul]
        calc v (a s θ) * v (L θ) ≤ v (a s θ) * v (L w930615) :=
              mul_le_mul_of_nonneg_left (hθ₀ θ (Finset.mem_univ θ)) (apply_nonneg v _)
          _ ≤ B * v (L w930615) := mul_le_mul_of_nonneg_right (ha s θ) (apply_nonneg v _)
    _ = Fintype.card Θ * B * v (L w930615) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end w387988.w430892.w306279
