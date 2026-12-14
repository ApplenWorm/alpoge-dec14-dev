module
public import P.M28709

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace w102351

def v844005 {T : ℕ} {Q : Type} [Fintype Q] (S : v188849 T × Q → F) (g : v188849 T) : ℕ := wt fun q => S (g, q)

lemma w480486 {T : ℕ} {Q : Type} [Fintype Q] (S : v188849 T × Q → F) : ∑ g, v844005 S g = wt S := by
  simp only [v844005, wt, Finset.card_filter]
  exact (Fintype.sum_prod_type (f := fun p : v188849 T × Q => if S p = 1 then (1 : ℕ) else 0)).symm

lemma w124642 (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : v188849 T₁ → v188849 T) (ι₂ : v188849 T₂ → v188849 T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : v188849 T → ℕ) (g : v188849 T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  have hT : T / 2 + (T - T / 2) = T := by omega
  let σ : Fin (T / 2) ⊕ Fin (T - T / 2) ≃ Fin T := finSumFinEquiv.trans (finCongr hT)
  let Φ : v188849 (T - T / 2) × v188849 (T / 2) ≃ v188849 T := (Equiv.prodComm _ _).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (σ.arrowCongr (Equiv.refl _)))
  refine ⟨T / 2, T - T / 2, fun d i => Sum.elim d (0 : Fin (T - T / 2) → ZMod 2) (σ.symm i),
    fun e i => Sum.elim (0 : Fin (T / 2) → ZMod 2) e (σ.symm i),
    by omega, by omega, hT, fun n g => ?_⟩
  calc _ 
      = ∑ p, n (g - Φ p) := by
        rw [Fintype.sum_prod_type]
        refine Fintype.sum_congr _ _ fun e => Fintype.sum_congr _ _ fun d => congrArg n ?_
        ext i
        rcases h : σ.symm i with j | j <;> simp [Φ, h]
    _ = ∑ x, n (g - x) := Φ.sum_comp fun x => n (g - x)
    _ = ∑ g, n g := (Equiv.subLeft g).sum_comp n

variable [Val]

theorem w767405 : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : v188849 t → v188849 T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (v188849 T × Q → F) → Prop) (ν : (v188849 T × Q → F) → v188849 T × Q → v188849 T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      w274766 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * v844005 (w043798 S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, v844005 S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, hc, w217862⟩ := w946033
  refine ⟨c, hc, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have hD : card (v188849 t) = 2 ^ t := by simp [w552359.v188849]
  obtain ⟨P, _, ν, col, hP, w248070, hcol⟩ := w217862 Q Kv (v188849 t) j a k hQ hk (by rw [hD]; exact ht)
  have hC := w248070.shift (T := T) fun p => ι (col p)
  refine ⟨P, inferInstance, fun _ => ∀ _ : v188849 T, True, shift ν fun p => ι (col p), hP, fun S g => trivial, hC,
    fun S g => ?_⟩
  have hw := w513242 col ι (hC.1 S fun _ => trivial) g
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  rw [Finset.mul_sum]
  calc _ ≤ ∑ d : v188849 t, c * (j + 1) * (2 * v844005 S (g - ι d) + a) :=
        Finset.sum_le_sum fun d _ => by rw [← hD]; exact hcol _ d
    _ = c * (j + 1) * (2 * ∑ d, v844005 S (g - ι d) + 2 ^ t * a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hD,
          smul_eq_mul]

omit [Val] in
lemma w905417 {T T₁ T₂ b a a' w : ℕ} {ι₁ : v188849 T₁ → v188849 T} {ι₂ : v188849 T₂ → v188849 T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : v188849 T → ℕ} (g : v188849 T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have hcard : Fintype.card (v188849 T₂) = 2 ^ T₂ := by simp [w552359.v188849]
  have hP : (2 : ℕ) ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have hsum : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (2 * w + 2 ^ T * a) := by
    rw [Finset.mul_sum]
    calc ∑ e, 2 ^ T₁ * n₁ (g - ι₂ e) ≤ ∑ e, b * (2 * ∑ d, n₀ (g - ι₂ e - ι₁ d) + 2 ^ T₁ * a) :=
          Finset.sum_le_sum fun e _ => h₁ _
      _ = b * (2 * w + 2 ^ T * a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ,
          hcard, smul_eq_mul, hP]
        ring
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ T)
  calc 2 ^ T * n₂ g ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := by
        rw [hP, mul_assoc]; exact Nat.mul_le_mul_left _ h₂
    _ = 2 * b * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + b * b * a * 2 ^ T := by rw [hP]; ring
    _ ≤ 2 * b * (b * (2 * w + 2 ^ T * a)) + b * b * a * 2 ^ T := Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _
    _ ≤ 2 * b * (b * (2 * (2 * a' * 2 ^ T) + 2 ^ T * a')) + b * b * a' * 2 ^ T := by gcongr
    _ = 2 ^ T * (11 * b ^ 2 * a') := by ring

end w102351
end
end w357961.v810778
