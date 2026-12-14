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
  simp only [v844005, wt, card_filter, Fintype.sum_prod_type]

lemma w124642 (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : v188849 T₁ → v188849 T) (ι₂ : v188849 T₂ → v188849 T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : v188849 T → ℕ) (g : v188849 T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ : ∃ T₁ T₂, T₁ ≤ T / 2 + 1 ∧ T₂ ≤ T / 2 + 1 ∧ T = T₁ + T₂ :=
    ⟨T / 2, T - T / 2, by omega, by omega, by omega⟩
  refine ⟨T₁, T₂, (Fin.append · 0), Fin.append 0, h₁, h₂, rfl, fun n g => ?_⟩
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Fin.appendEquiv T₁ T₂).trans (Equiv.subLeft g)) _ _ fun p =>
    congrArg n (funext fun i => ?_)
  induction i using Fin.addCases <;> simp [Fin.appendEquiv]

variable [Val]

theorem w767405 : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : v188849 t → v188849 T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (v188849 T × Q → F) → Prop) (ν : (v188849 T × Q → F) → v188849 T × Q → v188849 T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      w274766 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * v844005 (w043798 S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, v844005 S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, c0, hc⟩ := w946033
  refine ⟨c, c0, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have w130284 : card (v188849 t) = 2 ^ t := by simp
  obtain ⟨P, _, ν, col, hP, mv, w361913⟩ := hc Q Kv (v188849 t) j a k hQ hk (w130284 ▸ ht)
  have cm := mv.shift fun p => ι (col p)
  refine ⟨P, inferInstance, _, _, hP, fun _ _ => trivial, cm, fun S g => ?_⟩
  refine (Nat.mul_le_mul_left _ (w513242 col ι (cm.1 S fun _ => trivial) g)).trans ?_
  rw [mul_sum, ← w130284]
  refine (sum_le_sum fun d _ => w361913 (fun q => S (g - ι d, q)) d).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  rfl

omit [Val] in
lemma w905417 {T T₁ T₂ b a a' w : ℕ} {ι₁ : v188849 T₁ → v188849 T} {ι₂ : v188849 T₂ → v188849 T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : v188849 T → ℕ} (g : v188849 T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have e : 2 ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have h : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (5 * a' * 2 ^ T) := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => h₁ (g - ι₂ e)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, smul_eq_mul]
    have : card (v188849 T₂) * (2 ^ T₁ * a) ≤ a' * 2 ^ T := by
      rw [e, show card (v188849 T₂) = 2 ^ T₂ by simp]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ ha)
    exact Nat.mul_le_mul_left _ (by linarith)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos T)
  calc 2 ^ T * n₂ g = 2 ^ T₁ * (2 ^ T₂ * n₂ g) := by rw [e, mul_assoc]
    _ ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := Nat.mul_le_mul_left _ h₂
    _ = b * (2 * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + 2 ^ T * (b * a)) := by rw [e]; ring
    _ ≤ b * (2 * (b * (5 * a' * 2 ^ T)) + 2 ^ T * (b * a')) := by gcongr
    _ = _ := by ring

end w102351
end
end w357961.v810778
