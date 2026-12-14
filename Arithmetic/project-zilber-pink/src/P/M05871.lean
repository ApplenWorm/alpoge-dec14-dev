import P.M76272
import P.M09945

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H
open MvPolynomial W V K
open w703024 (w048350)
open w810138.F (w340002)

section
variable {κ : Type} [Fintype κ]
abbrev w337609 (v : κ → ℂ) : MvPolynomial κ w048350 →+* ℂ := eval₂Hom w048350.subtype v
abbrev w410163 (σ : ℂ ≃+* ℂ) (v : κ → ℂ) : MvPolynomial κ w048350 →+* ℂ := eval₂Hom (σ.toRingHom.comp w048350.subtype) v
def w117227 (B : ℝ) (Q : ℕ) (f : MvPolynomial κ w048350) : Prop := f.totalDegree ≤ Q ∧ ∀ σ v, ‖w410163 σ v f‖ ≤ Real.exp B * (1 + ‖v‖) ^ Q
def w811387 (B : ℝ) (k : ℕ) (a : ℂ) (x : κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ w048350), P.Monic ∧ P.eval₂ (w337609 x) a = 0 ∧
  ∀ σ v t, P.eval₂ (w410163 σ v) t = 0 → ‖t‖ ≤ Real.exp B * (1 + ‖v‖) ^ k
end
def w964849 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Q k k' : ℕ) (B : ℝ)
  (a a' p h : MvPolynomial κ w048350) (b b' : Λ → MvPolynomial κ w048350), Fintype.card κ ≤ n → Fintype.card Λ ≤ Q → k ≤ Q → 0 < k → 0 ≤ B →
  AlgebraicIndependent w340002 (ω ∘ j) → (∀ o, w816339 Q (ω ∘ j) (ω o) ∧ w811387 B Q (ω o) (ω ∘ j)) → w117227 B Q a → w117227 B Q a' → w337609 ω a' ≠ 0 →
  w337609 ω p ≠ 0 → (∀ l, w117227 B Q (b l) ∧ w117227 B Q (b' l) ∧ w337609 ω (b' l) ≠ 0) →
  (∀ i, ∃ l l', w337609 ω (b l') ≠ 0 ∧ (w337609 ω (b l') / w337609 ω (b' l') - w337609 ω (b l) / w337609 ω (b' l)) * ω (j i) = w337609 ω (b l') / w337609 ω (b' l')) →
  (∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ w859874 ω, w337609 v a' ≠ 0 → w337609 v p ≠ 0 → ∀ ρ : ℝ, 1 ≤ ρ →
    (∀ l, w337609 v (b' l) ≠ 0 ∧ ‖w337609 v (b l) / w337609 v (b' l)‖ ≤ ρ) →
      ‖w337609 v a / w337609 v a'‖ ^ N * ‖w337609 v p‖ ≤ K * ρ ^ (k * N + k') * ‖w337609 v h‖) →
  ∃ d, d ≠ 0 ∧ w134706 ((Q + B + 2) ^ c) d ∧ Le ((Q + B + 2) ^ c) k (d * (w337609 ω a / w337609 ω a'))
    fun o : Option Λ => o.elim 1 fun l => w337609 ω (b l) / w337609 ω (b' l)
def w975834 {e : ℕ} (s : Fin (e + 1) → ℂ) (j : Fin e) : ℂ := s j.succ / s 0
def w846414 : Prop := w625077 fun c D _ M w z Δ => ∀ A (M' k : ℕ) a y, w049370 z A → 0 < M' → M ∣ M' → D.w387038 M' (w * k) a →
  w245186 D.X (fun x (o : Option _) => o.elim (a x) (w975141 z A x)) y → w975141 z A y 0 ≠ 0 ∧ AlgebraicIndependent w340002 (w975834 (w975141 z A y)) ∧
    (IsIntegral (v457408 (w975834 (w975141 z A y))) (a y / w975141 z A y 0 ^ k) → w816339 ((Δ + M' + k + 2) ^ c) (w975834 (w975141 z A y)) (a y / w975141 z A y 0 ^ k) ∧
      Int (Set.univ : Set Unit) w340002 k (fun _ => a y / w975141 z A y 0 ^ k) fun _ => (Fin.cons 1 (w975834 (w975141 z A y)) : Fin (v426578 D + 1) → ℂ))
def w961767 : Prop := w363655 → w846414

section
variable {e : ℕ} (q : Fin e → MvPolynomial (Fin e) w048350) (x : Fin e → ℂ)
def w022185 (f : Fin e → ℂ) : Prop := ∀ j, w337609 (x + Pi.single j (f j)) (q j) = 0
def w435135 (B : ℝ) (w : ℕ) (a : ℂ) : Prop := (∀ O : ValuationSubring ℂ, ∃ f, w022185 q x f ∧ a * (∏ j, f j) ^ w ∈ O) ∧
  ∀ φ : ℂ ≃+* ℂ, ∃ f, w022185 q x f ∧ ‖φ (a * (∏ j, f j) ^ w)‖ ≤ Real.exp B
end
def w787185 : Prop := ∀ (D : w063846) (M w : ℕ) β (s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ) a (𝒰 : Set _) (N : ℕ), 0 < M → 3 ∣ M → w053045 D β →
  (∀ j, D.w387038 M w (s · j)) → D.w387038 M w a → IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) 𝒰 →
  (∀ y ∈ D.X, ∀ l : ℂ, l • s y ∈ 𝒰 → v778588 D β s y ≠ 0) → ∃ K ≥ 0, ∀ y ∈ D.X, ∀ ψ : (Fin (v426578 D) → ℂ) → Fin (v426578 D) → ℂ, s y 0 ≠ 0 →
    ψ 0 = w975834 (s y) → DifferentiableOn ℂ ψ (Metric.ball 0 1) → (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) →
      ‖a y‖ ^ (N * (v426578 D + 1)) * ‖s y 0 ^ (v426578 D + 1) * (fderiv ℂ ψ 0).det‖ ^ (w * (N + 1) * (v426578 D + 1) + 1) ≤
        K * ‖v778588 D β s y‖ ^ (w * (N + 1) * (v426578 D + 1))
def w864607 : Prop := w363655 → w926680.w487890 → w308928 → w787185

end w581521.w632733.H
