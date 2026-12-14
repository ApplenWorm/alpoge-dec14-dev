module
public import P.M35480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 MeasureTheory

theorem w965697 {σ : Type} [Fintype σ] {g : w566519} {L : ℕ} (w785716 : σ → v298554 g L) (iA w563421 : σ → ℕ)
    (hK : g.K ≤ 2 * L) (hL : ∀ α, L ≤ iA α ∧ iA α ≤ w563421 α ∧ w563421 α ≤ g.K)
    (h1 : ∀ α i, iA α ≤ i → i < w563421 α → (w785716 α).w785716 i = 1) (h0 : ∀ α i, w563421 α ≤ i → (w785716 α).w785716 i = 0)
    {r : σ → ℝ} {F : σ → ℝ → ℝ} {m c M j₀ vr w a w568087 B top ϑ : ℝ}
    (hD : ∀ α, w286504 (r α) (w785716 α).n (F α) (w785716 α).w024352 m c M j₀ vr a top)
    (w012822 : vr = Real.exp (L * g.η)) (w095346 : j₀ = g.β * vr) (hH : ∀ α, r α * a = g.β * Real.exp (w563421 α * g.η))
    (hw : 0 < w) (hm : 0 < m) (ha : a = m ^ 2 * w) (w546330 : 0 ≤ w568087) (w320241 : w568087 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * w568087 * w155627 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * (w785716 α).w024352 (r α * μ) ≤
      (∑ α, r α) * w568087 * w155627 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * ((w785716 α).n : ℝ) ≤ 4 * (∑ α, r α) * w568087 + Fintype.card σ * B)
    (Ps : Finset Nat.Primes) (hP : ∀ P ∈ Ps, ∀ α, 4 * (r α * a) / (P : ℕ) ≤ g.β * Real.exp (iA α * g.η))
    (w370961 : 0 ≤ ϑ) (s : σ → Nat.Primes → ℝ)
    (hs : ∀ α, ∀ P ∈ Ps, s α P = depth (F α) (w785716 α).w024352 j₀ vr (r α * a / (P : ℕ)) ∨
      (s α P = 0 ∧ depth (F α) (w785716 α).w024352 j₀ vr (r α * a / (P : ℕ)) ≤ ϑ)) :
    (∑ α, r α) * w568087 * a * ∑ P ∈ Ps, Real.log (P : ℕ) *
        (w873176 (m ^ 2 / (P : ℕ)) / m ^ 2 -
          w873176 (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ∑ P ∈ Ps, Real.log (P : ℕ) * (∑ α, (4 * (w785716 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
    ∑ P ∈ Ps, Real.log (P : ℕ) * ∑ α, ((g.w368565 (iA α) (w563421 α)).w464261 (r α * a) (s α P) (P : ℕ) +
      ((w785716 α).w924992 (iA α)).w464261 (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
      s α P * Real.log (P : ℕ)) := by
  have hper : ∀ P ∈ Ps, (∑ α, r α) * w568087 * a *
        (w873176 (m ^ 2 / (P : ℕ)) / m ^ 2 -
          w873176 (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ((∑ α, (4 * (w785716 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η))) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
      ∑ α, ((g.w368565 (iA α) (w563421 α)).w464261 (r α * a) (s α P) (P : ℕ) +
        ((w785716 α).w924992 (iA α)).w464261 (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
        s α P * Real.log (P : ℕ)) := by
    intro P hPs
    have hP2 : 2 ≤ (P : ℕ) := P.2.two_le
    have w094430 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (show 0 < (P : ℕ) by omega)
    have hI := w285534 (n := fun α => ((w785716 α).n : ℝ)) (t := fun α => (w785716 α).w024352)
      hD hw hm ha w546330 w320241 hB hF ht hn w094430
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun α _ => w304968 (w785716 α) hK (hL α).1 (hL α).2.1
      (hL α).2.2 (h1 α) (h0 α) (hD α) w012822 w095346 (hH α) hP2 (hP P hPs α) w370961 (hs α P hPs))
    have hsplit : ∀ (f x : σ → ℝ), ∑ α, (f α - x α) = ∑ α, f α - ∑ α, x α :=
      fun f x => Finset.sum_sub_distrib _ _
    have key : ∑ α, ((∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (w785716 α).w024352 j₀ vr μ / μ) -
          4 * (w785716 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) - ϑ * Real.log (r α * a / g.β) -
          4 * g.η * s α P * (g.K * g.η)) =
        ∑ α, (∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (w785716 α).w024352 j₀ vr μ / μ) -
          ∑ α, (4 * (w785716 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) := by
      rw [← hsplit]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    linarith
  have w137697 := Finset.sum_le_sum (fun P hPs => mul_le_mul_of_nonneg_left (hper P hPs)
    (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le : (1 : ℝ) ≤ ((P : ℕ) : ℝ))))
  refine le_trans (le_of_eq ?_) w137697
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

end w883580
