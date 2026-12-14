import P.M04187

noncomputable section
namespace w439130.V.w121505
open NumberField Module w439130.V.v817492
open w351061 (ht)
open Fintype (card)

namespace w284562

theorem w350205 {γ σ E : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [CharZero E]
    {s r r' : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r)) {c : γ → E} {t : Fin s → E} {ϑ : E} {z : Fin r' → γ → E} {D : ℕ}
    (hD : 0 < D) (h : 𝒮.v862333 c t ϑ z) : 𝒮.v862333 c t ϑ fun b k => (D : E) * z b k := by
  intro v
  obtain ⟨y, y', w573381⟩ := h v
  have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨y, fun b => y' b / D, fun i => ?_⟩
  have hsum : (∑ b, (y' b / D) • fun k => (D : E) * z b k) = ∑ b, y' b • z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    funext k
    show y' b / D * (D * z b k) = y' b * z b k
    field_simp
  rw [hsum]
  exact w573381 i

theorem w132205 {E : Type} [Field E] (b : ℝ) : w210773 b (0 : E) :=
  ⟨isIntegral_zero, fun τ => by simpa using (Real.exp_pos b).le⟩

theorem w083586 {F γ σ : Type} [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
    {s r : ℕ} {𝒮 : w156643 γ s (σ ⊕ Fin r)} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {c : γ → F} {t : Fin s → F}
    {ϑ : F} {z : γ → F} {Λ Λ' : ℝ} (h : w618537 𝒮 ρ c t ϑ z Λ) (hΛ : Λ ≤ Λ') :
    w618537 𝒮 ρ c t ϑ z Λ' :=
  ⟨h.1, fun I v hI w573381 l => ⟨(h.2 I v hI w573381 l).1,
    fun w hw => ((h.2 I v hI w573381 l).2 w hw).trans (Real.exp_le_exp.2 hΛ)⟩⟩

theorem w830282 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (2 * (N : ℝ) + 1) ≤ 3 * (N + 2) := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem w231022 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (3 * (N : ℝ) + 3) ≤ 3 * (N + 2) := by linarith
  calc (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem w985024 (N : ℕ) {h : ℝ} (hh : 1 ≤ h) : 1 ≤ ((N : ℝ) + 2) ^ 4 * h := by
  have h2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hh

end w284562

open w284562 in
theorem w995531 : w284562 := by
  intro w115381 w071065 w272167 γ σ _ _ _ s r N 𝒮 ρ c h hh w955124
  obtain ⟨E, _, _, n, y, z, q, t₀, w741417, hW, hE, hy, hn, hyh, hzy, hq⟩ := w955124
  obtain ⟨D, hD, w727569, w215061⟩ := w115381 E N h y hE hy hh hyh
  have hb := w985024 N hh
  have w767044 : (0 : ℝ) ≤ h := by linarith
  obtain ⟨ω, i, z', hz', w477261⟩ := w071065 γ σ E s r N 𝒮 (algebraMap ℚ E ∘ c) (fun i k => (D : E) * z i k) t₀ w741417
    _ hb hE (fun i k => w215061 _ (hzy i k)) (w350205 𝒮 hD hW.2.2.1)
  refine ⟨z', fun p k => ((hz' p).2 k).2.trans (w830282 N w767044), ⟨E, inferInstance, inferInstance, t₀, w741417,
    hW.2.1, w477261⟩, fun F _ _ t ϑ hreg p => ?_⟩
  have hcoeff : ∀ I l k α, w210773 (((N : ℝ) + 2) ^ 4 * h) ((D : E) * (q (i p) I l k).coeff α) := by
    intro I l k α
    rcases Set.mem_insert_iff.1 (hq (i p) I l k α) with h0 | hmem
    · rw [h0, mul_zero]
      exact w132205 _
    · exact w215061 _ hmem
  exact w083586 (w272167 F γ σ E s r n N D 𝒮 ρ c z q t₀ w741417 _ (ω p) (i p) (z' p) t ϑ hW hE hn hb hD w727569
    hcoeff (hz' p).1 (fun k => ((hz' p).2 k).1) hreg) (w231022 N w767044)

end w439130.V.w121505
