import P.M63155
import P.M39189

noncomputable section
namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959 w357961.w560388.w846893

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}

theorem w001274.mono {Λ Λ' : ℝ} (hG : w001274 a N Λ G) (hΛ : Λ ≤ Λ') : w001274 a N Λ' G :=
  ⟨hG.nonneg.trans hΛ, hG.form, fun i m => (hG.size i m).trans hΛ, hG.lead⟩

theorem w716387 (a : ℕ) (l : Fin 5) : 0 ≤ wt a l := by
  fin_cases l <;> simp [wt]

theorem w569586 (ha : 1 ≤ a) (l : Fin 5) : wt a l ≤ a := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases l <;> simp [wt, h]

theorem w980936.mono {Λ Λ' h : ℝ} {m₀ : 𝓞 F} {z : Fin 5 → 𝓞 F} (hz : w980936 a N Λ G h m₀ z)
    (hΛ : Λ ≤ Λ') : w980936 a N Λ' G h m₀ z where
  rel i := ⟨(hz.rel i).1, fun m => ((hz.rel i).2.1 m).trans hΛ, (hz.rel i).2.2⟩
  w373745 := hz.w373745.trans hΛ
  size l := (hz.size l).trans (mul_le_mul_of_nonneg_left (by linarith) (w716387 a l))
  norm := le_trans (by linarith) hz.norm
  ne := hz.ne
  off := hz.off

omit [NumberField F] in
theorem w498519 {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* v608917 p) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) (q : Fin 2)
    (h : MvPolynomial.eval z (w687699 G m₀ q) = 0) :
    MvPolynomial.eval (fun l => σ (z l)) (w687699 (G.map (MvPolynomial.map σ)) (σ m₀) q) = 0 := by
  have e := MvPolynomial.eval₂_comp_left σ (RingHom.id _) z (w687699 G m₀ q)
  rw [w433610, MvPolynomial.eval_map]
  simpa [h, Function.comp_def] using e.symm

theorem w648586 {p : ℕ} [Fact p.Prime] {n k : ℕ} {ρ : Fin 2 → MvPolynomial (Fin 5) (v608917 p)} {u : ℕ → Fin 5}
    {g : ℕ → ℕ} {τ : Fin 5 → ℝ} {γ : ℕ → ℝ} {P : v129527 (w080701.w702044 p) fun _ : Fin 5 => n}
    (h₁ : P ∈ w271546 p _ (w080701.w702044 p) 1 k) (h₂ : P ∈ w271546 p _ (w080701.w702044 p) τ (γ 0))
    (h₃ : P ∈ (Submodule.span (w080701.w702044 p) {w199037 p _ _ (MvPolynomial.X (u 0)) ^ g 0} ⊔
      w783971 p (w080701.w702044 p) n k fun i => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (w317477 p (fun _ : Fin 5 => n) (w080701.w702044 p)) (ρ i)) * w271546 p _ (w080701.w702044 p) 1 k) :
    P ∈ w793878 p n k ρ u g τ γ 1 := by
  simp only [w793878, w439130.null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf]
  exact ⟨⟨h₁, h₂⟩, fun _ => h₃⟩

theorem w936728 (x : 𝓞 F) : w370835 x ≤ w168457 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [w370835, div_le_iff₀ hd, mul_comm]
  exact w047811 x

end w439130.w906888
