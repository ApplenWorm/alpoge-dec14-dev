module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem w076961.w461837 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hL : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) :
    ∃ c : ℕ × ℕ → w012249 p, ∀ τ₁ τ₂ : ℍ,
      Summable (fun q : ℕ × ℕ => ‖(c q : ℂ) * Function.Periodic.qParam p τ₁ ^ q.1 *
        Function.Periodic.qParam p τ₂ ^ q.2‖) ∧
      HasSum (fun q : ℕ × ℕ => (c q : ℂ) * Function.Periodic.qParam p τ₁ ^ q.1 *
          Function.Periodic.qParam p τ₂ ^ q.2)
        (Function.Periodic.qParam p τ₁ ^ A * Function.Periodic.qParam p τ₂ ^ A * R ψ τ₁ τ₂) := by
  obtain ⟨ζ, G, -, hG⟩ := hL.w013419 ψ ∅ hψ (by simp)
  refine ⟨fun q => MvPowerSeries.coeff (Finsupp.single 0 q.1 + Finsupp.single 1 q.2) G, ?_⟩
  intro τ₁ τ₂
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
  have hc : ∀ k l : ℕ, ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) G :
      w012249 p) : ℂ) = (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * β i k * β i' l := by
    intro k l
    have h : (n : ℂ) * ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) G :
        w012249 p) : ℂ) = ∑ i, ∑ i', (m ψ i i' : ℂ) * β i k * β i' l := by
      have := congrArg (fun x : w012249 p => (x : ℂ))
        (hG (Finsupp.single 0 k + Finsupp.single 1 l))
      simpa using this.symm
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hb₁ : ∀ i, HasSum (fun k => (β i k : ℂ) * Function.Periodic.qParam p τ₁ ^ k)
      (Function.Periodic.qParam p τ₁ ^ A * b i τ₁) := fun i => (hL.expansion i).2 τ₁
  have hb₂ : ∀ i, HasSum (fun k => (β i k : ℂ) * Function.Periodic.qParam p τ₂ ^ k)
      (Function.Periodic.qParam p τ₂ ^ A * b i τ₂) := fun i => (hL.expansion i).2 τ₂
  have w182108 := hL.tensor ψ τ₁ τ₂ hψ
  generalize Function.Periodic.qParam p τ₁ = q₁ at hb₁ ⊢
  generalize Function.Periodic.qParam p τ₂ = q₂ at hb₂ ⊢
  have w286148 : ∀ i i', HasSum (fun q : ℕ × ℕ => (n : ℂ)⁻¹ * m ψ i i' *
      ((β i q.1 * q₁ ^ q.1) * (β i' q.2 * q₂ ^ q.2)))
      ((n : ℂ)⁻¹ * m ψ i i' * ((q₁ ^ A * b i τ₁) * (q₂ ^ A * b i' τ₂))) := by
    intro i i'
    have hs : Summable fun q : ℕ × ℕ => ((β i q.1 : ℂ) * q₁ ^ q.1) * ((β i' q.2 : ℂ) * q₂ ^ q.2) :=
      summable_mul_of_summable_norm (f := fun k => (β i k : ℂ) * q₁ ^ k)
        (g := fun k => (β i' k : ℂ) * q₂ ^ k) (summable_norm_iff.mpr (hb₁ i).summable)
        (summable_norm_iff.mpr (hb₂ i').summable)
    have h12 := HasSum.mul (f := fun k => (β i k : ℂ) * q₁ ^ k)
      (g := fun k => (β i' k : ℂ) * q₂ ^ k) (hb₁ i) (hb₂ i') hs
    exact h12.mul_left _
  have hsum := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun i' _ =>
    w286148 i i'
  have htarget : ∑ i, ∑ i', (n : ℂ)⁻¹ * m ψ i i' * ((q₁ ^ A * b i τ₁) * (q₂ ^ A * b i' τ₂)) =
      q₁ ^ A * q₂ ^ A * R ψ τ₁ τ₂ := by
    rw [show R ψ τ₁ τ₂ = (n : ℂ)⁻¹ * ((n : ℂ) * R ψ τ₁ τ₂) by field_simp, w182108]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  rw [htarget] at hsum
  have key : HasSum (fun q : ℕ × ℕ => ((MvPowerSeries.coeff
      (Finsupp.single 0 q.1 + Finsupp.single 1 q.2) G : w012249 p) : ℂ) *
        q₁ ^ q.1 * q₂ ^ q.2)
      (q₁ ^ A * q₂ ^ A * R ψ τ₁ τ₂) := by
    convert hsum using 1
    funext q
    simp only [hc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  exact ⟨summable_norm_iff.mpr key.summable, key⟩

end w387988
