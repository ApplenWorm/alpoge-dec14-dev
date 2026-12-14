module
public import P.M60167

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial w960567

private lemma w310208 {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

private lemma w572477 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    w778996 τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • w778996 τ p q := by
  unfold w778996
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma w588761 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    w030968 τ m p q =
      w030968 τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold w030968
  rw [w572477, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

private lemma w823844 (hV : w252866) {k : ℕ → ℕ}
    {m : ℕ → ℕ → ℕ → ℕ} (hk : w980309 k) (hm : w755114 m)
    {g M : ℕ} (hM : 0 < M) (hmM : m g 2 (k g) ∣ M) : w699917 g M := by
  intro τ τ' hτ hτ' w031074 z
  have w469651 := (hk g).2
  have w692779 := (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).2
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := w469651 τ' hτ' (w352600 2 τ z) hy fun G hG w307406 => by
    refine w692779 τ G hτ hG (fun p q => ?_) z
    rw [w588761 τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := w031074 (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := w307406 (w030968 τ' (m g 2 (k g) * c) (fun j => (c : ℤ) * p j)
      fun j => (c : ℤ) * q j)
    rw [heq, w310208 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

private lemma w929915 (hB : w906586)
    (w922230 : w009592) (hInj : w891226)
    (w513829 : w455215) {g M : ℕ} (w433252 : w699917 g M)
    (hM : 0 < M) (h2 : 2 ∣ M) : w532281 g M := by
  intro τ τ' hτ hτ' w031074
  have w537724 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 w031074
  obtain ⟨R, b, hF'⟩ := w922230 g τ τ' hτ hτ' (w433252 τ τ' hτ hτ' w537724)
  have w833458 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ w030968 τ M p q + b =
      w030968 τ' M p q + ((2 : ℕ) : ℂ) • w778996 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (w030968 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := w537724 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact w513829 g M τ τ' R b hM h2 hτ hτ' hF' w833458

theorem w694783 : w161438 := by
  intro hB hV w922230 hInj w513829 hC k m K hk hm hK g M hM w271595 hKM τ₁ τ₂ h₁ h₂ w031074 z
  have w889174 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) w271595
  have hmM : m g 2 (k g) ∣ M := dvd_trans (dvd_mul_left _ 2) w271595
  have w376090 := w929915 hB w922230 hInj w513829
    (w823844 hV hk hm hM hmM) hM w889174
  obtain ⟨γ, hγ, hcong, hτ⟩ := w376090 τ₁ τ₂ h₁ h₂ w031074
  obtain ⟨ε, w168476, w357381⟩ := (hK g 2 le_rfl).2 M hM hKM w889174 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := w357381 τ₁ h₁
  obtain ⟨κ, hκ, w347896⟩ := w031074
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', w789555, w713276⟩ := hC g M τ₁ c hM w889174 h₁
    have e₁ := congrFun w347896 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [w667951, Pi.smul_apply, smul_eq_mul] at e₁ w713276
    rw [w168476 c c' w789555]
    apply mul_right_cancel₀ w713276
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [w352600, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end w439130.w611278
