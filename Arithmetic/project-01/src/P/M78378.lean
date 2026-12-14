module
public import P.M77976

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial w439130.w611278.w960567

private lemma w493848 {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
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

private lemma w106443 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    w778996 τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • w778996 τ p q := by
  unfold w778996
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma w343584 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    w030968 τ m p q =
      w030968 τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold w030968
  rw [w106443, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

private lemma w823844 (hV : w252866) {k : ℕ → ℕ}
    {m : ℕ → ℕ → ℕ → ℕ} (hk : w980309 k) (hm : w755114 m)
    (g M : ℕ) (hM : 0 < M) (hmM : m g 2 (k g) ∣ M) : w699917 g M := by
  have w469651 := (hk g).2
  have w692779 := (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).2
  intro τ τ' hτ hτ' w031074 z
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := w469651 τ' hτ' (w352600 2 τ z) hy fun G hG w307406 => by
    refine w692779 τ G hτ hG (fun p q => ?_) z
    rw [w343584 τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := w031074 (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := w307406
      (w030968 τ' (m g 2 (k g) * c) (fun j => (c : ℤ) * p j) fun j => (c : ℤ) * q j)
    rw [heq, w493848 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

private lemma w929915 (hB : w906586)
    (w922230 : w009592) (hInj : w891226)
    (w513829 : w455215) {g M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (hT : w699917 g M) : w532281 g M := by
  intro τ τ' hτ hτ' w031074
  have w537724 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 w031074
  obtain ⟨R, b, hF'⟩ := w922230 g τ τ' hτ hτ' (hT τ τ' hτ hτ' w537724)
  have w833458 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ w030968 τ M p q + b =
      w030968 τ' M p q + ((2 : ℕ) : ℂ) • w778996 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (w030968 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := w537724 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact w513829 g M τ τ' R b hM h2 hτ hτ' hF' w833458

theorem w179858 : w859950 := by
  intro w729139 w357609 w409370 w280628 hJ2 k m hk hm g M hM hd
  exact w929915 w729139 w409370 w280628 hJ2 hM
    (dvd_trans (dvd_mul_right 2 _) hd)
    (w823844 w357609 hk hm g M hM (dvd_trans (dvd_mul_left _ 2) hd))

end w439130.w611278
