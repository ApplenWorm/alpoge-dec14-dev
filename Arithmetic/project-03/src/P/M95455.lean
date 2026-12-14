module
public import P.M84517

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial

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

theorem w867650 : w221487 := by
  intro hD hV hC g
  obtain ⟨k, hk, w469651⟩ := hC g
  obtain ⟨m, hm, w692779⟩ := hD g 2 k two_pos (dvd_refl 2) hk
  refine ⟨m, hm, fun M hM hmM τ τ' hτ hτ' w031074 z => ?_⟩
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := w469651 τ' hτ' (w352600 2 τ z) hy fun G hG w307406 => by
    refine w692779 τ G hτ hG (fun p q => ?_) z
    rw [w588761 τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := w031074 (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := w307406 (w030968 τ' (m * c) (fun j => (c : ℤ) * p j) fun j => (c : ℤ) * q j)
    rw [heq, w310208 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

end w439130.w611278
