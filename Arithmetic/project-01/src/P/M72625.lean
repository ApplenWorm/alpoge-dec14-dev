module
public import P.M19553
public import P.M48005

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private def w470146 (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ)
    (k : ℕ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ((Fin g → ℂ) → ℂ) where
  toFun f z := exp (k * q z) * f (A *ᵥ z + ε)
  map_add' f h := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma w388664 (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ)
    (q : (Fin g → ℂ) → ℂ) (a b : ℕ) (f h : (Fin g → ℂ) → ℂ) :
    w470146 A ε q (a + b) (f * h) = w470146 A ε q a f * w470146 A ε q b h := by
  funext z
  simp only [w470146, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Nat.cast_add, add_mul,
    Complex.exp_add]
  ring

private lemma w702344 (A : Matrix (Fin g) (Fin g) ℂ) (hA : IsUnit A.det)
    (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ) (k : ℕ) (F : (Fin g → ℂ) → ℂ) :
    w470146 A ε q k
      (fun w => exp (-(k * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))) = F := by
  funext z
  have hz : A⁻¹ *ᵥ (A *ᵥ z + ε - ε) = z := by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [w470146, LinearMap.coe_mk, AddHom.coe_mk, hz, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem w478942 : w960567.w480240 := by
  intro c₀ L w301784 w388331 w598609 w851231 g
  obtain ⟨hc, w418967⟩ := w388331 g
  have hN := w598609 g _ hc
  beta_reduce
  generalize L g (c₀ g) = N₀ at hN ⊢
  generalize c₀ g = c at hc w418967 hN
  intro a b ha hb τ hτ F hF
  have ha0 : 0 < a := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right ha)
  have w055743 : 0 < b := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hb)
  obtain ⟨γ, hγ, w932917⟩ := w418967 τ hτ
  have w278049 : w137641 (w078386 γ τ) := (w301784 g γ hγ τ hτ).2.1
  obtain ⟨A, ε, q, hA, hT⟩ := w851231 g γ hγ τ hτ
  set T := w470146 A ε q
  set F' : (Fin g → ℂ) → ℂ :=
    fun w => exp (-(((a + b : ℕ) : ℂ) * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))
  have w937032 : T (a + b) F' = F := w702344 A hA ε q (a + b) F
  have hF' : w182735 (a + b) (w078386 γ τ) F' := by
    refine (hT (a + b) (Nat.add_pos_left ha0 b) F').2 ?_
    have : (fun z => exp (((a + b : ℕ) : ℂ) * q z) * F' (A *ᵥ z + ε)) = T (a + b) F' := rfl
    rw [this, w937032]
    exact hF
  have hmem : F' ∈ w837763 a b (w078386 γ τ) :=
    hN a b (le_of_max_le_left ha) (le_of_max_le_left hb) _ w278049 w932917 F' hF'
  have hle : w837763 a b (w078386 γ τ) ≤
      (w837763 a b τ).comap (T (a + b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, h, hf, hh, rfl⟩
    refine Submodule.subset_span ⟨T a f, T b h, (hT a ha0 f).1 hf, (hT b w055743 h).1 hh, ?_⟩
    exact w388664 A ε q a b f h
  have := hle hmem
  rwa [Submodule.mem_comap, w937032] at this

end w439130.w611278
