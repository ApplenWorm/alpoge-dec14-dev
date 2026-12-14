module
public import P.M84769

@[expose] public section

namespace w439130.w611278

open Matrix

theorem w883566 (g M : ℕ) (hmul : w365179)
    (hfin : w405913) (w708111 : w139830)
    (hcong : w092592 g M) : w744474 g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, w462571⟩ := hfin g γ τ hγ.1 hτ hfix
    exact w708111 _ γ 3 k le_rfl hk w462571 h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have w774790 : w004090 (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, w462571⟩ := hfin g (-γ) τ hneg hτ w774790
    have h1 : -γ = 1 := w708111 _ (-γ) 3 k le_rfl hk w462571 h
    rw [← neg_neg γ, h1]

theorem w813122 (hB : w906586) (hE : w533939)
    (w922230 : w262013) (w147258 : w637888) (w776756 : w861045)
    (hInj : w533293) (w513829 : w364802) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w137641 τ' → w760747 M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          w823174 (M * 2) γ ∧ τ' = w004090 γ τ := by
  obtain ⟨K, hK, w745764⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM w157548 τ τ' hτ hτ' w031074 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ w157548
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ w157548
  have w537724 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 w031074
  obtain ⟨F, w995398, hF⟩ := w922230 g 2 τ τ' le_rfl hτ hτ' (w745764 M hM hKM τ τ' hτ hτ' w537724)
  have hper := w147258 g 2 τ τ' F le_rfl hτ hτ' w995398.continuous hF
  obtain ⟨R, b, hRb⟩ := w776756 g 2 τ F two_pos hτ w995398 hper
  have hF' : ∀ z, w807951 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have w833458 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ w030968 τ M p q + b =
      w030968 τ' M p q + ((2 : ℕ) : ℂ) • w778996 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (w030968 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := w537724 p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact w513829 g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' w833458

theorem w445961 (hB : w906586) (hE : w533939)
    (w922230 : w262013) (w147258 : w637888) (w776756 : w861045)
    (hInj : w533293) (w513829 : w364802) (hS : w879438)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w923195 g M := by
  obtain ⟨K, hK, hC⟩ := w813122 hB hE w922230 w147258 w776756 hInj w513829 g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM w157548 τ τ' hτ hτ' w031074 => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ w157548) τ τ' hτ hτ' w031074
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ w157548)
    (dvd_trans ⟨K * K₂, by ring⟩ w157548) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact w031074

theorem w599402 (hB : w906586)
    (hE : w533939) (w922230 : w262013) (w147258 : w637888)
    (w776756 : w861045) (hInj : w533293) (w513829 : w364802)
    (w297726 : w323473) (hmul : w365179) (w313712 : w318402)
    (hgen : w765251) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w092592 g M := by
  obtain ⟨K, hK, hC⟩ := w813122 hB hE w922230 w147258 w776756 hInj w513829 g
  obtain ⟨τ₀, w242663, w559697⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM w157548 γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left w157548 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ w157548) τ₀ (w004090 γ τ₀) w242663
    (w297726 g γ τ₀ hγ.1 w242663).2 (hγ.2 τ₀ w242663)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have w395457 : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have w647661 : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : w004090 (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 w242663).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' w242663).1, w395457, w313712]
  have w458507 : γ = γ' * (δ * γ) := by rw [← mul_assoc, w647661, one_mul]
  rcases w559697 (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [w458507, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [w458507, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end w439130.w611278
