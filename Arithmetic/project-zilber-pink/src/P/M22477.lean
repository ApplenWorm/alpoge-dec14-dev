import P.M33543
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)

theorem w611250 (K n c : ℕ) :
    (((K + 1) ^ n + 1) ^ n + 1) * c * K ^ n ≤ (K + 2) ^ ((n + 1) * n + 1 + c + n) := by
  have s1 : ∀ a e : ℕ, a ≤ (K + 2) ^ e → a + 1 ≤ (K + 2) ^ (e + 1) := by
    intro a e h
    have : 0 < (K + 2) ^ e := by positivity
    rw [pow_succ]
    nlinarith
  have h1 := s1 _ _ (Nat.pow_le_pow_left (show K + 1 ≤ K + 2 by omega) n)
  have h2 := s1 (((K + 1) ^ n + 1) ^ n) ((n + 1) * n) (by rw [pow_mul]; exact Nat.pow_le_pow_left h1 n)
  have h3 : c ≤ (K + 2) ^ c := (Nat.lt_pow_self (by omega)).le
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul h2 h3) (Nat.pow_le_pow_left (by omega) n)

theorem v424036 : w861625 := by
  classical
  intro pos gram g
  let p := (w613553 g × w613553 g) × (w613553 g × w613553 g)
  obtain ⟨c₀, hc₀⟩ := gram p
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, fun G _ y A K B hA hy hB hb => ?_⟩
  let u : w662671 g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ w662671 g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : w619806 fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (w611250 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | w385141 l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : w662671 g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))

end w810138.w527224
