module
public import P.M53833
public import P.M38584
public import P.M59310

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open NumberField w681870

private theorem w462955 (h : w340221) {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
    [Algebra w687479 F] {a : L →+* w687479} {ψ : K →+* F} (hψ : w475692 a ψ) {g : ℕ} {φ : K} {x : Fin g → K} {O : Set K}
    {O' : Set F} (le : ∀ y ∈ O, ψ y ∈ O') (r : w620455 L O (v489398 L φ x)) :
    w620455 w687479 O' (v489398 w687479 (ψ φ) (ψ ∘ x)) := by
  obtain ⟨n, b, f, hb, e⟩ := r
  refine ⟨n, ψ ∘ b, fun j => ψ ∘ f j, fun j => ⟨le _ (hb j).1, fun i => le _ ((hb j).2 i)⟩, ?_⟩
  have := (h L K w687479 F a ψ g (n + 1) (Fin.cons (-φ) b) (Fin.cons x f) hψ.1).1 (by
    simpa [Fin.sum_univ_succ, v489398, neg_add_eq_zero] using e)
  simpa [Fin.sum_univ_succ, v489398, neg_add_eq_zero] using this

public theorem w997456 : w897425 := by
  intro K₀ hP hQ hG hN hM K _ A m hm
  obtain ⟨F, _, _, ψ, G, hψ, w511153, inv, comp⟩ := hG K A m hm
  refine ⟨F, _, _, ψ, hψ, w511153, fun 𝒩 h c hc s => ?_⟩
  obtain ⟨w, hw⟩ := (K₀.w827251 K (algebraMap K w687479)).2.1 s
  have w488929 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap w687479 F (algebraMap K w687479 d) := RingHom.congr_fun hψ.1
  have key : ∀ (v : Valuation F ℝ≥0) t z, w596148 s v (v489398 w687479 (ψ m.coeff) fun j => ψ (m.coord j)) t →
      (∀ y ∈ 𝒩.w461946 z, v (ψ y) ≤ 1) → s.v (algebraMap K w687479 c) * t ≤ 1 := by
    rintro v _ z ⟨w573381, T, χ, hT, e, rfl⟩ le
    refine (hN F s _ (ψ (algebraMap K _ c * m.coeff)) (ψ ∘ fun j => m.coord j)).1 v _
      ⟨w573381, T, ψ (algebraMap K _ c) * χ, hT, ?_, by rw [map_mul, w488929, w573381.const]⟩
      (w462955 K₀.w188922 hψ le (by simpa [v489398, w219925.w876779, mul_smul] using hc z))
    simp only [v489398, map_mul, mul_smul, Function.comp] at e ⊢
    rw [e]
  obtain h | h := h
  · obtain ⟨z, O, k, φ, k₀, hz, hO, w085426, mul, fix⟩ := hP K A 𝒩 w s.p s.prime.pos h
    obtain ⟨T, hT⟩ := w901816.w798887 K _ _ w O _ m.isTranscendenceBasis hO w085426
    obtain ⟨ν, v, j, hν, j₀, w443008, w573381, fr, cut⟩ := hQ K _ F _ ψ hψ _ s w O T φ hw hT
      (((K₀.w625828 K _ _ _).2.2 ((K₀.w566188 K _ _).1 m).1).2.1 T hT.indep) fix
    obtain ⟨χ, e, -⟩ := ((K₀.w625828 w687479 F _ _).2.2 fr.basis).1 (v489398 w687479 (ψ m.coeff) fun j => ψ (m.coord j))
    have w857491 : ∀ i : ℕ, G.pt (ν ^ i) = s.p ^ (k * i) • G.pt (AlgHom.id w687479 F) := fun i => by
      induction i with
      | zero => exact (one_smul ℕ _).symm
      | succ i ih =>
        rw [pow_succ, show ν ^ i * ν = (ν ^ i).comp ν from rfl, ← G.map_pt, comp _ φ ν mul hν, map_nsmul, G.map_pt,
          AlgHom.comp_id, ih, smul_smul, ← pow_add, mul_add, mul_one, add_comm]
    obtain ⟨n, n₀, hn⟩ := (hN F s _ _ _).2 w511153
    have fin : w922246 s (ψ m.coeff) (fun j => ψ (m.coord j)) < ⊤ := lt_top_iff_ne_top.2 fun q => by
      simpa [q, n₀.ne'] using hn s
    refine (mul_le_mul_right (hM F G s _ _ _ _ _ v _ inv fin (Nat.mul_pos k₀ j₀) (w857491 j) w443008 ⟨w573381, _, χ, fr, e, rfl⟩) _).trans ?_
    exact_mod_cast key v _ z ⟨w573381, _, χ, fr, e, rfl⟩ fun y hy => (cut y).1 (by rwa [hz] at hy)
  · simp only [w922246, ENNReal.mul_iSup]
    refine iSup₂_le fun v t => iSup_le fun ht => ?_
    have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
    obtain ⟨z, hz⟩ := w210077 K (𝓞 K) ⊥ A 𝒩 h (v.comap ψ).valuationSubring fun r => by
      rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, w488929, ht.1.const, hw]
      exact w.valuation_le_one r
    exact_mod_cast key v t z ht fun y hy => hz hy

end w439130.w611278.w561494
