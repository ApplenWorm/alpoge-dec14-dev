module
public import P.M78556
public import P.M53611

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace w864845

open w705231

variable {p : ℕ} [Fact p.Prime]

theorem v728609 (S : Finset SL(2, ZMod p)) : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : S.card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_le_univ S).trans
      (Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem w490050 (w173605 : w329839) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : w106290 ρ) (S : Finset SL(2, ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖w349535 κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * w349535 κ s τ y) = μ' ^ k * w849359 ρ γ (w349535 κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * w082244 ρ S (w349535 κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have hsum : μ ^ k * w082244 ρ S (w349535 κ s τ) x =
      ∑ h ∈ S, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * w349535 κ s τ y) := by
    simp only [w082244, w849359, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => by ring
  have inner : ∀ h : SL(2, ZMod p),
      ‖σ (∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * w349535 κ s τ y))‖ ≤
        (p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) := by
    intro h
    rw [map_sum]
    have hb := w115724 Finset.univ
      (fun y => σ ((∏ i, ρ h (x i) (y i)) * (μ ^ k * w349535 κ s τ y))) (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))
      (fun y _ => by
        rw [map_mul, hconj, norm_mul, norm_mul, norm_pow, map_prod, norm_prod]
        calc (∏ i, ‖σ (ρ h (x i) (y i))‖) * (‖μ'‖ ^ k * ‖w849359 ρ γ (w349535 κ s τ') y‖)
            ≤ 1 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) :=
              mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
                  w173605 p ρ hw σ h (x i) (y i))
                (mul_le_mul_of_nonneg_left (w505339 w173605 hw γ hM y) (by positivity))
                (by positivity) zero_le_one
          _ = ‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M) := one_mul _)
    rwa [Finset.card_univ, w989543, Nat.cast_pow] at hb
  have w646646 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [hsum, map_sum]
  calc _ ≤ (S.card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        w115724 _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact v728609 S

end w864845

open w705231 w864845 in
theorem w362169 : w864845 := by
  intro w171548 hC w601432 w263329 w004449 w173605 w743471 hDL F _ _ W p n s k _ κ ρ S L _ _ _ z hΔ hp ht hs hw hz σ x
  obtain ⟨ι, τ, μ, w245098, w762176⟩ := hz
  obtain ⟨σ', hσ'⟩ := w004449 L ι σ
  have w122007 := w900196 hp
  have w796932 : 20 ≤ p := le_trans (by norm_num) w122007
  have hP : (10 : ℝ) ^ 7 ≤ p := by exact_mod_cast w122007
  have hrel : 1728 * ι (algebraMap F L W.Δ) =
      ι (algebraMap F L W.c₄) ^ 3 - ι (algebraMap F L W.c₆) ^ 2 := by
    have h := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have w881007 : 1728 * σ' (ι (algebraMap F L W.Δ)) =
      σ' (ι (algebraMap F L W.c₄)) ^ 3 - σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    have h := congrArg σ' hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have w579870 : σ' (ι (algebraMap F L W.Δ)) ≠ 0 := by
    rw [hσ']; exact (map_ne_zero σ).2 ((map_ne_zero _).2 hΔ)
  have w523213 : σ' (ι (algebraMap F L W.c₄)) ^ 3 ≠ σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    intro h
    apply w579870
    have h' := w881007
    rw [h, sub_self] at h'
    simpa using h'
  obtain ⟨τ', μ', hfd, w768060, -, -⟩ := w601432 _ _ w523213
  obtain ⟨γ, hγ⟩ := w941442 w171548 hC w263329 w796932 ht hs hw σ' w245098 w768060
  have hκ : ∀ v, κ v ^ 2 ≤ 1 := fun v => by rw [hs.1 v]; split_ifs <;> norm_num
  have hθ : ∀ y : Fin 3 → ZMod p, ‖w349535 κ s τ' y‖ ≤ 1000 * (p : ℝ) ^ 2 * ‖ModularForm.eta τ'‖ ^ s := by
    intro y
    rw [w349535, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((w743471 p κ τ' hκ hfd).2 y) (by positivity)
  have hnum := w490050 w173605 hw S σ' _ hθ hγ x
  have w401600 : σ (z x) = σ' (μ ^ k * w082244 ρ S (w349535 κ s τ) x) := by rw [← hσ', w762176]
  have w274796 : σ (algebraMap F L W.Δ) = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [← hσ']; exact w598673 w881007 w768060
  have w115057 : σ (algebraMap F L (w420111 W)) =
      ModularForm.E₄ τ' ^ 3 / ModularForm.discriminant τ' := by
    have e1 : σ (algebraMap F L (w420111 W)) =
        σ' (ι (algebraMap F L W.c₄)) ^ 3 / σ (algebraMap F L W.Δ) := by
      simp only [w420111, map_div₀, map_pow, hσ']
    have hμ' := w768060.1
    rw [e1, w768060.2.1, w274796]
    field_simp
  have hm : 0 < ‖μ'‖ := norm_pos_iff.2 w768060.1
  have he : 0 < ‖ModularForm.eta τ'‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ'.im_pos)
  have hD : ‖ModularForm.discriminant τ'‖ = ‖ModularForm.eta τ'‖ ^ 24 := by
    rw [ModularForm.discriminant, norm_pow]
  rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, w401600, w274796, w115057, norm_mul, norm_pow]
  exact w431075 (ht.2.2.imp (fun h => h.2) (fun h => h.2)) hP (norm_nonneg _) hnum hm he hD
    (w559637 hDL hfd) (le_max_left _ _)

end w439130.v262029.v131027
