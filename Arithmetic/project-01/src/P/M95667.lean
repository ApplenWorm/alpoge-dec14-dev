import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open MvPolynomial NumberField Module Matrix Height w439130.V.v817492 w439130.V.w618655 w439130.V.w121505
open w439130.w966260.w930355 (v721114)
open Fintype (card)

private theorem w591181 (a β : ℕ) : 4 * (a ^ 2 + 1) ≤ w314825 0 (w252182 a β) := by
  have w463900 : Nat.log 2 (w252182 a β) = (a + 11) ^ 163 * (β + 1) := by
    unfold w252182
    exact Nat.log_pow (by norm_num) _
  have ha : a ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold w314825
  rw [w463900]
  generalize (a + 11) ^ 163 * (β + 1) = n at ha ⊢
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : 4 * (a ^ 2 + 1) ≤ 2 ^ (a + a + 2) := by
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul h1 h1]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))

private theorem w330972 {F κ ι : Type} [Field F] [CharZero F] (M : Matrix κ ι ℚ)
    (h : LinearIndependent F (M.map (Rat.cast : ℚ → F)).row) : LinearIndependent ℚ M.row := by
  have hQ : LinearIndependent ℚ (M.map (Rat.cast : ℚ → F)).row :=
    h.restrict_scalars (by
      intro x y hxy
      simp only [Rat.smul_one_eq_cast] at hxy
      exact_mod_cast hxy)
  refine LinearIndependent.of_comp (AlgHom.compLeft (Algebra.ofId ℚ F) ι).toLinearMap ?_
  convert hQ using 1
  ext i l
  change Algebra.ofId ℚ F (M i l) = _
  simp

theorem w924528 : w453498 := by
  intro hreg hsum w855606 w107972 F σ _ _ _ a β X L N J 𝒢 𝒢' ε c τ hph w513829 hs hγ w748681 w262821 hc hτ hU hli f₀
  have w224482 := w591181 a β
  set S := w314825 0 (w252182 a β)
  have w001722 : w442725 a β = S ^ 4 := rfl
  set A := w442725 a β
  have hSA : S ≤ A := by rw [w001722]; exact Nat.le_self_pow (by norm_num) S
  have w817024 : 2 * S ≤ A := by
    have h3 : 2 ≤ S ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
    calc 2 * S = S * 2 := mul_comm _ _
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left _ h3
      _ = A := by rw [w001722]; ring
  have w179552 : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hγ
  have hsA : 𝒢.s ≤ A := w262821.1
  have hX : 2 ≤ X := w262821.2.2.1
  have w380507 : card (σ × Fin (finrank ℚ F)) ≤ 2 ^ A :=
    w179552.trans ((by linarith : a ^ 2 ≤ S).trans (hSA.trans Nat.lt_two_pow_self.le))
  have w862524 : S ≤ size L :=
    hSA.trans (w748681.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have w740289 : ∀ l, v721114 X (size L) (τ l) := by
    intro l
    obtain ⟨w795580, hnorm⟩ := hτ l
    exact ⟨w795580.trans w862524, hnorm.trans ((Nat.pow_le_pow_left (by omega) S).trans
      (Nat.pow_le_pow_right (by omega) w862524))⟩
  have hmem : ∀ k, c k ∈ 𝒢.z.A := fun k => (hc k).1.1
  have w238721 : ∀ l, 𝒢.w799124 X (L + w353121 A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X L).2.2.2.1 _ c (τ l) hsA w748681 hX w380507 (fun k => (hc k).1) (w740289 l)
  have w051163 : ∀ l, 𝒢.w799124 X (L + w353121 A 1 + w353121 A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X (L + w353121 A 1)).1 X _ (f₀ l) (by omega) le_rfl (by omega) (w238721 l)
  obtain ⟨w483853, hrows⟩ := w855606 hreg ℚ F 𝒢 𝒢' ε A X (L + w353121 A 1) (Fin N) f₀ w262821 w238721
  have hj : ∀ l, ε.j (f₀ l) = aeval (ε.j ∘ c) (τ l) := fun l =>
    (w107972 ℚ 𝒢 _ c (τ l) hmem).2.2 𝒢'.K ε.j
  have w961853 : ∀ l, 𝒢.z.val (f₀ l) = aeval (𝒢.z.val ∘ c) (τ l) := fun l =>
    (w107972 ℚ 𝒢 _ c (τ l) hmem).2.1
  have w694374 : ∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F) := by
    intro l
    rw [← hj l, w483853 l, eq_ratCast]
  have w122850 : 𝒢'.w581994 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.w581994 𝒢.D f₀).map Rat.cast := by
    have w990265 : (fun l => aeval (ε.j ∘ c) (τ l)) = ε.j ∘ f₀ := funext fun l => (hj l).symm
    rw [w990265, hrows]
    ext i l
    simp [eq_ratCast]
  have w713276 : ∀ l, 𝒢.z.val (f₀ l) ≠ 0 := fun l h => (hU.2 l).2 (by rw [w694374 l, h, Rat.cast_zero])
  have w835500 : N ≤ 2 * S := by simpa using hU.1
  have hnum : 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ A := by
    have h1 : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S * S :=
      (by linarith : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S).trans (Nat.le_mul_self S)
    calc 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F)))
        = S * S * (2 * (1 + 2 * card (σ × Fin (finrank ℚ F)))) := by ring
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ h1
      _ = A := by rw [w001722]; ring
  have hH := hsum hph _ N S A τ (𝒢.z.val ∘ c) J hτ (fun k => (hc k).2) w513829 w835500 hnum
  have w244452 : ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) ≤ A * J :=
    calc ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) = ∑ l, logHeight₁ (aeval (𝒢.z.val ∘ c) (τ l)) :=
          Finset.sum_congr rfl fun l _ => by rw [w961853 l]
      _ ≤ A * J := hH
  rw [w122850] at hli
  exact ⟨⟨⟨by rw [Fintype.card_fin]; exact w835500.trans w817024, fun l => ⟨w051163 l, w713276 l⟩⟩, w244452⟩,
    w330972 _ hli, w694374, w122850⟩

end w439130.V.w121505.w416015.w139989
