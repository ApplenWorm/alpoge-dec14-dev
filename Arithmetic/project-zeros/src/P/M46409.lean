module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M75761
public import P.M31956

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w149711 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧
    ∀ A : ℝ, ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (w007812 : ℕ) (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ w007812 →
    (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : w908784 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      (∃ ζ : ∀ α : σ₀ × Fin (r + 1), w551197 w sc q' ((w476590 r (g α.1) α.2).w321324 h η),
        (∀ α, w648824.w464626 (ζ α)) ∧
        w623087 (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) (w889322.v361912 fun α => (ζ α).tow889322)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))))) ∧
      w648824.w974681 sc (fun α : σ₀ × Fin (r + 1) => (w476590 r (g α.1) α.2).w321324 h η)
        (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨w425516, hN⟩ := w948406.w870347 hH hT
  obtain ⟨w123429, hA⟩ := w948406.w308437 hH hT
  refine ⟨max w425516 w123429, fun ce hce => ?_⟩
  obtain ⟨w240050, hN⟩ := hN ce (le_of_max_le_left hce)
  obtain ⟨CA, hA⟩ := hA ce (le_of_max_le_right hce)
  refine ⟨max (max w240050 CA) 1, le_max_right _ _, fun A => ?_⟩
  obtain ⟨cN, hN⟩ := hN (max (max w240050 CA) 1) ((le_max_left w240050 CA).trans (le_max_left _ _)) A
  obtain ⟨w929975, hA⟩ := hA (max (max w240050 CA) 1) ((le_max_right w240050 CA).trans (le_max_left _ _)) A
  refine ⟨max cN w929975, ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580 w306891 w299581 w643135 w164070 w739633 h21 w209487 h23 w777271 S
  exact ⟨hN (max cN w929975) (le_max_left _ _) Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580 w306891 w299581 w643135 w164070 w739633 h21 w209487 h23 w777271 S,
    hA (max cN w929975) (le_max_right _ _) Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580 w306891 w299581 w643135 w164070 w739633 h21 w209487 h23 w777271 S⟩

end w920300.v599355
