import P.M94390
import P.M34456
import P.M53760
import P.M05302
import P.M59894
import P.M15990
import P.M35734
import P.M97048

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w450960 (w418712 : w572932) (w914480 : w816185)
    {B N : ℕ → ℕ → ℕ} (hF : w689213 B) (hS : w691623 N) :
    w219184 (w620422 B N) := by
  intro k H a u hu r hr s β Q w365541 hstab m hm
  classical
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have h1 := w365541.2.2.2 m
    rw [w321188, Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h2 : u (w558593 k * m + r) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨K, _, _, σ, τ, w795580, hτ, w005232⟩ := hF k H a u hu
  obtain ⟨t, w304611, w374916, w516666, hD0, w826361, w480332, hQb, w197104⟩ := w005232 r hr
  obtain ⟨w725415, -, -⟩ := w914480 k H a u hu r hr s β Q w365541
  have w159470 : ∀ i, ∃ j, σ (w304611 j) = β i ∧ C (σ w516666)⁻¹ * (w374916 j).map σ = Q i := fun i =>
    w910022 w418712 w365541.1 w365541.2.1 w365541.2.2.1 w197104.1 w197104.2.1
      (fun m => (w365541.2.2.2 m).symm.trans (w197104.2.2.2 m)) i
  choose f w509041 w606310 using w159470
  have w774704 : ∀ x : K, w091271 (B k H) x → w321066 x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : w091271 ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := w275519 K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : w321066 x = w819823 ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, w321066 (x * y) ≤ w321066 x + w321066 y :=
    fun x y => (w930033 w070094 K x y).1
  have hinv : ∀ x : K, w321066 x⁻¹ = w321066 x := fun x => by
    simpa using w326956 w070094 K x (-1)
  have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
  obtain ⟨w980798, w500163⟩ : ∃ w980798 : Fin s → K, w980798 = fun i => w304611 (f i) := ⟨_, rfl⟩
  obtain ⟨w642604, hPK⟩ : ∃ w642604 : Fin s → K[X], w642604 = fun i => C w516666⁻¹ * w374916 (f i) := ⟨_, rfl⟩
  have w979449 : (fun i => σ (w980798 i)) = β := funext fun i => by rw [w500163]; exact w509041 i
  have w775050 : (fun i => (w642604 i).map σ) = Q := funext fun i => by
    rw [hPK]
    simp only
    rw [Polynomial.map_mul, map_C, map_inv₀]
    exact w606310 i
  have hα0 : ∀ i, w980798 i ≠ 0 := fun i h0 => w365541.2.1 i (by
    have h1 : σ (w980798 i) = β i := congrFun w979449 i
    rw [← h1, h0, map_zero])
  have w066438 : ∀ i, w321066 (w980798 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := w774704 _ (w480332 (f i))
    rw [w500163]; push_cast; linarith
  have w627885 : ∀ i j, w321066 ((w642604 i).coeff j) ≤ ((2 * B k H : ℕ) : ℝ) := fun i j => by
    rw [hPK]
    simp only
    rw [coeff_C_mul]
    have h1 := hmul w516666⁻¹ ((w374916 (f i)).coeff j)
    rw [hinv] at h1
    have h2 := w774704 _ (hQb (f i) j)
    have h3 := w774704 _ w826361
    push_cast
    linarith
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have w305288 : ∀ i, (Q i).natDegree ≤ k := fun i => by
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have w248363 : (Finset.univ.sup fun i => (w642604 i).natDegree) ≤ k := Finset.sup_le fun i _ => by
    have h1 : (w642604 i).natDegree = (Q i).natDegree := by
      rw [← congrFun w775050 i, natDegree_map_eq_of_injective σ.injective]
    rw [h1]
    exact w305288 i
  obtain ⟨L, c, E, y, w262360, -, -, w871607, hch, w744135, w688553, -, hpos, w000881⟩ :=
    w379103 σ τ hτ s (2 * B k H) w980798 w642604 hα0 w066438 w627885
  rw [w979449, w775050] at hpos w000881
  set d := Module.finrank ℚ K with hd
  set D₀ := w684701 s (w803121 s d (2 * (2 * B k H) * w026530 d)) with w341762
  set hc := 2 * (2 * B k H) + 2 * (2 * B k H) * w026530 d + 2 with w270960
  set X₀ := w044096 d s (2 * s) D₀ k hc with w640087
  have hg : ∀ r' ε, r' < L → ε < 2 → ∀ x : ℝ, (X₀ : ℝ) < x → ∀ z, w069693 z →
      0 ≤ (w964535 (fun i => (c r' ε i).eval₂ σ (x : ℂ)) E z).re := by
    intro r' ε hr' hε x hx z hz
    refine w285871 D₀ (c r' ε) E w871607 σ (w688553 r' ε)
      (fun x' hx' => w636754 σ D₀ k hc (c r' ε) E w871607
        (fun i => (w744135 r' ε i).trans w248363) (hch r' ε hr' hε) hx') (w000881 hstab r' ε) hx hz
  have w333756 : (X₀ : ℝ) < m := by
    have h1 : X₀ ≤ w896344 k (B k H) :=
      le_trans (Finset.le_sup (f := fun d => w044096 d s (2 * s)
          (w684701 s (w803121 s d (2 * (2 * B k H) * w026530 d))) k
          (2 * (2 * B k H) + 2 * (2 * B k H) * w026530 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le w795580)))
        (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
          w044096 d n (2 * n)
            (w684701 n (w803121 n d (2 * (2 * B k H) * w026530 d))) k
            (2 * (2 * B k H) + 2 * (2 * B k H) * w026530 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    have h2 : w896344 k (B k H) + 1 ≤ m := (le_max_right _ _).trans hm
    exact_mod_cast (show X₀ < m by omega)
  have hV : 0 ≤ w035868 β Q m m := by
    have w554030 : 2 * (L * (m / 2 / L) + m / 2 % L) + m % 2 = m := by
      rw [Nat.div_add_mod (m / 2) L, Nat.div_add_mod m 2]
    have h1 := hpos (m / 2 % L) (m % 2) (m / 2 / L) (m : ℝ)
      (hg _ _ (Nat.mod_lt _ w262360) (Nat.mod_lt _ (by norm_num)) (m : ℝ) w333756)
    rwa [w554030] at h1
  have w194011 : N k H ≤ m := (le_max_left _ _).trans hm
  have w842435 := hS k H a u hu r hr s β Q w365541 hs0 m w194011
  by_contra hneg
  push_neg at hneg
  have hu0 : (u (w558593 k * m + r) : ℝ) < 0 := by exact_mod_cast hneg
  have := mul_nonpos_of_nonpos_of_nonneg hu0.le hV
  linarith

theorem w117112 : w102962 := by
  have w914480 : w816185 := w349174 w616125 w305472
  obtain ⟨B, hBc, hB⟩ := w744027
  obtain ⟨N, w291209, hN⟩ := w065521 w914480 w744027
  exact ⟨w620422 B N, w692475 hBc w291209,
    w450960 w616125 w914480 hB hN⟩

end w439130.v447140.v204334
