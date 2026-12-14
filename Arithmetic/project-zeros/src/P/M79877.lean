module

public import P.M65761
public import P.M77663
public import P.M09494
public import P.M63853
public import P.M35616
public import P.M00742
public import P.M31280
public import P.M23469
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem index (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n m F : ℕ) (f : ι → w263970 L) (Λ : ℝ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ n → n ≤ m → F ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ a τ j, f a τ j ≤ n) → (∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.w646443) →
      (∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0) →
      (∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.w889942 x = E.w889942 y → x = y) →
      (∀ V, E.w454603 (w755153 f) V ≤ F) → (∀ a τ j, f a τ j ≠ 0 → E.w368455 (j + 1) ≤ Λ) →
      (F : ℝ) * Λ / E.P ≤ E.A → 0 ≤ Λ →
      ∃ σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ, (∀ V j, 0 ≤ σ V j) ∧ (∀ V j, σ V j ≤ F * Λ / E.P) ∧
        w354910.w662836 E.g m (E.w740982 (E.w409180 σ F)) ∧ E.w328791 m F (E.Z ^ k)⁻¹ (E.w740982 (E.w409180 σ F)) ∧
        ∀ (q : ℕ) [NeZero q] (X : w131897 → w778835 E.w.D q), w668408 E.w E.sc m q → E.w450967 m (2 * F) q →
          (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
          (E.A : ℝ) * w850857 m (E.w740982 (E.w409180 σ F)) + E.v167553 (w755153 f) -
              (Real.sqrt E.N₁)⁻¹ * ∑ a, ∑ τ, ∑ j ∈ Finset.range E.w646443,
                w225675 (E.ℛ.w293067 (E.v500975 (w637528 τ j (f a τ j))) q X) * w225675 (E.v911147 (σ (E.w889942 (τ, j))) F X) -
              E.g.β * (E.Z ^ k)⁻¹ ≤
            ∑ a, E.S.b (E.ℛ.w293067 (E.v500975 (f a)) q X) (E.S.v885041 (E.A • E.ℛ.w293067 (E.w740982 (E.w409180 σ F)) q X)) := by
  intro κ k
  obtain ⟨w229224, hR⟩ := w000242 hH k
  obtain ⟨w593578, hP⟩ := w334452 hH (k + κ + 4)
  obtain ⟨cS, hS⟩ := w385952 hH (k + κ + 4)
  obtain ⟨cN, hN⟩ := w732280 (L := L)
  refine ⟨max (max w229224 w593578) (max cS (max cN (k + 4))), ?_⟩
  intro E hE ι _ _ n m F f Λ hcard hn hnm w115941 w677183 hmn w578199 hbelow hdisj w313712 w730263 w974735 w497236 hΛ
  classical
  have h : E.w745515 f n m F Λ :=
    ⟨hn, hnm, w115941, w677183, hmn, w578199, hbelow, hdisj, w313712, w730263, w974735, w497236, hΛ⟩
  have hR' := hR E (hE.mono (le_max_of_le_left (le_max_left _ _))) f n m F Λ h
  have hu : (100 : ℝ) ≤ E.Z := E.w472339
  have hu0 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.w751549
  have hT : E.Z ^ (k + 4) ≤ E.sc.T :=
    (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).2.1
  have hmem : ∀ τ j, j < E.w646443 → E.w889942 (τ, j) ∈ E.v908082 := by
    intro τ j hj
    unfold v908082
    exact Finset.mem_image.2 ⟨(τ, j), by simp [hj], rfl⟩
  let σ' : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ := fun V => if V ∈ E.v908082 then E.w784329 (w755153 f) V else 0
  have w463983 : ∀ V j, 0 ≤ σ' V j := by
    intro V j
    by_cases hV : V ∈ E.v908082
    · simp only [σ', if_pos hV]
      exact v349236.v601317.w218546 (fun i _ => E.w842665 _ V i) j
    · simp only [σ', if_neg hV, Pi.zero_apply, le_refl]
  have w435702 : ∀ V j, σ' V j ≤ F * Λ / E.P := by
    intro V j
    by_cases hV : V ∈ E.v908082
    · simp only [σ', if_pos hV]
      exact E.w097801 h hV j
    · simp only [σ', if_neg hV, Pi.zero_apply]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ) (Nat.cast_nonneg _)
  have w125360 : E.w409180 σ' F = E.w409180 (E.w784329 (w755153 f)) F := by
    funext τ j l
    unfold w409180
    by_cases h1 : j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ l < F
    · have hV : (τ, j) ∈ E.v908082 := by
        have := hmem τ j h1.1
        rwa [h1.2.1] at this
      simp only [if_pos h1, σ', if_pos hV]
    · simp only [if_neg h1]
  refine ⟨σ', w463983, w435702, w125360 ▸ hR'.1, w125360 ▸ hR'.2, ?_⟩
  intro q _ X hadm w441826 hq hX
  rw [w125360]
  have w351366 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.w646443,
      w225675 (E.ℛ.w293067 (E.v500975 (w637528 τ j (f a τ j))) q X) * w225675 (E.v911147 (σ' (E.w889942 (τ, j))) F X) =
        ∑ τ, ∑ j ∈ Finset.range E.w646443, w225675 (E.ℛ.w293067 (E.v500975 (w637528 τ j (f a τ j))) q X) *
          w225675 (E.v911147 (E.w784329 (w755153 f) (E.w889942 (τ, j))) F X) := by
    intro a
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [σ', if_pos (hmem τ j (Finset.mem_range.1 hj))]
  simp only [w351366]
  set Θ := E.w409180 (E.w784329 (w755153 f)) F with hΘ
  set n0 := E.S.v885041 (E.A • E.ℛ.w293067 (E.w740982 Θ) q X) with w143865
  have w040360 : E.w323743 m (E.w740982 Θ) q := ⟨le_trans hn hnm, hmn, w677183, hR'.1, hadm⟩
  obtain ⟨hvol, hdist⟩ := hN E (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    m q (E.w740982 Θ) X w040360 hX
  have w910240 : E.v886155 m F q := E.w171800 w441826
  have w896231 : (F : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F : ℝ) ≤ m := by exact_mod_cast w115941
    have h2 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set x := E.g.β * (E.Z ^ (k + κ + 4))⁻¹ with hx
  have w394419 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.w646443,
      E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ j (f a τ j))) q X) n0 - x ≤ E.S.b (E.ℛ.w293067 (E.v500975 (f a)) q X) n0 := by
    intro a
    exact hS E (hE.mono (le_max_of_le_right (le_max_left _ _))) m F q (f a) X n0 (le_trans hn hnm) w896231
      (fun τ j => le_trans (w578199 a τ j) hnm) (w313712 a)
      (fun V => le_trans (E.w092943 (fun τ j =>
        Finset.single_le_sum (f := fun b => f b τ j) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)) V)
        (w730263 V))
      (E.w813709 (f a) (fun τ j => le_trans (w578199 a τ j) hnm) (le_trans hn hnm) hmn w677183 hadm)
      w910240 hX hvol hdist
  have w347990 : ∀ a τ j, E.w348346 * ∑ l ∈ Finset.range (f a τ j),
        E.w726304 (w755153 f) (E.w889942 (τ, j)) (E.w134352 j) l -
      (Real.sqrt E.N₁)⁻¹ * (w225675 (E.ℛ.w293067 (E.v500975 (w637528 τ j (f a τ j))) q X) *
        w225675 (E.v911147 (E.w784329 (w755153 f) (E.w889942 (τ, j))) F X)) - x ≤
      E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ j (f a τ j))) q X) n0 := by
    intro a τ j
    by_cases hz : f a τ j = 0
    · rw [hz, E.w327817, E.w425147, E.w498301]
      have : 0 < x := by positivity
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      linarith
    · have := hP E (hE.mono (le_max_of_le_left (le_max_right _ _))) f n m F Λ q X a τ j h hz hadm w441826 hq hX
      rw [← mul_assoc]
      exact this
  have w703883 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range E.w646443) => w347990 a τ j
  have w182475 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w394419 a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at w703883 w182475
  have hreg := E.w567214 h (fun V k l => E.w726304 (w755153 f) V k l)
  have hst := E.w995063 (w755153 f) w730263
  have w749115 := E.w375140 σ' w115941 w463983 (fun V j => le_trans (w435702 V j) w497236)
  rw [w125360] at w749115
  have w685733 : ∑ V ∈ E.v908082, E.w348346 * ∑ j ∈ Finset.range F, σ' V j =
      E.w348346 * ∑ V ∈ E.v908082, ∑ j ∈ Finset.range F, E.w784329 (w755153 f) V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [σ', if_pos hV]
  rw [w685733] at w749115
  obtain ⟨hc1, w009678, w308160, w239942⟩ := E.w074406 (ι := ι) κ hcard
  have key : ∀ (y : ℝ) (κ' j : ℕ), 0 ≤ y → y ≤ E.Z ^ κ' → y * (E.Z ^ (j + κ'))⁻¹ ≤ (E.Z ^ j)⁻¹ := by
    intro y κ' j hy0 hy
    rw [pow_add, mul_inv]
    calc y * ((E.Z ^ j)⁻¹ * (E.Z ^ κ')⁻¹) = (E.Z ^ j)⁻¹ * (y * (E.Z ^ κ')⁻¹) := by ring
      _ ≤ (E.Z ^ j)⁻¹ * 1 := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact hy
      _ = (E.Z ^ j)⁻¹ := mul_one _
  have e1 : (Fintype.card ι : ℝ) * x ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have hc : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 2) := le_trans hcard (pow_le_pow_right₀ (by linarith) (by omega))
    have := key _ (κ + 2) (k + 2) (Nat.cast_nonneg _) hc
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)
        = E.g.β * ((Fintype.card ι : ℝ) * (E.Z ^ (k + κ + 4))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have e2 : (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.w646443 : ℝ) * x)) ≤
      E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have := key _ (κ + 2) (k + 2) (by positivity) hc1
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.w646443 : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)))
        = E.g.β * ((Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.w646443 * (E.Z ^ (k + κ + 4))⁻¹) := by
          ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have w578794 : ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ) ≤ E.Z ^ 3 := by
    calc ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ) ≤ ∑ _V ∈ E.v908082, (F : ℝ) :=
          Finset.sum_le_sum fun V _ => by exact_mod_cast w730263 V
      _ = (E.v908082.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ E.Z ^ 2 * E.Z := by
          have h1 : (F : ℝ) ≤ E.Z := le_trans (by exact_mod_cast w115941) w677183
          exact mul_le_mul w009678 h1 (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ 3 := by ring
  have w694113 : E.w348346 * (E.g.β / E.sc.T * ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have w404670 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hT
    have hs0 : 0 ≤ ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : E.g.β / E.sc.T * ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
      have h2 : E.g.β / E.sc.T ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
      have h3 := key (∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ)) 3 (k + 1) hs0 w578794
      rw [show k + 1 + 3 = k + 4 by ring] at h3
      calc E.g.β / E.sc.T * ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ)
          ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ * ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hs0
        _ = E.g.β * ((∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ)) * (E.Z ^ (k + 4))⁻¹) := by ring
        _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
    have h4 : 0 ≤ E.g.β / E.sc.T * ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ) := by positivity
    calc E.w348346 * (E.g.β / E.sc.T * ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ))
        ≤ 1 * (E.g.β / E.sc.T * ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ)) :=
          mul_le_mul_of_nonneg_right w239942 h4
      _ = E.g.β / E.sc.T * ∑ V ∈ E.v908082, (E.w454603 (w755153 f) V : ℝ) := one_mul _
      _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := h1
  have w033666 : 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 1 := by rw [pow_one]; linarith
    have h1 := key 2 1 (k + 1) (by norm_num) hZ2
    rw [show k + 1 + 1 = k + 2 by ring] at h1
    have h3 : 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
      have h5 : (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ / 2 := by
        have := key 2 1 k (by norm_num) hZ2
        linarith
      have w911673 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by linarith
      linarith
    calc 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹
        = E.g.β * (2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
  rw [hreg] at w703883
  linarith

end w920300.w541013

end
