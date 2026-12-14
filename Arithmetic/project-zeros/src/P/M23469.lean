module

public import P.M65761
public import P.M09036
public import P.M77663
public import P.M11702
public import P.M98918
public import P.M42796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : w541013 L)

theorem w567214 {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → w263970 L} {n m F : ℕ} {Λ : ℝ}
    (h : E.w745515 f n m F Λ) (g : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℕ → ℝ) :
    ∑ a, ∑ τ, ∑ j ∈ Finset.range E.w646443, ∑ l ∈ Finset.range (f a τ j), g (E.w889942 (τ, j)) (E.w134352 j) l =
      ∑ V ∈ E.v908082, ∑ k ∈ Finset.range (E.w059872 V), ∑ l ∈ Finset.range (E.w582732 (w755153 f) V k), g V k l := by
  classical
  have w309768 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ,
      ∑ a, ∑ l ∈ Finset.range (f a x.1 x.2), g (E.w889942 x) (E.w134352 x.2) l =
        ∑ l ∈ Finset.range (w755153 f x.1 x.2), g (E.w889942 x) (E.w134352 x.2) l := by
    intro x
    by_cases h0 : ∀ a, f a x.1 x.2 = 0
    · simp [w755153, h0]
    · push_neg at h0
      obtain ⟨a₀, ha₀⟩ := h0
      have hz : ∀ b, b ≠ a₀ → f b x.1 x.2 = 0 := fun b hb => (h.disjoint b a₀ hb x.1 x.2).resolve_right ha₀
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [hz b hb]; simp) (by simp)]
      have hs : w755153 f x.1 x.2 = f a₀ x.1 x.2 :=
        Finset.sum_eq_single a₀ (fun b _ hb => hz b hb) (by simp)
      rw [hs]
  have e1 : ∑ a, ∑ τ, ∑ j ∈ Finset.range E.w646443, ∑ l ∈ Finset.range (f a τ j), g (E.w889942 (τ, j)) (E.w134352 j) l =
      ∑ x ∈ Finset.univ ×ˢ Finset.range E.w646443,
        ∑ l ∈ Finset.range (w755153 f x.1 x.2), g (E.w889942 x) (E.w134352 x.2) l := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => w309768 (τ, j)
  rw [e1]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (L ≃ₐ[ℚ] L) × ℕ => (⟨E.w889942 x, E.w134352 x.2⟩ : Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ))
    (fun p : (Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ) => E.w811641 p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx2 : x.2 < E.w646443 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    exact ⟨Finset.mem_image_of_mem _ hx, (E.w269284 x hx2).2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact (E.w311133 hp.1 hp.2).2
  · intro x hx
    have hx2 : x.2 < E.w646443 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    exact (E.w269284 x hx2).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨V, k⟩ := p
    obtain ⟨hT, hlt⟩ := E.w311133 hp.1 hp.2
    have h2 := E.w269284 (E.w811641 V k) hlt
    rw [hT] at h2
    obtain ⟨w536068, h2b⟩ := h2
    have w578897 : k * E.m₁ ≤ V.2 := (Nat.le_div_iff_mul_le (by linarith [E.w132638])).1
      (Nat.lt_succ_iff.1 hp.2)
    have w053627 : E.w134352 (E.w811641 V k).2 * E.m₁ ≤ V.2 :=
      (Nat.le_div_iff_mul_le (by linarith [E.w132638])).1 (Nat.lt_succ_iff.1 h2b)
    have hsnd := congrArg Prod.snd w536068
    simp only [w811641] at hsnd w053627
    have hmul : E.w134352 (V.2 - k * E.m₁) * E.m₁ = k * E.m₁ := by omega
    have hk : E.w134352 (V.2 - k * E.m₁) = k :=
      Nat.eq_of_mul_eq_mul_right (by linarith [E.w132638]) hmul
    simp only [w811641, Sigma.mk.injEq, heq_eq_eq]
    exact ⟨hT, hk⟩
  · intro x hx
    have hx2 : x.2 < E.w646443 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    obtain ⟨h1, h2⟩ := E.w269284 x hx2
    simp only [w582732, if_pos h2, h1]

theorem w813709 (g : w263970 L) {m q : ℕ} (hg : ∀ τ j, g τ j ≤ m) (h1 : 1 ≤ m) (h2 : m ≤ E.sc.n)
    (h3 : (m : ℝ) ≤ E.Z) (hq : w668408 E.w E.sc m q) : E.w323743 m (E.v500975 g) q := ⟨h1, h2, h3, w481474.w680212 E hg, hq⟩

theorem w171800 {m F q : ℕ} (h : E.w450967 m (2 * F) q) : E.v886155 m F q := by
  obtain ⟨h1, h2, h3⟩ := h
  have w053036 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w787792 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast w053036
  have hP : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨?_, ?_, h3⟩
  · have hu : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := pow_le_pow_right₀ w787792 (by norm_num)
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hu hy) h1
    · have : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hy (by positivity)
      linarith
  · calc E.P ^ F * E.Υ ^ 2 ≤ E.P ^ (2 * F) * E.Υ ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hP (by omega)) (Nat.pow_le_pow_right w053036 (by norm_num))
      _ ≤ q := h2

theorem w092943 {g g' : w263970 L} (h : ∀ τ j, g τ j ≤ g' τ j) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.w454603 g V ≤ E.w454603 g' V := by
  unfold w454603
  exact Finset.sum_le_sum fun x _ => h x.1 x.2

theorem w327817 (τ : L ≃ₐ[ℚ] L) (j q : ℕ) [NeZero q] (X : w131897 → w778835 E.w.D q) :
    E.ℛ.w293067 (E.v500975 (w637528 τ j 0)) q X = 0 := by
  have h0 : E.v500975 (w637528 τ j 0) = 0 := by
    funext τ' k μ
    simp [v500975, w637528]
  rw [h0]
  exact E.ℛ.zero q X

theorem w498301 : w225675 (0 : E.w.W.M.F) = 0 := dist_self _

theorem w425147 (x : E.S.X) : E.S.b 0 x = 0 := by
  simp only [w379801.b, w379801.v485645, w877358.b, w903466.v171606]
  exact w357961.v767560.w050269 _ _

theorem w074406 {ι : Type} [Fintype ι] (κ : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.w646443 ≤ E.Z ^ (κ + 2) ∧
      (E.v908082.card : ℝ) ≤ E.Z ^ 2 ∧ 0 ≤ E.w348346 ∧ E.w348346 ≤ 1 := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w779677 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    have hc : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
      rw [E.w.v462080, ← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [hc]
    have hP2 : (2 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (le_trans (by norm_num) E.w982104)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    calc ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := h2
      _ ≤ (E.P : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have w344882 : (E.w646443 : ℝ) ≤ E.Z := by
    have hK : (E.w646443 : ℝ) ≤ E.g.K := by
      rw [E.w749008]
      push_cast
      have : (1 : ℝ) ≤ E.N₁ := by exact_mod_cast (le_trans (by norm_num) E.w477225)
      nlinarith [(Nat.cast_nonneg E.w646443 : (0 : ℝ) ≤ E.w646443)]
    exact hK.trans E.w755441
  have hη := E.g.w890138
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Fintype.card ι : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * E.w646443 ≤ E.Z ^ κ * E.Z * E.Z := by
          gcongr
      _ = E.Z ^ (κ + 2) := by ring
  · classical
    calc (E.v908082.card : ℝ) ≤ ((Finset.univ ×ˢ Finset.range E.w646443 : Finset ((L ≃ₐ[ℚ] L) × ℕ)).card : ℝ) := by
          unfold v908082
          exact_mod_cast Finset.card_image_le
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.w646443 := by
          rw [Finset.card_product, Finset.card_univ, Finset.card_range]; push_cast; ring
      _ ≤ E.Z * E.Z := by gcongr
      _ = E.Z ^ 2 := by ring
  · unfold w348346
    nlinarith
  · unfold w348346
    nlinarith [E.w530073]

end w920300.w541013

end
