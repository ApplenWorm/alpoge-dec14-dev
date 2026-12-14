import P.M47652
import P.M92028
import P.M17474

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w645496 IntermediateField
variable {g : ℕ}

open w810138.w645496.T in
theorem w128042 (h2 : v972529) (d1 : w514288) (f1 : w230523.w459039) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) :
    ∃ C : ℕ, ∀ (τ : w300491 g) (k : w870640) (S : Finset (w300491 g)), FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
      (∀ σ, v050344 k σ → ∃ (τ' : w300491 g) (u : _) (γ : w467740 g), w180751 σ τ τ' u ∧ v089970 γ.1 τ' ∈ S) →
        ∃ k₁, k ≤ k₁ ∧ w231743 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card) := by
  classical
  have w561542 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (w529675 g M → w529675 g M)) ×ˢ
    Fintype.piFinset fun _ : w529675 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, w560602⟩ := f1 k (w529675 g M × w529675 g M) (fun p => v455516 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * w814753 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * w814753 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, w269957, v⟩ := m.val
      obtain ⟨π, ζ, w617143, -, w020316⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := w020316 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff w561542.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 w838305 using fun c : w529675 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (w814753 M τ c) = κ / s * (ξ c / ζ (f c) * w814753 M (v089970 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using w617143 (f c)
        rw [w838305] at this
        rw [s2, show σ (w814753 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), v089970 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset w561542 _).2 (by rw [div_pow, x1, w617143, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [v455516, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero w269957 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => w560602 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

open w230523 in
theorem w909425 (w079641 : v972529) (base : w810138.w006228) (a1 : w496287) (w560602 : w347176) (d : w514288) (c2 : w817818) (g : ℕ) :
    w143928 fun M => ∀ (τ : w300491 g) k σ, w231743 M k τ → v050344 k σ → ∃ u, w180751 σ τ τ u ∧ w810138.w217070 M (u M) 1 := by
  refine w188696 (w258983 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨w258653, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast w922891 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (w414807 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), w416358] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : w810138.w217070 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, w269957, h⟩ := mk.val
  replace h : ∀ c, σ (w814753 M τ c) = κ * w814753 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [w540329] at p
    rw [w991726 d hk.1, w991726 d mk.tgt, ← w698239 d hk.1, h M _ (by positivity) dvd_rfl, w698239 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := w230523.w343131.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, v040221, v040221, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, w744651⟩ := B.w344779 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 w744651 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * w814753 M τ c₀ / σ (w814753 M τ c₀), div_ne_zero (mul_ne_zero w269957 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [v455516, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have w545248 := (B.w602365 γ hγ).imp (w628060 (w258653.mul_left 2)) (w628060 (w258653.mul_left 2))
  have w485701 : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (w205267.1 (mk.w555095 M _ (by positivity) w485701)).trans (w205267.1 (w628060 w485701 u1))
  have m1 := (w560602 g).1 σ _ _ _ _ _ _ mk ((w560602 g).2 γ τ' mk.tgt w545248)
  obtain e | e := (B.w602365 γ hγ).imp (w628060 (Dvd.intro_left 2 rfl)) (w628060 (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [w205267, map_mul, u4, map_one, mul_one] using e⟩
  · have w066881 := (w560602 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (w205267.2 rfl))
    rw [(w079641 g).1 (Subtype.val (⟨-1, _⟩ : w467740 g)), show v886128 (-1 : v460876 g ℤ) = -1 from (w589972 _).trans (congrArg _ w005516),
      ((w079641 g).2.2.1 _).2] at w066881
    exact ⟨_, (w560602 g).1 σ _ _ _ _ _ _ m1 w066881, by
      simp only [w205267, map_mul, u4, w205267.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩

theorem w322376 (l1 : v804937) (w079641 : v972529) (base : w810138.w006228) (a1 : w496287) (w271599 : w514288) (c2 : w230523.w817818) (f1 : w230523.w459039) (g : ℕ) :
    ∃ C : ℕ, ∀ (k : w870640) (τ : w300491 g) (S : Finset (w300491 g)), FiniteDimensional ℚ k →
      (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ (τ' : w300491 g) (u : _) (γ : w467740 g), w180751 σ τ τ' u ∧ v089970 γ.1 τ' ∈ S) →
        ∃ k' : w870640, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ C * Module.finrank ℚ k * S.card ∧
          ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := w258983 (base g 1 one_pos) (w909425 w079641 base a1 (w994896.w149037 l1 w079641) w271599 c2 g)
  have hM : 0 < 3 * M₀ := by omega
  obtain ⟨⟨-, 𝒯, b⟩, w731638⟩ := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  obtain ⟨C, w748634⟩ := w128042 w079641 w271599 f1 b hM
  have w174531 : IsIntegral ℚ _ := ((w143326 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional w174531
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := w748634 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := w731638 τ k₁ σ b s
    exact ⟨v, x, w205267.2 ((w205267.1 (x.w555095 3 M hM d3)).trans (w205267.1 (w628060 d3 y)))⟩

end w581521.w418758
