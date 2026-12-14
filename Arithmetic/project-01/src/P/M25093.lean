import P.M17130
import P.M24563
set_option autoImplicit false

noncomputable section
namespace w810138.w527224.R
open Matrix Complex Filter Topology w810138.w994896
open w810138.w468798 (v017302)
variable {g : ℕ}

theorem w514522 (l : ℕ) (τ : w300491 g) (a : v574918 g) : w259060 (2 * l) τ a = w864701 τ (((4 * l : ℕ) : ℂ)⁻¹ • w684624 a) := by
  rw [← w447723, w259060]; congr 1; ext i; push_cast; ring
theorem w266338 : ∀ᶠ u in comap im atTop, u ∈ v017302 := (eventually_gt_atTop (0 : ℝ)).comap im
theorem v254817 : (comap im atTop).NeBot := Filter.NeBot.comap_of_surj inferInstance im_surjective
theorem w967314 {f : ℂ → ℂ} {q : ℚ} (h : w383030 f q) (n : ℕ) {a : ℂ} (H : ∀ u ∈ v017302, f u = ex a * f (u + n)) :
    ∃ w : ℤ, a + q * n = w := by
  obtain ⟨c, hc, h⟩ := h
  have := v254817
  have h1 : Tendsto (fun u : ℂ => u + n) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have h2 := (h.comp h1).const_mul (ex (a + q * n))
  refine w126440 (mul_right_cancel₀ hc ((tendsto_nhds_unique_of_eventuallyEq h2 h ?_).trans (one_mul c).symm))
  filter_upwards [w266338] with u hu
  have := w714227 (q * n)
  rw [Function.comp, H u hu, mul_add, w958366, w958366]; field_simp

theorem w976250 (l1 : v804937) (w079641 : v972529) : w753270 := by
  rintro g M ⟨w306891, ⟨𝒯, ⟨hM, -⟩, -⟩, -⟩ c₀ τ z R e l s₀ N s hl w138088 - - hR w595136 w217862 hτ hz hN ha
  obtain ⟨N₀, w221876⟩ : ∃ N₀, R.1 = 1 + N₀ := ⟨R.1 - 1, by abel⟩
  have hχ := w086589 l1 (N := 2) (Or.inl hR)
  rw [w221876, add_sub_cancel_left] at w595136 w217862 ⊢
  have hH : ∀ u ∈ v017302, ∀ n : ℕ, u + n ∈ v017302 := fun u hu n => by simpa [v017302] using hu
  have it : ∀ u ∈ v017302, ∀ n : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, w864701 (τ u) y =
      κ * w864701 (τ (u + (n * e : ℕ))) (y + (n : ℂ) • w871141 N₀ *ᵥ y) := fun u hu n => by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      obtain ⟨a, -, b, -⟩ := hτ _ (hH u hu (n * e))
      obtain ⟨κ', hκ', h'⟩ := w367788 l1 w079641 R a hχ
      refine ⟨κ * κ', mul_ne_zero hκ hκ', fun y => ?_⟩
      rw [h, h', ← b, mul_assoc, w221876, map_add, map_one, add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec,
        ← map_mul, w595136, map_zero, zero_mulVec, smul_zero, add_zero, Nat.cast_succ n, add_smul, one_smul, add_assoc y,
        add_assoc u]
      congr 4; push_cast; ring
  obtain ⟨j, hj⟩ := w967314 hz e (a := 0) fun u hu => by rw [w287139, one_mul, (hτ u hu).2.2.2]
  obtain ⟨M', rfl⟩ : ∃ M', M = 4 * M' := (Dvd.dvd.trans ⟨4, rfl⟩ w306891 : 4 ∣ M)
  have w308160 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have w646646 : (M' : ℂ) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have := Fact.mk hl
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n a b h =>
    absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 two_pos (by omega)
  set W := s • N₀ - (-(2 * j)) • N with hW
  have key : ∀ a : v574918 g, ((v657442 (W *ᵥ a) a : ℤ) : ZMod l) = 0 := fun a => by
    obtain ⟨η, D, k, q, hD, hq, w221092, b, t, ht, hQ⟩ := ha a
    set X := (4 : ℤ) • a + (2 * l : ℤ) • η with hX
    obtain ⟨w, hw⟩ := w967314 hq (2 * (4 * M') ^ 2 * l * e) (a := M' ^ 2 * v657442 (N₀ *ᵥ X) X / l) fun u hu => by
      obtain ⟨κ, hκ, h⟩ := it u hu (2 * (4 * M') ^ 2 * l)
      have w063846 := w335355 l1 (hτ _ (hH u hu (2 * (4 * M') ^ 2 * l * e))).1
      have hy := w308752 hM fun j => ((c₀ j : ℕ) : ℤ)
      have e1 : ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • w871141 N₀ *ᵥ (((4 * l : ℕ) : ℂ)⁻¹ • w684624 X) =
          (2 : ℂ) • ((4 * M' ^ 2 : ℕ) : ℂ) • w684624 (N₀ *ᵥ X) := by
        rw [mulVec_smul, w313727, smul_smul, smul_smul]; congr 1; push_cast; field_simp
      have e2 : ∀ y : w613553 g → ℂ, ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • y =
          (2 * (4 * M' : ℕ) : ℂ) • (l : ℂ) • ((4 * M' : ℕ) : ℂ) • y := fun y => by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      simp only [v482476, w514522, w243383]
      rw [h, h, mul_div_mul_left _ _ hκ, e1, w063846.w663959 (w841239 _ (w854902 _)), e2,
        w063846.w443008 hy (w841239 l (w866382 _ hy)), mul_div_assoc, w201544, w163786, v407895, w313727, w951634]
      congr 2
      rw [v657442]; generalize (N₀ *ᵥ X) ⬝ᵥ _ = p
      push_cast; field_simp
    have w664376 : (D : ℂ) * q = k * s₀ := by exact_mod_cast w221092
    have e1 : D * M' ^ 2 * v657442 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j = D * l * w := by
      have : (D * M' ^ 2 * v657442 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j : ℂ) = D * l * w := by
        push_cast at hw; field_simp at hw
        linear_combination D * hw - 32 * M' ^ 2 * l ^ 2 * k * hj - 32 * M' ^ 2 * l ^ 2 * e * w664376
      exact_mod_cast this
    have e2 : t * M' ^ 2 * (s * v657442 (N₀ *ᵥ X) X + 32 * j * v657442 (N *ᵥ a) a) = l * (w * t * s - 32 * M' ^ 2 * j * b) :=
      mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) (by
        linear_combination t * s * e1 - 32 * M' ^ 2 * j * hQ)
    have w694113 := congrArg (Int.cast : ℤ → ZMod l) e2
    have w033666 : ((v657442 (N₀ *ᵥ X) X : ℤ) : ZMod l) = 16 * v657442 (N₀ *ᵥ a) a := by
      simp only [hX, v657442, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat]
      ring
    have w574061 : v657442 (W *ᵥ a) a = s * v657442 (N₀ *ᵥ a) a + 2 * j * v657442 (N *ᵥ a) a := by
      simp only [hW, v657442, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat, Int.cast_pow, w033666,
      zero_mul] at w694113
    have ht' : (t : ZMod l) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht' (pow_ne_zero 2 (nz M' (by omega) (by omega))))
      (pow_ne_zero 4 h2)) ?_
    rw [w574061]; push_cast; linear_combination w694113
  set S := Wᵀ * J (Fin g) ℤ with hS
  have s1 : ∀ a : v574918 g, ((a ⬝ᵥ S *ᵥ a : ℤ) : ZMod l) = 0 := fun a => by
    rw [← key a, v657442, hS, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s2 : S - Sᵀ = (2 * j) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) := by
    have : N₀ᵀ * J (Fin g) ℤ = -(J (Fin g) ℤ * N₀) := eq_neg_of_add_eq_zero_left w217862
    simp only [hS, hW, transpose_mul, transpose_transpose, J_transpose, transpose_sub, transpose_smul, sub_mul,
      smul_mul_assoc, neg_mul, mul_neg, neg_neg, transpose_neg, this]
    module
  have w624511 : w687699 l S = 0 := by
    ext i i'
    have a1 := s1 (Pi.single i 1)
    have a2 := s1 (Pi.single i' 1)
    have a3 := s1 (Pi.single i 1 + Pi.single i' 1)
    have w560602 := congrArg (Int.cast : ℤ → ZMod l) (congrFun (congrFun s2 i) i')
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hN i i')] at w560602
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul, col_apply,
      Int.cast_add, Matrix.sub_apply, transpose_apply, Int.cast_sub] at a1 a2 a3 w560602
    refine mul_left_cancel₀ h2 ?_
    rw [w594986, Matrix.zero_apply]
    linear_combination a3 - a1 - a2 + w560602
  refine ⟨-(2 * j), fun i i' => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  have w886459 : w687699 l (S * J (Fin g) ℤ) = 0 := by rw [map_mul, w624511, zero_mul]
  rw [hS, mul_assoc, J_squared, mul_neg, mul_one, map_neg, neg_eq_zero] at w886459
  exact congrFun (congrFun w886459 i') i

end w810138.w527224.R
