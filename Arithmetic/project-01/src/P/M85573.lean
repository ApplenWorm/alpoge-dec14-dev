import P.M39023
import P.M81738
import P.M88026
import P.M90482

set_option autoImplicit false
noncomputable section
namespace w299695
open w810138 Matrix Complex MvPolynomial w434710
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem v761929 (f : w409063) : w662694 := by
  intro g M 𝒯 𝔉 c b C hl hG hA hb hM hm hc w418967 w846735 hS hX hC Γ hΓ V hV
  classical
  have w245098 := f.w505413 g M 𝒯 hl
  have w217862 := f.w137507 g M 𝒯 hl hG
  have hno := (f.w602140 _ _ _ _ _ w245098).1
  refine ⟨w836453 hno ((f.w742888 g M 𝒯 hl Γ hΓ V).1 hV).1, fun δ D e K he hK w469651 => ?_⟩
  have hK' : w747705.w280918 D K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  have w646646 := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : w882505 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast w646646.ne'
    rw [w882505, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ w499241 g, F.w047238 ⊥ d (w814753 M p) → ∃ N ≤ b * d ^ b, w146679 M (w245002 M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.w777933 g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (w529675 g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, w780697, w991243, u4, w801816, w287050⟩ := w619051.v027228 hb hM hm
  have w055743 : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => w619051.w992543 (C := (w006465 g M).index * C (δ + 1) (2 * (8 * e * b)) * b)
    (c := C (δ + 1) (16 * b * e) + 1) w055743 he hK'.v585129 hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((w299399 f.w524808 f.w586532 hl).trans u1) w780697) (Nat.le_succ _)) w991243 u4 w801816
  have hO := fun e (he : 0 < e) => w060999 (δ := δ + 1) (n := 8 * e * b) f hl hA w418967 w846735 hS w055743 (by positivity) hC
  obtain ⟨d₀, n₀, a1, -, a3, w560602, w531508⟩ := hnum e he
  obtain ⟨d₁, -, -, w583709, w462446, -⟩ := hnum 1 one_pos
  have w810971 := w747705.w064531 f w245098 w217862 hz hζ hK' w469651 w055743 hX' (hO e he) a3 a1 w560602
  rw [hcard] at w810971
  have hω := w619051.w868403 he (w531508.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (w619051.w191868 w287050 (Nat.succ_pos _)) _)))
  have hfin : {W | F.w061664 (w499241 g) (F.w357546 (w814753 M)) (w733592 (w006465 g M)) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := w810971 s fun W hW => h1 hW
    omega
  obtain ⟨-, -, hidx, -, w005232, hinv, -, -⟩ := f.w524808 g M 𝒯 hl
  have hq := fun W' => w035694.w085200 (a := fun (γ : w467740 g) τ => v089970 γ.1 τ) (W' := W') (f.w742888 g M 𝒯 hl Γ hΓ) f.w398042 hno
    (fun τ hτ => ⟨w115685 f.w586532 τ, fun γ _ => ⟨w893910 f.w586532 γ hτ, fun δ _ => w108821 f.w586532 δ γ hτ⟩⟩)
    (fun W hW => ⟨w454153 f.w586532 hidx hinv Γ hW, fun γ _ => w005232 γ W hW⟩)
    (fun S hS γ _ => (f.w777933 g M 𝒯 hl).2.1 S hS γ) (w719877 f.w586532 hl hΓ)
    (f.w913482 _ _ _ _ _ _ _ _ _ w245098 w217862).1 hV
  have hsub : {W | w061664 (w382262 Γ) Γ V W} ⊆ w059429 Γ '' {W | F.w061664 (w499241 g) (F.w357546 (w814753 M)) (w733592 (w006465 g M)) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, le_trans (Nat.cast_le.2 ?_) hω, fun W' hW' => ⟨fun j => ?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (w810971 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (w300491 g)), ∀ W, W ∈ s ↔ F.w061664 (w499241 g) (F.w357546 (w814753 M)) (w733592 (w006465 g M)) V W ∧
        F.dim (w499241 g) (F.w357546 (w814753 M)) W = dim (w382262 Γ) W' :=
      ⟨hfin.toFinset.filter fun W => F.dim (w499241 g) (F.w357546 (w814753 M)) W = dim (w382262 Γ) W', fun W =>
        Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose! P p1 p2 w042049 using fun W hW =>
      (w747705.w970654 f w245098 w217862 hz hζ hK' w469651 w055743 hX' (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
    choose! k w456038 w475049 using fun W hW => (p2 W hW).1
    refine ⟨_, ∏ W ∈ s, P W, hω, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k w475049⟩,
      v286093.w788659 (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
    · rw [hcard] at w456038
      exact (Finset.sum_le_card_nsmul _ _ _ w456038).trans (Nat.mul_le_mul_right _ (w810971 s fun W hW => ((hs W).1 hW).1))
    · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (w042049 W ((hs W).2 ⟨h1, h3⟩) τ h2)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, w911673⟩ := (w747705.w970654 f w245098 w217862 hz hζ hK' w469651 w055743 hX' (hO 1 one_pos) w462446 h1 rfl).2
    refine ⟨_, h3 _ h4, w819085 f hl hΓ (fun τ hτ => (w418967 τ hτ).imp fun _ => w846735 _) hS w911673 ?_⟩
    exact_mod_cast (w619051.w409990 w055743 hK'.v585129 (Nat.succ_pos _) w780697 w991243 w583709 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (w619051.w191868 w287050 (Nat.succ_pos _))) _)

end w299695
