import P.M02216
import P.M85573
import P.M18263

set_option autoImplicit false
noncomputable section
namespace w299695.U
open w810138 Matrix Complex MvPolynomial w434710
variable {g M : ℕ}

theorem w952980 (f : w409063) {𝒯} {𝔉 : w300491 g → Prop} {c : ℝ} {b δ ω : ℕ} {C : ℕ → ℕ → ℕ} (hl : w816164 g M 𝒯) (hG : w818897 g M)
    (hA : w411328 g M) (hb : 16 ≤ b) (hM : M ≤ b) (hm : M ^ (2 * g) ≤ b) (w418967 : ∀ τ ∈ w499241 g, ∃ γ : w467740 g, 𝔉 (v089970 γ.1 τ))
    (w846735 : ∀ τ, 𝔉 τ → v354052 c τ) (hS : w509102 g c b) (hX : w260641 g M b) (hC : w230701 g M 𝔉 C)
    (hω : (w731930 3 b * (C (δ + 1) (16 * b * 1) + 1)) ^ 8 ≤ ω) : w999641 w276576 g M δ ω := by
  intro V hV
  have w245098 := f.w505413 g M 𝒯 hl
  have w217862 := f.w137507 g M 𝒯 hl hG
  have w469651 : w981314 (w499241 g) (w814753 M) (⊥ : Subfield ℂ) δ V := hV.imp fun 𝒢 h => ⟨fun P hP => ⟨(h.1 P hP).1, fun m => by
    obtain ⟨q, hq⟩ := (h.1 P hP).2 m
    exact hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) q⟩, h.2⟩
  have hK : w747705.w280918 1 ⊥ := ⟨0, Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0, ⊥, inferInstance,
    IntermediateField.finrank_bot.le, (bot_le : (⊥ : Subfield ℂ) ≤ IntermediateField.toSubfield ⊥)⟩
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
  obtain ⟨d₀, n₀, a1, -, a3, w560602, w531508⟩ := w619051.w992543 (C := (w006465 g M).index * C (δ + 1) (2 * (8 * 1 * b)) * b)
    (c := C (δ + 1) (16 * b * 1) + 1) w055743 one_pos one_pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * 1 * b) = 16 * b * 1 by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((w299399 f.w524808 f.w586532 hl).trans u1) w780697) (Nat.le_succ _)) w991243 u4 w801816
  have hO := w060999 (δ := δ + 1) (n := 8 * 1 * b) f hl hA w418967 w846735 hS w055743 (by positivity) hC
  have w810971 := w747705.w064531 f w245098 w217862 hz hζ hK w469651 w055743 hX' hO a3 a1 w560602
  rw [hcard] at w810971
  rw [pow_one, pow_one, mul_one (_ * _ ^ 5)] at w531508
  have w142267 := (w531508.trans (w619051.w191868 w287050 (Nat.succ_pos _))).trans hω
  have hfin : {W | w348806 M V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := w810971 s fun W hW => h1 hW
    omega
  refine ⟨hfin, ?_, fun W hW j => ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact ((w810971 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans w142267
  · obtain ⟨P, p1, p2, w042049⟩ := (w747705.w970654 f w245098 w217862 hz hζ hK w469651 w055743 hX' hO a3 hW rfl).1 j
    rw [hcard] at p2
    exact ⟨_, P, Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (w810971 {W} fun W' h => Finset.mem_singleton.1 h ▸ hW)).trans w142267),
      p1, ⟨p2.1, fun _ => trivial⟩, w042049⟩

theorem w013556 (f : w409063) {C : ℕ → ℕ} (hl : v080436 g M) (h : ∀ δ, w999641 Set.univ g M δ (C δ)) : w931419 g M fun δ => C δ ^ 2 := by
  intro Γ hΓ V hV δ w469651
  classical
  obtain ⟨hl, hG⟩ := hl
  obtain ⟨hfin, hn, hd⟩ := h δ V w469651
  have w245098 := f.w505413 g M _ hl
  obtain ⟨-, -, hidx, -, w005232, hinv, -, -⟩ := f.w524808 g M _ hl
  have hq := fun W' => w035694.w085200 (a := fun (γ : w467740 g) τ => v089970 γ.1 τ) (W' := W') (f.w742888 g M _ hl Γ hΓ) f.w398042
    (f.w602140 _ _ _ _ _ w245098).1
    (fun τ hτ => ⟨w115685 f.w586532 τ, fun γ _ => ⟨w893910 f.w586532 γ hτ, fun δ _ => w108821 f.w586532 δ γ hτ⟩⟩)
    (fun W hW => ⟨w454153 f.w586532 hidx hinv Γ hW, fun γ _ => w005232 γ W hW⟩)
    (fun S hS γ _ => (f.w777933 g M _ hl).2.1 S hS γ) (w719877 f.w586532 hl hΓ)
    (f.w913482 _ _ _ _ _ _ _ _ _ w245098 (f.w137507 g M _ hl hG)).1 hV
  have hsub : {W | w061664 (w382262 Γ) Γ V W} ⊆ w059429 Γ '' {W | w348806 M V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans
    hn).trans (Nat.le_self_pow two_ne_zero _), fun W' hW' j => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Set (w300491 g)), ∀ W, W ∈ s ↔ w348806 M V W ∧ w293545 M W = dim (w382262 Γ) W' :=
    ⟨hfin.toFinset.filter fun W => w293545 M W = dim (w382262 Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ s, w239815 Set.univ M (dim (w382262 Γ) W') (C δ) W := fun W hW => ((hs W).1 hW).2 ▸ hd W ((hs W).1 hW).1
  choose! e P p0 p1 p2 w042049 using fun W hW => hd' W hW j
  choose! k w456038 w475049 using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ s, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k w475049⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (w456038 W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hs W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (w042049 W ((hs W).2 ⟨h1, h3⟩) τ h2)

theorem w962803 (f : w409063) (hq : ∀ g M, 0 < M → ∀ T, T ∈ w102747 g M ↔ w527224.w590911 T) (good : w101002) (w120055 : w568835) (w062138 : w832704) (w525304 : w753229)
    (w361913 : w008321) (w596958 : w961974) (eqn : w665263) (ht : w636366) (w040329 : w052837) : w908667 := by
  refine ⟨fun g M δ hM hd => ?_, fun g M C => w013556 f⟩
  have w113447 := good g M hM hd
  generalize hb : E 20 M = b at w113447
  have w774495 := w113447.w641148
  obtain ⟨e1, e2⟩ := w596958 g M b w113447
  have lv : w527224.v080436 g M := ⟨dvd_trans ⟨4, rfl⟩ w113447.dvd, ⟨_, w113447.w441847, hq g M hM⟩, w113447.w670872, _, e1⟩
  have h := ht g M _ lv ⟨w113447.mono (w633640 30 b), e1, (eqn g M b w113447 lv).mono (up le_rfl)⟩
  rw [w579519] at h
  have c := w040329 g M _ (w774495.E _) (w718892 _ w113447.w131021) hM (w718892 _ w113447.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [w579519] at c
  have lo := w113447.low.trans w113447.le.1
  have t := w525304 g M _ (w718892 _ lo) (w062138 g M b w113447)
  rw [w579519] at t
  have w460362 : (0 : ℝ) < N.v040221 g := by exact_mod_cast N.w546157 g
  have k : E 74 b ≤ w927159 M := by
    rw [← hb, w579519]
    exact (w716650 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine ⟨⟨w113447.w441847, w113447.w670872⟩, (eqn g M b w113447 lv).mono ((up le_rfl).trans k), w952980 f w113447.w441847 w113447.w670872 w113447.as
    (le_trans (by norm_num) (w774495.E _)) (w718892 _ w113447.le.1) (w718892 _ w113447.le.2) w113447.red.1 w113447.red.2.1
    ((w120055 g _ b w774495 w113447.w131021 (one_div_pos.2 w460362) (by rw [one_div, inv_inv]; exact_mod_cast w113447.red.2.2)).mono (w956890 le_rfl))
    c (w361913 g M _ hM (w718892 _ lo) t) ?_⟩
  unfold w131897
  generalize w927159 M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + 1 + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have w838305 : E (1 + 2) b ≤ δ + 1 + κ := (up le_rfl).trans x1
  have w862646 : δ ≤ δ + 1 + κ := by omega
  have w023185 : 1 ≤ δ + 1 + κ := by omega
  exact w856438 _ ((w774495.E _).mono x1) x1 w838305 w862646 w023185

end w299695.U
