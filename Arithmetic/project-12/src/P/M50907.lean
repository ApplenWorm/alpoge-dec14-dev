import P.M36523
import P.M74198

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w774254 {κ : Type} [Field κ] (two : (2 : κ) = 0) {x y : κ} (e : x ^ 8 = y ^ 8) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 (by c2 two, e))
theorem w036850 {F : Type} [Field F] {w : Valuation F Γ} {c : Fin 4 → F} (h : ¬ w376741.e721402 w c < 1) (i : Fin 4) :
    w (c i) ≤ max (w (c 0)) (w (c 1)) := by
  refine le_of_not_gt fun b => h ?_
  have b' := b.trans_le (w397330 w c i)
  exact (div_lt_one₀ (zero_le'.trans_lt b')).2 b'

theorem w183469 (p1 : w956795.w047994) (p2 : w956795.w260135) (hg : w956795.w767388) : w956795.w741896 := by
  rintro K F _ _ _ _ _ _ D S a ζ X w450000 w456816 h2 hζ hs - hN hd hO hk w823203 t0 w344057 s0 sd ⟨w, hw, he⟩
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have w678004 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have w074350 := hs.ne 3
  have w358612 : ∀ v : Valuation F Γ, 0 < v (a 3) := fun v => zero_lt_iff.2 (v.ne_zero_iff.2 w074350)
  have w972962 : ∀ {c : K}, ‖c‖ ≤ 1 → S.w579066 (algebraMap K F c) ≤ 1 := fun {c} h => by
    simpa using (hN c 1).2 (by simpa using h)
  have w144023 : ∀ {c : K}, S.w579066 (algebraMap K F c) < 1 ↔ ‖c‖ < 1 := fun {c} => by
    rw [← not_le, ← not_le, not_iff_not]; simpa using hN 1 c
  have t1 : S.w579066 (a 1 / a 3) = 1 := he.eq_one_iff_eq_one.2 (w258852 hw)
  have w278090 : ∀ c : K, ¬ S.w579066 (a 1 / a 3 - algebraMap K F c) < 1 := fun c b => by
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 b).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨d, w579870⟩ : ∃ d, S.w d (a 1 / a 3) < 1 := by
    by_contra b
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3)⁻¹ fun d => by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun z => b ⟨d, z⟩)
    have c1 : S.w579066 (algebraMap K F c) = 1 := by
      rw [Valuation.map_sub_swap] at hc
      rw [S.w579066.map_eq_of_sub_lt (by rwa [map_inv₀, t1, inv_one]), map_inv₀, t1, inv_one]
    have c0 : algebraMap K F c ≠ 0 := fun z => by simp [z] at c1
    have w277002 := div_ne_zero (hs.ne 1) w074350
    refine w278090 c⁻¹ ?_
    rw [map_inv₀, show a 1 / a 3 - (algebraMap K F c)⁻¹ =
      -(((a 1 / a 3)⁻¹ - algebraMap K F c) * (a 1 / a 3) * (algebraMap K F c)⁻¹) by
        generalize a 1 / a 3 = t at w277002; field_simp; ring,
      Valuation.map_neg, map_mul, map_mul, t1, map_inv₀ S.w579066, c1, inv_one, mul_one, mul_one]
    exact hc
  obtain ⟨u0, w780697⟩ : S.w d (a 0) = S.w d (a 3) ∧ S.w d (a 2) = S.w d (a 3) := by
    have w597550 := (p1 K F D _ _ a _ X (w500199 S d w652699) w678004 hs (hO d)).1
    have wz : S.w d (algebraMap K F ζ) = 1 := (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (by
      rw [← map_pow, w678004, Valuation.map_neg, map_one])
    rw [map_div₀, div_lt_one₀ (w358612 _)] at w579870
    have w747348 : S.w d (a 3) ≤ max (S.w d (a 0)) (S.w d (a 1)) := w036850 (w597550 (0, false)) 3
    have w583709 : S.w d (a 0) ≤ max (S.w d (a 1)) (S.w d (a 3)) := w036850 (w597550 (1, true)) 2
    have w462446 : S.w d (a 2) ≤ max (S.w d (a 1)) (S.w d (a 3)) := w036850 (w597550 (1, true)) 3
    have w810668 : S.w d (algebraMap K F ζ * a 3) ≤ max (S.w d (a 2)) (S.w d (algebraMap K F ζ * a 1)) :=
      w036850 (w597550 (2, true)) 3
    rw [map_mul, map_mul, wz, one_mul, one_mul] at w810668
    rw [max_eq_right w579870.le] at w583709 w462446
    exact ⟨le_antisymm w583709 ((le_max_iff.1 w747348).resolve_right w579870.not_ge),
      le_antisymm w462446 ((le_max_iff.1 w810668).resolve_right w579870.not_ge)⟩
  have w862728 : ∀ i, S.w579066 (a i) = S.w579066 (a 3) := fun i => by
    fin_cases i
    · exact le_antisymm (w997937 S d u0.le) (w997937 S d u0.ge)
    · rwa [map_div₀, div_eq_one_iff_eq (w358612 _).ne'] at t1
    · exact le_antisymm (w997937 S d w780697.le) (w997937 S d w780697.ge)
    · rfl
  have top : ∀ v : Valuation F Γ, (∀ i, v (a i) = v (a 3)) → ∀ i, v (a i) = n746359 v a := fun v h i => by
    obtain ⟨j, hj⟩ := w279747 v a
    rw [← hj, h, h j]
  have all := top _ w862728
  have one : ∀ i, S.w579066 (a i / a 3) = 1 := fun i => by rw [map_div₀, w862728, div_self (w358612 _).ne']
  have nd : ∀ i j, ‖w456816 j - w456816 i‖ ≤ max ‖w456816 j‖ ‖w456816 i‖ := fun i j => by
    rw [sub_eq_add_neg, ← norm_neg (w456816 i)]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨w298813, w641148⟩ : algebraMap K F w450000 ≠ 0 ∧ ¬ (‖w456816 1‖ < 1 ∧ ‖w456816 2‖ < 1) := by
    obtain ⟨e, w681963⟩ := hg K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have cmp : ∀ {g : F}, w875373 (S.w e g) = 0 → S.w e g = S.w579066 g := fun {g} h => by
      rcases eq_or_ne g 0 with rfl | w586492
      · simp
      · have w747348 := (S.w e).ne_zero_iff.2 w586492
        have w583709 := S.w579066.ne_zero_iff.2 w586492
        exact le_antisymm ((w159508 w747348 w583709).2 (Or.inr ⟨S.size _ _, by rw [h, S.w342915]⟩))
          ((w159508 w583709 w747348).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.w342915]⟩))
    have al := top (S.w e) fun i => by rw [cmp (w681963 _ (by simp)), cmp (w681963 (a 3) (by simp)), w862728]
    have w747348 := (p2 K F D _ _ a _ X (w500199 S e w652699) w678004 hs (hO e) al).2.1
    rw [← hk, ← cmp (S.const e w450000), pow_left_inj₀ zero_le' zero_le' two_ne_zero, f670928,
      div_eq_iff (pow_ne_zero 2 (al 3 ▸ (w358612 _).ne'))] at w747348
    obtain ⟨⟨i, j⟩, -, w583709⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun q : Fin 4 × Fin 4 => S.w e (v132842 D a q.1 q.2)
    have w298813 : algebraMap K F w450000 ≠ 0 := fun z => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w e (v132842 D a q.1 q.2)) (Finset.mem_univ (0, 1))
      rw [w747348, z, map_zero, zero_mul] at this
      exact hs.w727026 0 1 (by decide) ((S.w e).zero_iff.1 (le_antisymm this zero_le'))
    refine ⟨w298813, fun ⟨c1, w915672⟩ => ?_⟩
    have w942729 : ∀ i, ‖w456816 i‖ < 1 := fun i => by
      fin_cases i
      · exact (congrArg norm t0).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 w915672))
      · exact c1
      · exact w915672
      · exact (congrArg norm w823203).trans_lt (by simp)
    have w462446 := (S.w e).map_add_lt (sd e i j (al i) (al j))
      (w500199 S e (w144023.2 ((nd i j).trans_lt (max_lt (w942729 j) (w942729 i)))))
    rw [sub_add_cancel, la, map_div₀, map_div₀, map_mul, al i, al j, ← pow_two, ← w583709, w747348,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (al 3 ▸ (w358612 _).ne')), div_self ((S.w e).ne_zero_iff.2 w298813)] at w462446
    exact w462446.false
  have w534932 : ∀ i j, S.w579066 (la D a i j / algebraMap K F w450000) ≤ 1 := fun i j => by
    have := S.w579066.map_add_le (s0 i j (all i) (all j)).le (w972962 ((nd i j).trans (max_le (w344057 j) (w344057 i))))
    rwa [sub_add_cancel] at this
  let ρ := IsLocalRing.residue S.w579066.valuationSubring
  have hz : ∀ y : S.w579066.valuationSubring, ρ y = 0 ↔ S.w579066 y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have two : (2 : IsLocalRing.ResidueField S.w579066.valuationSubring) = 0 := (map_ofNat ρ 2).symm.trans ((hz 2).2 w652699)
  let Y : Fin 4 → S.w579066.valuationSubring := fun i => ⟨a i / a 3, (one i).le⟩
  let L : Fin 4 → S.w579066.valuationSubring := fun i => ⟨la D a 3 i / algebraMap K F w450000, w534932 3 i⟩
  let Θ : Fin 4 → S.w579066.valuationSubring := fun i => ⟨algebraMap K F (w456816 i), w972962 (w344057 i)⟩
  have r1 : ∀ i, ρ (L i) = ρ (Θ i) := fun i => by
    have := s0 3 i (all 3) (all i)
    rw [w823203, sub_zero] at this
    exact sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((hz _).2 this))
  have r2 := congrArg ρ (show Θ 0 = Θ 1 + Θ 2 from Subtype.ext ((congrArg (algebraMap K F) t0).trans
    (map_add (algebraMap K F) _ _)))
  have w080042 := congrArg ρ (show Y 0 ^ 8 + 1 = Y 1 ^ 8 + Y 2 ^ 8 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 + 1 = (a 1 / a 3) ^ 8 + (a 2 / a 3) ^ 8
    field_simp
    exact hs.eq))
  have w773159 := congrArg ρ (show Y 0 ^ 8 * L 0 = Y 1 ^ 8 * L 1 + Y 2 ^ 8 * L 2 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 * (la D a 3 0 / _) = (a 1 / a 3) ^ 8 * (la D a 3 1 / _) + (a 2 / a 3) ^ 8 * (la D a 3 2 / _)
    have h := congrArg D hs.eq
    have := hs.ne 0; have := hs.ne 1; have := hs.ne 2
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h
    simp only [la, v132842]
    field_simp
    linear_combination (a 3 / 8) * h - D (a 3) * hs.eq))
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at r2 w080042 w773159
  rw [r1, r1, r1, r2] at w773159
  have w126696 : ρ (Θ 1) * (ρ (Y 0) - ρ (Y 1)) ^ 8 = ρ (Θ 2) * (1 + ρ (Y 1)) ^ 8 := by c2 two, w773159 + ρ (Θ 2) * w080042
  have w884570 : ρ (Y 2) - 1 = ρ (Y 0) - ρ (Y 1) := w774254 two (by c2 two, w080042)
  have w597132 : ρ (Θ 1) ≠ 0 := fun z => by
    rw [z, zero_mul] at w126696
    rcases mul_eq_zero.1 w126696.symm with b | b
    · exact w641148 ⟨w144023.1 ((hz _).1 z), w144023.1 ((hz _).1 b)⟩
    · refine w278090 1 ?_
      rw [map_one]
      exact (hz (Y 1 - 1)).1 (by
        rw [map_sub, map_one]; c2 two, (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 b))
  have n1 : ‖w456816 1‖ = 1 := le_antisymm (w344057 1) (le_of_not_gt fun b => w597132 ((hz _).2 (w144023.2 b)))
  have w247127 : S.w579066 (algebraMap K F (w456816 1)) = 1 := le_antisymm (w972962 n1.le) (le_of_not_gt fun b => (w144023.1 b).ne n1)
  have w754179 : w456816 1 ≠ 0 := fun z => by simp [z] at n1
  have w860464 : algebraMap K F (w456816 1) ≠ 0 := (map_ne_zero _).2 w754179
  refine ⟨n1, all, fun i j => ?_, ?_, fun v w573381 => ?_⟩
  · have := hs.ne i; have := hs.ne j
    rw [show v132842 D a i j / a 3 ^ 2 = la D a i j / algebraMap K F w450000 * (a i / a 3) * (a j / a 3) * algebraMap K F w450000 by
      rw [la]; field_simp, map_mul, map_mul, map_mul, one, one, mul_one, mul_one, map_mul, map_mul, w247127, mul_one]
    exact mul_le_of_le_one_left' (w534932 i j)
  · have b := s0 2 0 (all 2) (all 0)
    have := hs.ne 0; have := hs.ne 2
    rw [t0, add_sub_cancel_right] at b
    rw [show v132842 D a 2 0 / (a 3 ^ 2 * algebraMap K F (w450000 * w456816 1)) - a 0 / a 3 * (a 2 / a 3) =
      (la D a 2 0 / algebraMap K F w450000 - algebraMap K F (w456816 1)) * (a 0 / a 3) * (a 2 / a 3) / algebraMap K F (w456816 1) by
        rw [la, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, w247127, mul_one, mul_one, div_one]
    exact b
  · have v1 : ‖v‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 (by
      rw [← norm_pow, w573381, norm_div, n1, div_one]; exact w344057 2)
    let V : S.w579066.valuationSubring := ⟨algebraMap K F v, w972962 v1⟩
    have w969214 := congrArg ρ (show V ^ 8 * Θ 1 = Θ 2 from Subtype.ext (by
      show algebraMap K F v ^ 8 * algebraMap K F (w456816 1) = algebraMap K F (w456816 2)
      rw [← map_pow, ← map_mul, w573381, div_mul_cancel₀ _ w754179]))
    rw [map_mul, map_pow] at w969214
    have w841389 : ρ (Y 0) - ρ (Y 1) = ρ V * (1 + ρ (Y 1)) :=
      w774254 two (mul_left_cancel₀ w597132 (by rw [w126696, ← w969214]; ring))
    have no : ∀ i, S.w d (a i) = S.w d (a 3) → ρ (Y i) - ρ (Y 1) ≠ 0 := fun i h z => by
      have b : S.w579066 (a i / a 3 - a 1 / a 3) < 1 := (hz (Y i - Y 1)).1 ((map_sub ρ _ _).trans z)
      have := (S.w d).map_add_lt (w500199 S d b) w579870
      rw [sub_add_cancel, map_div₀, h, div_self (w358612 _).ne'] at this
      exact this.false
    refine ⟨le_antisymm v1 (le_of_not_gt fun b => no 0 u0 (by rw [w841389, (hz V).2 (w144023.2 b), zero_mul])),
      le_antisymm ?_ (le_of_not_gt fun b => no 2 w780697 ?_), (hz (Y 2 - 1 - V * (1 + Y 1))).1 ?_,
      (hz (Y 0 - Y 1 - V * (1 + Y 1))).1 ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by simp))
    · have b' := w144023.2 b
      rw [map_sub, map_one] at b'
      have := (hz (V - 1)).2 b'
      rw [map_sub, map_one] at this
      c2 two, w884570 + w841389 + (1 + ρ (Y 1)) * this
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination w884570 + w841389
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination w841389

end w439130.w208215
