import P.M76983
import P.M77355

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w668241 {f : ℝ} (w085608 : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = v836415 q :=
  (pow_left_inj₀ (pow_nonneg w085608 m) (w833992 q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [w981861 q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem w908850 : w064404 := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, w911673, h7, w376869⟩
  haveI := hR.w795022
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.v627290 h2
  have s1 : w233073 a = (C.z - 1 : w321541 K (a 1)) := by rw [w233073, ← hz]; rfl
  have s2 : w776876 a = (C.x - v594492 K (a 1) : w321541 K (a 1)) := by rw [w776876, ← hx]; rfl
  have w570428 : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have w354928 : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have w747348 := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (w570428.trans (max_le (h3.le.trans b) le_rfl)))
    have w583709 := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at w583709
    have w462446 : ‖α‖ * ‖v₁‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1.trans h3) h3.le
    nlinarith [mul_le_mul_of_nonneg_left w747348 (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have w074350 := w570428.trans_lt (max_lt h3 w354928)
  have w382981 := h7.v885041 h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : w321541 K (a 1), w915899 g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
    fun c h => ⟨w484959 c h, w210522 _ _, rfl, w217305 _ _⟩
  obtain ⟨μ, w125023, w371007, w955580⟩ := lift v₁ h3.le
  obtain ⟨ν, w351312, w475920, w547345⟩ := lift v₂ w074350.le
  obtain ⟨r, cr, w485201, w962180⟩ := lift ρ w354928.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : w321541 K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (w625462 _) two_ne_zero).1 (by
    rw [← w054214]; simpa using ad w382981.le w746692)⟩, rfl⟩
  have hS : o153732 (S ^ 2 - v594492 K (a 1)) < 1 := w382981
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (w321541 K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [w485201, eβ, w371007, w475920, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have w694113 : C.z - 1 = μ * v594492 K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, w911673, ← w371007, ← w475920, ← w485201]; rfl)
  have w033666 : o153732 (ν - μ) ≤ o153732 r := by
    rw [w962180]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← w458825 (t := a 1), map_sub, ← w371007, ← w475920]; rfl
  have w574061 : o153732 (C.x - v594492 K (a 1) - (C.z - 1)) ≤ o153732 r := by rw [s1, s2] at w376869; rw [w962180]; exact w376869.v885041
  have hβ : o153732 β < o153732 μ := by rwa [nβ, w955580]
  have hμ : o153732 μ < 1 := by rwa [w955580]
  have hr : o153732 r ≤ o153732 μ := (w003788 (((congrArg o153732 e2).trans_le (w597236 _ _)).trans_lt (w187819 hβ le_rfl))).le
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by linear_combination w694113)).trans_le
    (w317951 (w317951 (w597236 μ (1 + v594492 K (a 1))) (w033666.trans hr)) ((w597236 r S).trans hr))
  have w894543 : o153732 (2 : w321541 K (a 1)) < o153732 (μ ^ 4) := by
    rw [← e1, w627039, w627039]; exact pow_lt_pow_left₀ hβ (w267802 _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.v558972 w125023 w894543.le m1 ((congrArg o153732 (by ring)).trans_le (w317951 (w574061.trans hr) m1))
  obtain ⟨π, w283166, rfl⟩ := N.w162877.v485831 two_pos
  have hπ : o153732 π < 1 := by
    have := (w125023.pow 4).w815567 ((congrArg o153732 N.two.symm).trans_lt w894543)
    rw [← pow_mul, w627039] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have w727708 : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have w586233 := w349968 (by norm_num) ((congrArg o153732 w727708).trans_le (w597236 _ _))
  obtain ⟨j, w626790, -⟩ := (w125023.mul N.w162877).v375454 w586233
  obtain ⟨w, w784294, w364621, -⟩ := (w125023.mul N.w162877).v375454 (w033666.trans w586233)
  replace w364621 := w364621 (w351312.v121055 w125023)
  have w734877 : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.w310890 N.w425015)) (by rw [← w727708, w626790]; ring)
  have w986238 : b = 1 + v594492 K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.w310890 (by linear_combination w694113 - N.hz + w784294 + S * w626790)
  obtain ⟨R, -⟩ := C.red [] trivial
  have w332101 : w354531 1 (j * S) := by
    have := N.ga
    have e : b - 1 - v594492 K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination w986238
    obtain ⟨y, hy, -, gy⟩ := N.w162877.v375454 ((congrArg o153732 e).trans_le (w597236 _ _))
    rw [mul_left_cancel₀ N.w425015 (e.symm.trans hy)]; exact gy 1 (by gg)
  obtain ⟨b', c, r', n, Q, M⟩ := N.v762676 hμ hπ w283166 w364621 w332101 w986238 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) w734877
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 ⊢
    rw [R.z (w547345.trans_lt w074350), add_zero, one_pow] at a1
    rw [v035323.v254319 (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + v594492 K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * w986238
  have w079641 : C.x - v594492 K (a 1) - μ * (1 + v594492 K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * w986238
  have w166225 : ∀ {y z : w321541 K (a 1)}, y = μ * (π * z) → o153732 y < o153732 μ := fun e =>
    (congrArg o153732 e).trans_lt (w125023.v269580 N.w310890 ((w597236 _ _).trans_lt hπ))
  have w285968 : ∀ {y z : w321541 K (a 1)}, y - μ * (1 + v594492 K (a 1)) = μ * (π * z) →
      v574918 K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← w955580, ← w371007, ← w627039]
    exact w376073 ((congrArg o153732 (show y ^ 2 - (μ * (1 + v594492 K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + v594492 K (a 1))) * e)).trans_lt
      (w187819 (w166225 e) (w597236 μ (π * z + 2 * (1 + v594492 K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, w568829⟩, ⟨k₁, w822667⟩, w207706⟩, ⟨i, ⟨i₀, w070244⟩, w816711⟩, l, l', ⟨l₀, el⟩, ⟨l₁, w083187⟩, w337210, w182488, w544219⟩ :=
    M.fin fun k k' m ⟨k₀, w568829⟩ ⟨k₁, w822667⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := w949011 N.w310890
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (o153732 (μ * m)) (w949011 (mul_ne_zero N.w310890 m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact w285968 l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact w285968 w079641)
        (by rw [← h12, ← w568829, ← hx]; exact w351345 a1) (by rw [← hz', ← w822667, ← hz]; exact w351345 a2)
        (norm_pos_iff.1 (p1.trans_eq w955580))
      rw [w125023.w922447, ← w955580, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have w747348 := hc.v885041.trans nm.ge
      have w583709 := w582664 (w240676 C.p) (w747348.trans (w240676 m))
      have w462446 : v885041 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg o153732 (mul_one (C.x * C.z)).symm).trans (C.v959090 fun R v => by
        rw [map_mul, M.w949345, M.w744206, mul_one]; exact w265480.w108912 (R.w225942 v))).trans w276962
      rw [sub_sub_cancel, mul_assoc, w504797, w462446, mul_one] at w583709
      exact ⟨w484959 c w583709, w210522 _ _, w747348⟩
  rw [w627039] at f1 w207706 w816711 w544219
  rw [w668241 (w267802 _) f1 (7 / 4) 28 (by norm_num)] at w207706
  rw [w668241 (w267802 _) f1 (3 / 2) 24 (by norm_num)] at w816711
  rw [w668241 (w267802 _) f1 (1 / 2) 8 (by norm_num)] at w544219
  have two : ((2 : w321541 K (a 1)) : F) = 2 := map_ofNat (w321541 K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← w458825 (t := a 1), map_sub, map_pow, map_ofNat, ← w371007, ← two]; exact f2
  · rw [s1, ← w955580, ← w371007]; exact w376073 (w166225 l1)
  · rw [s2, ← w955580, ← w371007]; exact w376073 (w166225 w079641)
  · rw [← hz, ← w568829, ← w822667]; exact w351345 w207706
  · rw [← hp, ← hx, ← hz, ← w070244]; exact w351345 w816711
  · rw [← w458825 (t := a 1), map_sub, map_one, ← el]; exact w337210
  · rw [← w458825 (t := a 1), map_sub, map_pow, map_ofNat, ← w083187, ← two]; exact w182488
  · rw [← hx, ← hz, ← el, ← w083187]; exact w351345 w544219

end w439130.w208215
