import P.M97197
import P.M50608
import P.M42853

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w020556 : w260015 := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, w087246, w105579, w358612⟩, k₂, x₂, w862949, w343697, w330112⟩
  haveI := hR.w795022
  obtain ⟨C, hx, hz, -⟩ := hR.v627290 h2
  have two : ((2 : w321541 K (a 1)) : F) = 2 := map_ofNat (w321541 K (a 1)).subtype 2
  have w022064 : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : w321541 K (a 1), w915899 g ∧ (g : F) = algebraMap K F c ∧
      o153732 g = ‖c‖ ∧ o153732 (g ^ n) = o153732 (2 : w321541 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : w321541 K (a 1), w915899 g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
      ⟨w484959 c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), w210522 _ _, rfl, w217305 _ _⟩
    refine ⟨g, a1, a2, a3, w369974 ?_⟩
    rw [← w458825 (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.w570428]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : w321541 K (a 1), w915899 g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨w484959 c (this.trans (max_le h.le le_rfl)), w210522 _ _, rfl⟩
  obtain ⟨ω, w923813, hω⟩ := (w915899.v284890 2 : w915899 (2 : w321541 K (a 1))).v485831 (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have w364621 : w915899 w := hw ▸ w923813.pow 2
  have w078352 : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have w579066 : w ≠ 0 := by rintro rfl; exact C.w185156 (by simpa using w078352.symm)
  have w371841 : max (v836415 (7 / 4)) 0 = o153732 (w ^ 14) := by
    rw [max_eq_left (w833992 _).le, hw, ← pow_mul, w627039,
      w668241 (w267802 _) (by rw [← w627039, hω, C.w570428]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : w321541 K (a 1)}, w915899 g → o153732 (g ^ 4) = o153732 (2 : w321541 K (a 1)) → ∃ p, w915899 p ∧ g = w ^ 2 * p ∧ o153732 p = 1 :=
    fun {g} cg h => by
      have e : o153732 (g ^ 4) = o153732 ((w ^ 2) ^ 4) := h.trans (congrArg o153732 (by linear_combination -w078352))
      have e' := w349968 four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (w364621.pow 2).v375454 (w349968 four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (w240676 _) (le_of_not_gt fun b => e'.not_gt ((w364621.pow 2).v269580 (pow_ne_zero 2 w579066) b))⟩
  obtain ⟨μ, w125023, w371007, w955580, w844132⟩ := w022064 v 8 (by norm_num) v1
  replace w844132 := w844132.trans (congrArg o153732 w078352.symm)
  have w475316 : o153732 μ = o153732 w := le_antisymm (w349968 (by norm_num) w844132.le) (w349968 (by norm_num) w844132.ge)
  have p0 : 0 < o153732 μ := (w949011 w579066).trans_eq w475316.symm
  have hμ : o153732 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← w627039, w844132, w078352, C.w570428]; norm_num)
  rw [← w955580, ← w371007, w233073, ← hz] at v2
  rw [← w955580, ← w371007, w776876, ← hx] at v3
  replace v2 : o153732 (C.z - 1 - μ * (1 + v594492 K (a 1))) < o153732 μ := v2.v885041 h2 p0
  replace v3 : o153732 (C.x - v594492 K (a 1) - μ * (1 + v594492 K (a 1))) < o153732 μ := v3.v885041 h2 p0
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (w317951 v2.le (w597236 μ (1 + v594492 K (a 1))))
  have w066881 : o153732 (C.x - v594492 K (a 1)) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (w317951 v3.le (w597236 μ (1 + v594492 K (a 1))))
  obtain ⟨b, hb, -⟩ := w125023.v375454 m1
  obtain ⟨b', hb', -⟩ := w125023.v375454 w066881
  obtain ⟨K₁, c1, e1⟩ := un k₁ w087246
  obtain ⟨K₂, w915672, e2⟩ := un k₂ w862949
  obtain ⟨X₁, w905775, w694113, -, w991243⟩ := w022064 x₁ 4 (by norm_num) w105579
  obtain ⟨X₂, w383179, w033666, -, u4⟩ := w022064 x₂ 4 (by norm_num) w343697
  obtain ⟨p, cp, rfl, w951349⟩ := fr w905775 w991243
  obtain ⟨q, w729349, rfl, w770535⟩ := fr w383179 u4
  rw [← hx, ← hz, ← e1, ← w694113] at w358612
  rw [← hx, ← hz, ← e2, ← w033666] at w330112
  replace w358612 : o153732 (C.x ^ 2 + K₁ * v594492 K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ o153732 (w ^ 14) := (w358612.w249270 h2).trans_eq w371841
  replace w330112 : o153732 (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * v594492 K (a 1))) ≤ o153732 (w ^ 14) := (w330112.w249270 h2).trans_eq w371841
  obtain ⟨r, hr, -⟩ := (w364621.pow 14).v375454 w358612
  obtain ⟨s, hs, -⟩ := (w364621.pow 14).v375454 w330112
  obtain ⟨w617143, w020316, al, f1, f2, d1, d2, d3, w485701, w531433, g1, g2, w731638, w969539, w120277, w393090, w002667⟩ := C.w524655 (a := b) (b := b') (s := s) w125023
    (by linear_combination hb) (by linear_combination hb')
    (w125023.w815567 ((congrArg o153732 (by linear_combination -hb)).trans_lt v2))
    (w125023.w815567 ((congrArg o153732 (by linear_combination -hb')).trans_lt v3)) w364621 w078352 w475316 cp w729349 c1 w915672 w951349 w770535 hr
    (by linear_combination hs)
  obtain ⟨w223984, y2, -, -, w630743, w367541, w030712, w437510⟩ := w171944 C d1 d2 d3 w485701 w531433 g1 g2 w731638 (w066881.trans_lt hμ) (m1.trans_lt hμ) w969539 w120277 w393090 w002667
  refine w577363 a hR.1.one w223984 y2 al (congrArg Subtype.val w630743) (congrArg Subtype.val w367541)
    ((congrArg Subtype.val w731638).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val w030712
  · rw [← hx, ← hz]; exact congrArg Subtype.val w437510

end w439130.w208215
