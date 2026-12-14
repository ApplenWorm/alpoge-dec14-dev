import P.M88889
import P.M54879

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w915899.val {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [w972389 K t] {c : w321541 K t} (h : w915899 c) :
    ∃ k : K, (c : F) = algebraMap K F k ∧ o153732 c = ‖k‖ := by
  obtain ⟨k, e⟩ := h
  exact ⟨k, e, by rw [o153732, e, w458825]⟩

theorem w521370 : One := by
  intro K F _ _ _ _ _ _ D a la h2 hR hG hD
  haveI := hR.w795022
  obtain ⟨C, hx, hz, -⟩ := hR.v627290 h2
  have s1 : w233073 a = (C.z - 1 : w321541 K (a 1)) := by rw [w233073, ← hz]; rfl
  have s2 : w776876 a = (C.x - v594492 K (a 1) : w321541 K (a 1)) := by rw [w776876, ← hx]; rfl
  obtain ⟨μ, w125023, hμ⟩ := w334567 (C.z - 1) (C.x - v594492 K (a 1))
  have m1 := (le_max_left _ _).trans hμ.ge
  have w066881 := (le_max_right _ _).trans hμ.ge
  have w894543 : o153732 (2 : w321541 K (a 1)) < o153732 (μ ^ 4) := by
    rw [C.w570428, w627039, ← pow_one (1 / 2 : ℝ), ← w981861 (1 / 4) 4 1 (by norm_num)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun b => hD ⟨?_, ?_⟩) (w833992 _).le four_ne_zero
    · rw [s1]; exact w351345 (m1.trans b)
    · rw [s2]; exact w351345 (w066881.trans b)
  obtain ⟨φ, b, δ, N⟩ := C.v558972 w125023 w894543.le m1 w066881
  have w162877 := N.w162877
  have hφ : o153732 φ < 1 := by
    have := (w125023.pow 4).w815567 ((congrArg o153732 N.two.symm).trans_lt w894543)
    rw [w627039] at this
    exact lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rwa [one_pow])
  have w617143 : C.z - 1 = μ * b := by linear_combination N.hz
  have w020316 : C.x - v594492 K (a 1) = μ * (b + φ * δ) := by linear_combination N.hx
  rw [w617143] at s1 hμ
  rw [w020316] at s2 hμ
  obtain ⟨n, cn, hσ, hn⟩ : ∃ n, w915899 n ∧ o153732 (μ * b - n * (1 + v594492 K (a 1))) < 1 ∧
      (n = 0 ∧ o153732 μ < 1 ∨ o153732 n = 1 ∧ o153732 (1 + n) = 1) := by
    rcases hG with ⟨v, v1, v2, v3, -⟩ | ⟨d1, d2⟩
    · rw [v1, s1] at v3
      refine ⟨w484959 v v1.le, w210522 _ _, v3.v885041 h2 one_pos, Or.inr ⟨(w217305 _ _).trans v1, ?_⟩⟩
      have e : o153732 (w484959 v v1.le - 1 : w321541 K (a 1)) = 1 := by
        rw [← w458825 (t := a 1), map_sub, map_one] at v2; exact v2
      refine (w369974 ?_).trans e
      rw [e, show 1 + w484959 v v1.le - (w484959 v v1.le - 1) = (2 : w321541 K (a 1)) by ring, C.w570428]; norm_num
    · rw [s1] at d1
      rw [s2] at d2
      refine ⟨0, w915899.v665726, ?_, Or.inl ⟨rfl, hμ.trans_lt (max_lt (d1.v885041 h2 one_pos) (d2.v885041 h2 one_pos))⟩⟩
      rw [zero_mul, sub_zero]; exact d1.v885041 h2 one_pos
  obtain ⟨hm, v, c, g, s, w321856, cc, cg, w733006, w779527, hs⟩ := N.v122109 hφ (fun h => (max_lt (w125023.v269580 N.w310890 h)
    (w125023.v269580 N.w310890 (w155057 h ((w597236 _ _).trans_lt hφ)))).ne hμ.symm) cn hσ hn
  obtain ⟨j, w391106, w626790⟩ := (show w915899 ((v - φ * (c + g)) * (1 + μ * (v - φ * g))) by cn).v485831 two_pos
  have hj : o153732 (j ^ 2 - v) < 1 := (congrArg o153732 (by rw [w626790]; ring)).trans_lt
    (w376164 ((w597236 μ ((v - φ * (c + g)) * (v - φ * g))).trans_lt hm) ((w597236 φ (c + g)).trans_lt hφ))
  have w887069 : o153732 j = 1 := by
    have := (w369974 (hj.trans_eq w733006.symm)).trans w733006
    rw [w627039] at this
    exact (pow_eq_one_iff_of_nonneg (w267802 _) two_ne_zero).1 this
  obtain ⟨i, w070244, -⟩ := w391106.v375454 (g := 1) (w276962.trans w887069.symm).le
  have w851052 : o153732 (v - φ * (c + g)) = 1 := (w369974 (by
    rw [w733006, sub_sub_cancel_left, w534527]; exact (w597236 _ _).trans_lt hφ)).trans w733006
  have n1 : o153732 (μ * (v - φ * (c + g))) = o153732 μ := by rw [w125023.w922447, w851052, mul_one]
  have w570428 : o153732 (μ * φ * j) = o153732 (μ * φ) := by rw [(w125023.mul w162877).w922447, w887069, mul_one]
  obtain ⟨α, a1, a2⟩ := (show w915899 (μ * φ ^ 2) by cn).val
  obtain ⟨v₁, w747348, w583709⟩ := (show w915899 (μ * (v - φ * (c + g))) by cn).val
  obtain ⟨v₂, c1, -⟩ := (show w915899 (μ * (v - φ * g)) by cn).val
  obtain ⟨ρ, d1, d2⟩ := (show w915899 (μ * φ * j) by cn).val
  have inj := (algebraMap K F).injective
  refine ⟨α, v₁, v₂, ρ, (i * s : w321541 K (a 1)), inj ?_, ?_, ?_, ?_, inj ?_, ?_, w376073 ?_, w351345 ?_⟩
  · rw [map_pow, map_ofNat, ← a1]
    exact (congrArg Subtype.val (show (μ * φ ^ 2) ^ 4 = 2 by linear_combination -N.two)).trans
      (map_ofNat (w321541 K (a 1)).subtype 2)
  · rw [← a2, ← w583709, n1]; exact w125023.v269580 N.w310890 ((congrArg o153732 (pow_two φ)).trans_lt ((w597236 _ _).trans_lt hφ))
  · rw [← w583709, n1]; exact hm
  · rw [← d2, w570428, ← w458825 (t := a 1), map_sub, ← w747348, ← c1]
    exact (congrArg o153732 (show μ * (v - φ * (c + g)) - μ * (v - φ * g) = μ * φ * -c by ring)).trans_le (w597236 _ _)
  · rw [map_pow, map_mul, map_mul, map_add, map_one, ← a1, ← w747348, ← c1, ← d1]
    exact congrArg Subtype.val (show (μ * φ * j) ^ 2 = μ * φ ^ 2 * (μ * (v - φ * (c + g))) * (1 + μ * (v - φ * g)) by
      linear_combination μ ^ 2 * φ ^ 2 * w626790)
  · rw [s1, ← w747348, ← c1, ← d1]
    exact congrArg Subtype.val (show μ * b = μ * (v - φ * (c + g)) * v594492 K (a 1) + μ * (v - φ * g) + μ * φ * j * (i * s) by
      linear_combination μ * w779527 + μ * φ * s * w070244)
  · exact (congrArg o153732 (show (i * s) ^ 2 - v594492 K (a 1) = i ^ 2 * (s ^ 2 - v * v594492 K (a 1) - (j ^ 2 - v) * v594492 K (a 1)) by
      linear_combination -(1 + j * i) * v594492 K (a 1) * w070244)).trans_lt
      ((w553154 _ _).trans_lt (w376164 hs ((w597236 _ _).trans_lt hj)))
  · rw [s1, s2, ← d2, w570428]
    exact (congrArg o153732 (show μ * (b + φ * δ) - μ * b = μ * φ * δ by ring)).trans_le (w597236 _ _)

end w439130.w208215
