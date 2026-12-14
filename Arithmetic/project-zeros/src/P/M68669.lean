module

public import P.M33881
public import P.M09036
public import P.M59154

@[expose] public section

noncomputable section

namespace w920300

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem w170249 (hq : w850815) (hh : w883580.Field.v690086.w416668 L) : w507207 L := by
  intro w₀ β₀ hβ₀ w183792
  obtain ⟨ϖ, hgen, hconj, w925635⟩ := v493898.w211147 (L := L)
  obtain ⟨c₁, C, hc₁, hQ⟩ := hq β₀ hβ₀ w183792
  obtain ⟨c₁', C', w431313, hB⟩ := v493898.w736569 w₀ ϖ hβ₀ w183792 hc₁ C
  refine ⟨c₁', C', w431313, fun ϑ δ w370961 hδ A => ?_⟩
  set w119390 : ℝ := max A 0 with w626069
  have w671926 : 0 ≤ w119390 := le_max_right _ _
  obtain ⟨w496545, w633327, hB1⟩ := hB ϑ w370961 δ hδ
  obtain ⟨h₀', w577486, w146387⟩ := hQ ϑ w496545 w370961 w633327 (3 * w119390 + 12)
  refine ⟨max h₀' (2 * w119390 + 8), lt_max_of_lt_left w577486, fun a => ?_⟩
  obtain ⟨aQ, w430135, w376242⟩ := w146387 a
  obtain ⟨w437575, w347809⟩ := hB1 w119390 a aQ w671926
  obtain ⟨c₀, w103583, hc₀, hR1⟩ := v493898.w334235 w₀ hgen hconj w925635 hβ₀ w183792 w119390 a aQ w437575 w671926
  obtain ⟨a', x₂, w789047⟩ := w347809 c₀ w103583
  obtain ⟨c, w645461, w043364⟩ := hR1 w430135
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨xQ, w853793⟩ := w376242 B
  obtain ⟨x₁, w870891⟩ := w043364 B
  refine ⟨max (max xQ x₁) (max x₂ 1), fun x hx η hη w018422 n hn hn' => ?_⟩
  have hxQ : xQ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have w744308 : η ≤ x ^ (-h₀') :=
    le_trans w018422 (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have w355243 : η ≤ x ^ (-(2 * w119390 + 8)) :=
    le_trans w018422 (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have w825853 : (n : ℝ) ≤ x ^ (0.95 : ℝ) :=
    le_trans hn' (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 w370961.le) hn
    exact_mod_cast h1
  obtain ⟨N, M, f, hN, hM, hsize, w054873, w749115, w852486⟩ := w853793 x hxQ η hη w744308 n hn w825853
  obtain ⟨⟨hK1, w222776, w733795, w613292, w071736, w930303⟩, hfin⟩ :=
    w789047 x hx₂ η hη w355243 n hn1 hn hn' N M f hN hM hsize w054873 w749115
  refine ⟨v493898.w924283 N n M (v493898.w334975 w119390 x), v493898.w178955 N n M (v493898.w334975 w119390 x),
    v493898.w606557 (n := n) (M := M) f (v493898.w334975 w119390 x),
    v493898.w747806 (n := n) (M := M) f (v493898.w334975 w119390 x) η x, hK1, w222776, w733795, w613292, w071736, w930303, ?_⟩
  intro w hw sc h w306664 τ q _ w094685 w423175 J
  obtain ⟨G, m, ν, sc', hnz, w262821, w941003, w646482, w399353, hn'', hT', w681963, hτ', w590561, w563326, w698816, w224368, ⟨w755196⟩,
    w582426, w221587, w035228, hnx, w671714⟩ :=
    w870891 x hx₁ η hη w355243 n hn1 hn' N M f hN hM hsize w054873 w hw sc h w306664 q w094685 w423175
  haveI := hnz
  have w420040 : 1 ≤ h := w262821.w247121.2.2.2.2.2.2.1
  obtain ⟨⟨w316566, w930594, w655617, he, w489823, w133543⟩, w392273, w896231, w588374⟩ :=
    hfin h w420040 w646482 q (v493898.w678359 q (v493898.w334975 w119390 x) (x ^ c₀) m) w094685 w423175 w563326 w224368 ν w221587 w035228 τ
  have hP := w852486 (v493898.w678359 q (v493898.w334975 w119390 x) (x ^ c₀) m) w563326 w698816 w.v886128 sc' h w590561
  have w076847 : (0 : ℝ) ≤ x ^ (-(3 * w119390 + 12)) := Real.rpow_nonneg (by linarith) _
  have hW := v493898.w395860 w sc h f q (v493898.w334975 w119390 x) w₀ ϖ w262821 τ hN hM hn1 w582426 w076847 w316566 w930594
    (w655617.trans w941003) w221587 he (w489823.trans w941003) (w133543.trans w941003) w671714 sc' w399353 hn'' hT' w681963 hτ' hP ⟨w755196⟩ x hnx J
  exact v493898.w089674.mono hW w392273 w896231
    (w588374.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left A 0))))

end w920300
