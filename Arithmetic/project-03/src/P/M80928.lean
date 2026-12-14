module
public import P.M18511
public import P.M72106

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Module

private theorem w595394 {n : ℝ} (hn : 0 < n) {x x' : EReal}
    (h : (n : EReal) * x = (n : EReal) * x') : x = x' := by
  have hinv : ∀ z : EReal, ((n⁻¹ : ℝ) : EReal) * ((n : EReal) * z) = z := fun z => by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hn.ne', EReal.coe_one, one_mul]
  rw [← hinv x, h, hinv]

theorem w508221
    (w364377 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w011239 g M hM)
    (hIn : w761930) (w144644 : w044007) (w205450 : w761799)
    (w465796 : w521969) (w251088 : w006846) (w703352 : w702072)
    (hTS : w518047) (w537813 : w572635)
    (w600426 : w581919) : w039928 := by
  intro g
  obtain ⟨M₂, hM₂, h₂⟩ := w364377 g
  obtain ⟨M₃, w188905, h₃⟩ := hIn g
  obtain ⟨M₄, w117832, h₄⟩ := w144644 g
  refine ⟨M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ s => ?_⟩
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₂ * M₄, by ring⟩ hdvd
  have w451989 : M₄ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  obtain ⟨N₁, δ, b₀, -, -, -, -, -, -, w143018⟩ := h₃ M hM d₃
  obtain ⟨⟨ζ, w542722⟩, k, hk, w099518⟩ := w465796 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := w703352 g M hM k hk
  obtain ⟨φ, hφ⟩ := w251088 L i s
  have w335495 : φ (w281611 M 1) = w281611 M k := by
    rw [← w542722, hφ]
    exact w099518 ζ w542722
  obtain ⟨τ', κ₁, hτ', -, hiff⟩ := h₂ M hM d₂ φ k hk w335495 σ hσ τ hτ
  obtain ⟨hrel, -⟩ := w537813 g M L i s φ τ τ' σ (w566588 M k) hφ hiff
  have w441061 : RingHom.ker ρ = w669031 L s τ' M σ (w566588 M k) :=
    hρ.trans hrel
  have hε : ∀ c, ‖w566588 M k c‖ = 1 := (hTS g M hM k).1
  have hε0 : ∀ c, w566588 M k c ≠ 0 := fun c h => by
    have h1 := hε c
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨τ', σ, w566588 M k, hτ', hε, w441061, w205450 g M hM L i τ F ρ hτ hρ,
    w600426 g M L i s φ τ τ' σ _ hε0 hφ w799057 hiff (fun p hp hP => h₄ M hM w451989 τ' hτ' p hp hP) F ρ hρ,
    w143018 τ hτ L i y hy F ρ hρ s τ' σ _ hτ' hε w441061⟩

theorem w863770 (w908336 : w838644) (w736504 : w982792)
    (w886360 : w287970) (w326255 : w558099)
    (w583871 : w672287) (w876472 : w788153) (w253493 : w258766)
    (w147444 : w080034)
    (w630093 : w049351) (hBC : w311547)
    (w663608 : w161109) : w647700 := by
  intro K _ A hA S hS
  obtain ⟨σ, Ω, w976298, w552858⟩ := hA
  obtain ⟨U, t, u, N, w349350⟩ := w552858
  obtain ⟨M₁, hM₁, h₁⟩ := w326255 A.dim
  obtain ⟨M₂, hM₂, h₂⟩ := w583871 A.dim
  obtain ⟨M₃, w188905, h₃⟩ := w876472 A.dim
  obtain ⟨M₄, w117832, h₄⟩ := w253493 A.dim
  have hM : 0 < 8 * (M₁ * M₂ * M₃ * M₄) := by positivity
  have w376869 : 8 ∣ 8 * (M₁ * M₂ * M₃ * M₄) := dvd_mul_right 8 _
  have d₁ : M₁ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₂ * M₃ * M₄, by ring⟩
  have d₂ : M₂ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₃ * M₄, by ring⟩
  have d₃ : M₃ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₄, by ring⟩
  have w451989 : M₄ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₃, by ring⟩
  obtain ⟨D, -, hL⟩ := w908336 _ hM w376869 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, w900837, -, hi, hy, hζ, w796801, -⟩ :=
    hL K A σ Ω S rfl rfl w976298 ⟨U, t, u, N, w349350⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := w736504 _ hM w376869 K A σ Ω w976298 ⟨U, t, u, N, w349350⟩ L j i y hi hy w796801
  have w799057 := w886360 _ hM w376869 K A σ Ω U t u N w976298 w349350 L j i y hi hy w796801
  obtain ⟨m₁, hm₁, r, hr⟩ := h₁ _ hM d₁ Ω w976298 L i y hy hζ w799057 F ρ hρ
  have w706694 := h₃ _ hM d₃ Ω w976298 L i y hy hζ w799057 F ρ hρ
  have w098827 := h₄ _ hM w451989 Ω w976298 L i y hy hζ w799057 F ρ hρ
  obtain ⟨m, hm, m', hm', w734129, hcf, w870350⟩ :=
    w147444 A.dim K L A.v777681 _ φ hcomp w706694 w098827 ⟨m₁, hm₁⟩
      (w630093 A.dim K L A.v777681 _ φ hcomp ⟨m₁⟩)
  have hh := hBC A.dim K L A.v777681 _ φ hcomp (w663608 K A) m m' hm hm' w734129 hcf w870350
  have hu := h₂ _ hM d₂ Ω w976298 L i y hy hζ w799057 F ρ hρ m' m₁ hm' hm₁
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨m, hm, r / finrank K L, w595394 hn ?_⟩
  rw [← hh, hu, hr, ← EReal.coe_mul, mul_div_cancel₀ r hn.ne']

theorem w954000 (w908336 : w838644) (w736504 : w982792)
    (w886360 : w287970) (w583871 : w672287)
    (w808880 : w008021) (hBC : w311547)
    (w663608 : w161109) : w568448 := by
  intro K _ A hA S hS m m' hm hm'
  obtain ⟨σ, Ω, w976298, w552858⟩ := hA
  obtain ⟨U, t, u, N, w349350⟩ := w552858
  obtain ⟨M₂, hM₂, h₂⟩ := w583871 A.dim
  have hM : 0 < 8 * M₂ := by positivity
  have w376869 : 8 ∣ 8 * M₂ := dvd_mul_right 8 _
  have d₂ : M₂ ∣ 8 * M₂ := dvd_mul_left M₂ 8
  obtain ⟨D, -, hL⟩ := w908336 _ hM w376869 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, w900837, -, hi, hy, hζ, w796801, -⟩ :=
    hL K A σ Ω S rfl rfl w976298 ⟨U, t, u, N, w349350⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := w736504 _ hM w376869 K A σ Ω w976298 ⟨U, t, u, N, w349350⟩ L j i y hi hy w796801
  have w799057 := w886360 _ hM w376869 K A σ Ω U t u N w976298 w349350 L j i y hi hy w796801
  obtain ⟨n, w734129, hcf, w870350⟩ := w808880 A.dim K L A.v777681 _ φ hcomp m
  obtain ⟨n', w890298, w896288, w463549⟩ := w808880 A.dim K L A.v777681 _ φ hcomp m'
  have hn : w219925.v703907 n := fun s => by rw [w870350 s]; exact hm _
  have hn' : w219925.v703907 n' := fun s => by rw [w463549 s]; exact hm' _
  have hh := hBC A.dim K L A.v777681 _ φ hcomp (w663608 K A) m n hm hn w734129 hcf w870350
  have hh' := hBC A.dim K L A.v777681 _ φ hcomp (w663608 K A) m' n' hm' hn' w890298 w896288 w463549
  have hu := h₂ _ hM d₂ Ω w976298 L i y hy hζ w799057 F ρ hρ n n' hn hn'
  have hk : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  exact w595394 hk (by rw [← hh, ← hh', hu])

end w439130.w611278
