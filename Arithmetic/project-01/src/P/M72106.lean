module
public import P.M52630
public import P.M15766
public import P.M65650

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

theorem w738786 (h₁ : w580449) (h₂ : w701178)
    (h₃ : w665666) (h₄ : w559888) (h₅ : w806100)
    (h₆ : w576517) : w787462 :=
  h₆ h₁ h₂ (h₅ h₃ h₄)

theorem w386963
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w762149 g M hM)
    (w364377 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w011239 g M hM)
    (hIn : w761930) (w144644 : w044007) (w725063 : w539907)
    (w025539 : w122312) (w465796 : w521969) (w251088 : w006846)
    (w703352 : w702072) (hTS : w518047) (w415612 : w904817)
    (w674138 : w580449) (w537813 : w572635)
    (w600426 : w581919) (hK : w064101)
    (w436837 : w663668) (w649543 : w787462) (w884265 : w023661) :
    w812175 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hNF g
  obtain ⟨M₂, hM₂, h₂⟩ := w364377 g
  obtain ⟨M₃, w188905, h₃⟩ := hIn g
  obtain ⟨M₄, w117832, h₄⟩ := w144644 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have w451989 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  have hx0 : ρ (X (w450659 hM)) ≠ 0 := by
    intro h
    have hmem : X (w450659 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
    rw [hρ] at hmem
    exact w025539 g M hM L i τ hτ hmem
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact w884265 M hM L F ρ hx0
  obtain ⟨m₀, hm₀⟩ := h₁ M hM d₁ τ hτ L i y hy hζ F ρ hρ
  obtain ⟨m, -, w721131, hcoeff, w003287⟩ := w436837 g M hM L F ρ hx0 m₀
  obtain ⟨N₁, δ, b₀, -, hb₀, -, w285542, -, -, w143018⟩ := h₃ M hM d₃
  refine ⟨m, fun s => ?_⟩
  obtain ⟨⟨ζ, w542722⟩, k, hk, w099518⟩ := w465796 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := w703352 g M hM k hk
  obtain ⟨φ, hφ⟩ := w251088 L i s
  have w335495 : φ (w281611 M 1) = w281611 M k := by
    rw [← w542722, hφ]
    exact w099518 ζ w542722
  obtain ⟨τ', κ₁, hτ', hconst, hiff⟩ := h₂ M hM d₂ φ k hk w335495 σ hσ τ hτ
  obtain ⟨hrel, hconst'⟩ := w537813 g M L i s φ τ τ' σ (w566588 M k) hφ hiff
  obtain ⟨w568087, w546330⟩ := hy
  have w441061 : RingHom.ker ρ = w669031 L s τ' M σ (w566588 M k) :=
    hρ.trans hrel
  have w895881 := hconst' y w568087 κ₁ w546330 hconst
  have hε : ∀ c, ‖w566588 M k c‖ = 1 := (hTS g M hM k).1
  have hd₀ := hm₀ s k hk w099518 σ hσ τ' (κ₁ * φ w568087) hτ' w441061 w895881
  have hfd : w248793 hM m s τ' σ (w566588 M k) =
      w248793 hM m₀ s τ' σ (w566588 M k) := by
    funext z
    simp only [w248793, ← w721131, ← hcoeff]
  have hd : ∀ᵐ z, w248793 hM m s τ' σ (w566588 M k) z =
      (κ₁ * φ w568087) ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    rw [hfd]
    exact hd₀
  have hκ : κ₁ * φ w568087 ≠ 0 :=
    hK g M τ' σ (w566588 M k) (s ∘ y) (κ₁ * φ w568087) b₀ hb₀ hε (w285542 τ' hτ') w895881
  have hc : (κ₁ * φ w568087) ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · have hsep := w143018 τ hτ L i y ⟨w568087, w546330⟩ F ρ hρ s τ' σ (w566588 M k) hτ' hε w441061
    have w112245 := w415612 g M hM L F ρ s τ' σ (w566588 M k) m _ hτ' hε w441061 hsep hd
    refine lt_of_lt_of_le ?_ w112245
    have w557112 : 0 < (τ'.map Complex.im).det := hτ'.2.det_pos
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr w557112).ne' (pow_ne_zero _ ?_)
    exact ENNReal.coe_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hc)
  · have hε0 : ∀ c, w566588 M k c ≠ 0 := fun c h => by
      have h1 := hε c
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have w047399 := w600426 g M L i s φ τ τ' σ (w566588 M k) hε0 hφ w799057 hiff
      (fun p hp hP => h₄ M hM w451989 τ' hτ' p hp hP) F ρ hρ
    have hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ := by
      intro P hP d
      rw [hρ] at hP ⊢
      exact w725063 g M hg L i τ hτ P hP d
    have hle := w649543 g M hM L F ρ s τ' σ (w566588 M k) m _ hτ' hε w441061 hhom w047399 w003287 hd
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (w674138 g τ' M hτ').2)

theorem w892227 (hR : w812175) (hH : w832702) :
    w558099 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hR g
  obtain ⟨M₂, hM₂, h₂⟩ := hH g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ => ?_⟩
  obtain ⟨m, hm⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy hζ w799057 F ρ hρ
  exact ⟨m, hm, h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ L i y hy hζ w799057 F ρ hρ m hm⟩

end w439130.w611278
