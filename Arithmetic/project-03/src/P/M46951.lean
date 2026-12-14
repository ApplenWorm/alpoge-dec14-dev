module
public import P.M54826
public import P.M50325
public import P.M18382
public import P.M60256
public import P.M04014
public import P.M74831
public import P.M13684
public import P.M12422
public import P.M38986

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module

theorem w501543 (hIn : w761930) (w449987 : w277865)
    (w696391 : w979603) (w485163 : w572592)
    (w320415 : w910744) (hGE : w158056) (w719167 : w299788)
    (w885699 : w155043) (w208019 : w108878) (w161420 : w265787)
    (w201239 : w928159) (w415612 : w954921) (w298416 : w904817)
    (w911481 : w897726) (w098618 : w258057) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
      w484546 g M hM N₁ ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
        w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        w211016 L i τ M →
        ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
          w099430 L i τ M F ρ → w205369 hM ρ y N₁ →
          ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
            y ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧
              (∀ w : HeightOneSpectrum (𝓞 L),
                ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                  Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.w229363 w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hIn g
  refine ⟨M₁, hM₁, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, δ, b₀, hN₁, hb₀, w877461, w285542, w663608, w498103, w143018⟩ := h₁ M hM hdvd
  refine ⟨N₁ * δ.factorial ^ (4 * g), (2 * Real.pi) ^ g * Real.sqrt b₀, N₁,
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos δ) _),
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀), w877461,
    fun τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ hnorm m hm => ?_⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨w568087, w546330⟩ := hy
    have h0 : ∀ c, w667951 M τ c = 0 := fun c => by
      have := congrFun w546330 c
      simpa using this
    have h := w285542 τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have w966046 : ρ (X (w450659 hM)) ≠ 0 := by
    intro h0
    have hmem : X (w450659 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = w798904 L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := w449987 g M τ hτ (w450659 hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have w296174 : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : w935068 g M ≃ w935068 g M}
      {ε : w935068 g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, w137641 τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * w667951 M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ w336326
    have h0 : ∀ c, w667951 M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [w336326, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := w285542 τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have w961354 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, w441061, hκ, w912463⟩ := hs i
  obtain ⟨a, ha, w365541⟩ := w320415 w696391 w485163 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε w441061
    (w143018 τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε w441061)
    (w663608 τ hτ L i y hy hζ w799057 F ρ hρ i τ' σ ε hτ' hε w441061)
    (mul_ne_zero (pow_ne_zero _ (w296174 hτ' hε hκ)) (pow_ne_zero _ w961354)) w912463 hm
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := w201239 hGE w719167 w885699 w208019 w161420 g M hM L y F ρ m m₀ a N₁ δ w966046 hy0 ha hN₁ hBI
      (w498103 τ hτ L i y hy F ρ hρ) w365541 w
    apply w415612 g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj w448920
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj w448920
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, w441061, hκ, w912463⟩ := hs s
    have h1 := w696391 g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε w441061 w365541
    have h2 := w911481 g M L F ρ s τ' σ ε hτ' hε w441061 a
    have hc : ∀ᵐ z, w248793 hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, w912463] with z e1 e2 w694113
      rw [e1, w694113]
      change w692027 s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := w298416 g M hM L F ρ s τ' σ ε m _ hτ' hε w441061
      (w143018 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε w441061) hc
    have hr := w098618 g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (w285542 τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem w282146 (w255027 : w607637)
    (w177014 : w214505) (w460416 : w327422)
    (w799137 : w875205) (w078277 : w826866)
    (w419388 : w342413) (w671611 : w112931)
    (w547664 : w085837) (w104989 : w813422)
    (w998729 : w039321) (w377719 : w836727)
    (w885699 : w774698) : w155043 :=
  have hU : w254701 := w078277 w799137
  w885699 (w792219 (w460416 (w177014 w255027))
    (w547664 (w096025 w419388 (w671611 hU)))
    (w972711 (w104989 hU)
      (w534095 (w998729 hU w419388 (w671611 hU)))) (w460786 (w761286 w377719 hU)))

theorem w700181 (hIn : w761930) (w449987 : w277865)
    (w696391 : w979603) (w181020 : w151347)
    (w959197 : w044985) (w485163 : w786456)
    (w320415 : w910744) (hGE : w158056) (w719167 : w299788)
    (w908336 : w155043) (w208019 : w108878)
    (w161420 : w265787) (w201239 : w928159) (w415612 : w954921)
    (w298416 : w904817) (w911481 : w897726) (w098618 : w258057) :
    w847451 := by
  intro g
  obtain ⟨M₀, w140021, h⟩ := w501543 hIn w449987 w696391 (w485163 w181020 w959197) w320415 hGE w719167
    w908336 w208019 w161420 w201239 w415612 w298416 w911481 w098618 g
  refine ⟨M₀, w140021, fun M hM hdvd => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, -, hloc⟩ := h M hM hdvd
  refine ⟨N, b, N₁, hN, hb, fun τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, w075085⟩ := hloc τ hτ L i y hy hζ w799057 F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin, w075085⟩

theorem w388670 {c r : ℝ} {x : EReal} (hc : 0 < c)
    (h : (c : EReal) * x ≤ ((c * r : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hc] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hc)

theorem w079044 (hIn : w761930) (w449987 : w277865)
    (w696391 : w979603) (w181020 : w151347)
    (w959197 : w044985) (w485163 : w786456)
    (w320415 : w910744) (hGE : w158056) (w719167 : w299788)
    (w908336 : w155043) (w208019 : w108878)
    (w161420 : w265787) (w201239 : w928159) (w415612 : w954921)
    (w298416 : w904817) (w911481 : w897726) (w098618 : w258057)
    (w105017 : w493513) (w740395 : w573904) (w226872 : w592138)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), w031275 g M hM)
    (hBC : w356554) : w528059 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := w501543 hIn w449987 w696391 (w485163 w181020 w959197) w320415 hGE w719167
    w908336 w208019 w161420 w201239 w415612 w298416 w911481 w098618 g
  refine ⟨M₁, hM₁, fun M hM hdvd d => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, w877461, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ w799057 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, w264725⟩ := w877461 τ hτ L i y hy hζ w799057
  have hclosed : ∀ k : w508860 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (w508860 hM ρ)) :=
    hAlg g M hM τ hτ L i y hy w799057 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, w784983, w077858, hcomp⟩ := w740395 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ w799057 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (w508860 hM ρ) (w508860 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : w046480 i₁ (w667951 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, w075085⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ w077858 F₁ ρ₁ w784983 (w264725 F₁ ρ₁ w784983) m' hm'
  have key := w105017 g L₁ _ m' (w935068 g M) _ a N b hy0 ha hN hb hfin w075085
  rw [w226872 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have w125541 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply w388670 hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [w125541]
  ring

end w439130.w611278
