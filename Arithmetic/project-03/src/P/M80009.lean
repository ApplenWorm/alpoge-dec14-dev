module

public import P.M39483
import P.M50149
import P.M66420
import P.M15962
import P.M85177
import P.M11749
import P.M32231
import P.M39280
import P.M22537
import P.M39941
import P.M97566
import P.M88744
import P.M10161
import P.M73144
import P.M55754
import P.M74693
import P.M54267
import P.M89622
import P.M65073
import P.M19541
import P.M63894
import P.M99904
import P.M73477
import P.M20751
import P.M90527
import P.M15815
import P.M16334
import P.M04399
import P.M45425
import P.M90532
import P.M02830
import P.M68756
import P.M99292
import P.M59853
import P.M02187
import P.M95233
import P.M46951
import P.M25005

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module w960567

private theorem w706508 {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (w285542 : w070969 g M b₀)
    (w663608 : w073470 g M hM) (w498103 : w837310 g M hM δ)
    (w143018 : w089519 g M hM) :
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
                  Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) : ℝ) :
                    EReal) ≤ m.w229363 w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) +
                Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) : ℝ) : EReal) ≤
                  ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) := by
  have w449987 := w982218
  have w696391 := w510725
  have w485163 := w295567 w521284
    w400757
  have w320415 := w883689
  have hGE := w625791
  have w719167 := w884135
  have w885699 := w282146 w072009
    w948300 w932764
    w956115 w893890
    w063286 w211933
    w449558 w578998
    w067438 w915025 w981056
  have w208019 := w694197
  have w161420 := w689562
  have w201239 := w920307
  have w415612 := w292568
  have w298416 := w886695
  have w911481 := w199903
  have w098618 := w448998
  intro τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ hnorm m hm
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
    have hc : ∀ᵐ z, w248793 hM m s τ' σ ε z =
        s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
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

theorem w068211 : w635442 := by
  intro L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g), fun M hM w956047 d => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans w956047
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans w956047
  obtain ⟨hN₁, hb₀, w877461, w285542, w663608, w498103, w143018⟩ := h₁ M hM hdvd
  have hloc := w706508 hM hN₁ hb₀ w285542 w663608 w498103 w143018
  have hN : 0 < N g M * (δ g M).factorial ^ (4 * g) :=
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  intro τ hτ K _ _ i y hd hy hζ w799057 F _ _ ρ hρ m hm
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, w264725⟩ := w877461 τ hτ K i y hy hζ w799057
  have hclosed : ∀ k : w508860 hM ρ, IsAlgebraic K k →
      k ∈ Set.range (algebraMap K (w508860 hM ρ)) :=
    hAlg g M hM hrel τ hτ K i y hy w799057 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, w784983, w077858, hcomp⟩ :=
    w598973 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ w799057 hclosed
  obtain ⟨m', hm', hle⟩ := w042276 w839077
    w734905 w765408
    (w501387 w338888 w566863)
    g K K₁ (w508860 hM ρ) (w508860 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : w046480 i₁ (w667951 M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, w075085⟩ :=
    hloc τ hτ K₁ i₁ _ hy₁ hζ₁ w077858 F₁ ρ₁ w784983 (w264725 F₁ ρ₁ w784983) m' hm'
  have key := w667764 g K₁ _ m' (w935068 g M) _ a _ _ hy0 ha hN hb
    hfin w075085
  rw [w560834 K K₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have w125541 : (Module.finrank ℚ K₁ : ℝ) = d * Module.finrank K K₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    ring
  apply w388670 hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [w125541, w573305]
  ring

end w439130.w611278
