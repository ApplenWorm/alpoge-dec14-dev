module

public import P.M40813
import P.M50149
import P.M66420
import P.M15962
import P.M85177
import P.M11749
import P.M32231
import P.M15815
import P.M16334
import P.M04399
import P.M90532
import P.M02830
import P.M99292

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module Height w960567
open scoped Nat

private theorem w755052 (w936515 : w217716) (w422377 : w087402)
    {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (w285542 : w070969 g M b₀)
    (w663608 : w073470 g M hM) (w498103 : w837310 g M hM δ)
    (w143018 : w089519 g M hM) (hAlg : w031275 g M hM)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : w935068 g M → L) (hy : w046480 i (w667951 M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (w799057 : w211016 L i τ M)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (hρ : w099430 L i τ M F ρ) (hnorm : w205369 hM ρ y N₁)
    (m : w219925 L (w508860 hM ρ) g) (hm : m.v703907) (w098827 : w705884 m) :
    w002538 m (2 * logHeight y / finrank ℚ L + Real.log ((N₁ * δ ! ^ (6 * g) : ℕ) : ℝ) -
      Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀)) := by
  have w449987 := w982218
  have w696391 := w510725
  have w485163 := w295567 w521284
    w400757
  have w320415 := w883689
  have w298416 := w886695
  have w911481 := w199903
  have w098618 := w448998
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
  have hN : 0 < N₁ * δ ! ^ (6 * g) := Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt b₀ :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  have w524035 := w936515 g M hM L y F ρ m m₀ a N₁ δ w966046 hy0 hN₁ hBI
    (w498103 τ hτ L i y hy F ρ hρ) w365541 (hAlg τ hτ L i y hy w799057 hζ F ρ hρ)
  refine w422377 g L (w508860 hM ρ) (w935068 g M) m y a (N₁ * δ ! ^ (6 * g)) _
    hy0 ha hN hb hm w098827 w524035 fun s => ?_
  obtain ⟨τ', σ, ε, κ, hτ', hε, w441061, hκ, w912463⟩ := hs s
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
  linarith

public theorem w883546 : w499134 := by
  intro w936515 w422377 w252689 L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g),
    fun M hM w956047 τ hτ K _ _ i y hy hζ w799057 F _ _ ρ hρ m hm w098827 => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans w956047
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans w956047
  obtain ⟨hN₁, hb₀, w877461, w285542, w663608, w498103, w143018⟩ := h₁ M hM hdvd
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, w264725⟩ := w877461 τ hτ K i y hy hζ w799057
  have hclosed := hAlg g M hM hrel τ hτ K i y hy w799057 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, ψ, w784983, w077858, hcomp⟩ :=
    w598973 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ w799057 hclosed
  obtain ⟨m', w721131, hcoeff, w075085⟩ := w734905 g K K₁ _ _ ψ hcomp m
  have hm' : m'.v703907 := fun s => by
    rw [w075085 s]
    exact hm _
  obtain ⟨hiff, w127870⟩ := w252689 g K K₁ _ _ ψ m m' hcomp w721131 hcoeff w075085
  have hy₁ : w046480 i₁ (w667951 M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  have key := w755052 w936515 w422377 hM hN₁ hb₀ w285542 w663608 w498103 w143018
    (hAlg g M hM hrel) τ hτ K₁ i₁ _ hy₁ hζ₁ w077858 F₁ ρ₁ w784983 (w264725 F₁ ρ₁ w784983) m' hm'
    (hiff.mpr w098827)
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hn : (0 : ℝ) < finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 2 * logHeight (algebraMap K K₁ ∘ y) / finrank ℚ K₁ +
      Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) =
      2 * logHeight y / finrank ℚ K + (Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))) := by
    rw [w560834 K K₁ _ y, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    field_simp
    ring
  exact w127870 _ (hH ▸ key)

end w439130.w611278.w681870
