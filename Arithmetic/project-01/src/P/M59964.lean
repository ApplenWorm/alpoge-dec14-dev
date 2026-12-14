module
public import P.M38405
public import P.M85414

noncomputable section
namespace w439130.w611278.Dual
open Module NumberField IsDedekindDomain w681870
open scoped NNReal ENNReal

namespace w913637

theorem w446038 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K := by
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg ?_) (Real.log_nonneg ?_))
    (Nat.cast_nonneg _)
  · have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · have := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
  {a : L →+* w687479} {ψ : K →+* F} {g : ℕ}

theorem w300627 (hL : w282408) (hB : w202453) (hψ : w475692 a ψ) (m : w219925 L K g)
    (σ : w687479 →+* ℂ) : m.w484065 (σ.comp a) = w144350 σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have w713276 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis w713276 σ).symm

theorem w918089 (hL : w282408) (hB : w202453) (hψ : w475692 a ψ) (m : w219925 L K g)
    (hm : m.v703907) : v024771 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have w713276 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr w713276, fun σ => ?_⟩
  rw [← w300627 hL hB hψ m σ]
  exact hm _

end w913637

open w913637 in
public theorem w726353 : w857625 := by
  intro w188591 w748681 hAB w862524 w686387 w706663 w006444 w762939 hN w898539 R C C₀ C₃ M₂ C₂ w512847 hR hT hS0 hC
  intro n K _ A S w926297 m hm
  have hX := w446038 K S
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · refine v687229.w302951 (hS0 n K A ((w898539 K A).1 h0).1 S w926297 m hm) ?_
    have := (hC A.dim n (finrank ℚ K)).2
    have : (C₀ A.dim n (finrank ℚ K) : ℝ) ≤ C₃ A.dim n (finrank ℚ K) := by exact_mod_cast this
    linarith
  obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, w532567⟩ := w512847 n K A
  obtain ⟨w221876, w924505, w253493⟩ := hR A.dim n
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, c, hψ, w217862, w125360, w870564, w345841, hc, hloc, w075085⟩ :=
    hN A.dim μ (R A.dim n) w221876 K A (algebraMap K w687479) τ u W T hg hμ w924505 hτ hW hu hzar
  have hreg := w918089 w748681 hAB hψ m hm
  obtain ⟨c₁, hc₁⟩ := (w217862.2.2 _ _).1 hreg
  have w967202 : ∀ σ : w687479 →+* ℂ, w144350 σ (ψ m.coeff) (fun j => ψ (m.coord j)) =
      (‖σ c₁‖₊ : ℝ≥0∞) ^ 2 * w144350 σ φ₀ x₀ := fun σ => (w217862.2.2 _ _).2 c₁ hreg.1 hreg.2.1 hc₁ σ
  have w323533 : c₁ ≠ 0 := by
    rintro rfl
    have := (hreg.2.2 (algebraMap w687479 ℂ)).1
    rw [w967202] at this
    simp at this
  have w932595 : ∀ s : w267866, w922246 s (ψ m.coeff) (fun j => ψ (m.coord j)) = s.v c₁ * w922246 s φ₀ x₀ := by
    intro s
    rw [← (w188591 F F s A.dim φ₀ x₀).1 c₁ w323533]
    unfold w922246
    rw [hc₁]
  have w098827 : w705884 m :=
    w006444 K A.v777681 F (algebraMap K w687479) ψ hψ A.dim m (w686387.1 F F (AlgHom.id w687479 F) A.dim φ₀ x₀ _ _ c₁ w217862.2.1 hc₁)
  classical
  obtain ⟨L, _, _, a', y, F', _, _, ρ, ψ', w031074, hζ, hrel, hcone, hψ', hS, -⟩ :=
    w762939 (8 * A.dim) (R A.dim n) w221876 W w924505 hW Ψ x' w125360 (by omega) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ₁', w928273⟩ := hS (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  choose x₁' w681869 using fun i => hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ i))))
  have hx₁ : ψ' ∘ x₁' = x₁ := funext w681869
  have w198582 : v359387 L x₁' := (hAB L _ Ψ a' ψ' hψ' (8 * A.dim) φ₁' x₁').1.mpr (by rw [hx₁]; exact w870564.1)
  have w184838 : φ₁' ≠ 0 := by
    rintro rfl
    exact w870564.2.1 (by rw [← w928273, map_zero])
  obtain ⟨⟨m', w128318, w192222⟩, -⟩ := (w748681 L _ (8 * A.dim)).2 φ₁' x₁' w198582 w184838
  have w221627 : ψ' m'.coeff = φ₁ := by rw [w128318, w928273]
  have w846698 : (fun j => ψ' (m'.coord j)) = x₁ := funext fun j => by rw [w192222, w681869]
  have w577880 : m'.v703907 := by
    intro s
    obtain ⟨σ, rfl⟩ := (w862524 L a').2.2.1 s
    rw [w300627 w748681 hAB hψ' m' σ, w221627, w846698]
    exact w870564.2.2 σ
  have w883278 : w705884 m' := w006444 L _ Ψ a' ψ' hψ' (8 * A.dim) m' (by rw [w221627, w846698]; exact w345841)
  have w718680 := (hT (8 * A.dim)).2 (R A.dim n) w221876 w253493 W hW.1 L ((algebraMap w687479 ℂ).comp a') y w031074 hζ hrel F' ρ
    hcone m' w577880 w883278
  have w267618 := v687229.w302951 w718680 (add_le_add (w532567 S w926297 L _ y w031074) le_rfl)
  have hcmp := w706663 K A.v777681 F (algebraMap K w687479) ψ hψ L _ Ψ a' ψ' hψ' A.dim (8 * A.dim) 8 m m'
    (c * c₁ ^ 8) _ (by norm_num) (mul_ne_zero hc (pow_ne_zero _ w323533)) hm w577880 w098827 (fun s => by
      rw [w221627, w846698, w932595 s, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow,
        mul_comm (s.v c : ℝ≥0∞), mul_assoc]
      gcongr
      exact hloc s) (fun σ => by
      rw [w300627 w748681 hAB hψ m σ, w300627 w748681 hAB hψ' m' σ, w221627, w846698, w967202 σ, map_mul,
        map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow]
      calc _ = ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * ((‖σ c‖₊ : ℝ≥0∞) ^ 2 * w144350 σ φ₁ x₁) := by ring
        _ ≤ ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * w144350 σ φ₀ x₀ ^ 8 := by gcongr; exact w075085 σ
        _ = _ := by ring) w267618
  refine v687229.w302951 hcmp ?_
  have h1 := (hC A.dim n (finrank ℚ K)).1
  have h2 : (C A.dim n (finrank ℚ K) : ℝ) + C₂ (8 * A.dim) (R A.dim n) + 1 ≤ C₃ A.dim n (finrank ℚ K) := by
    exact_mod_cast h1
  have h3 : 0 ≤ 1 / (n + 1 : ℝ) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
    finrank ℚ K) := mul_nonneg (by positivity) hX
  have h4 : (0 : ℝ) ≤ C A.dim n (finrank ℚ K) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ C₂ (8 * A.dim) (R A.dim n) := Nat.cast_nonneg _
  nlinarith
