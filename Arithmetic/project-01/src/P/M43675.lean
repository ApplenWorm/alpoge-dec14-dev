import Mathlib
import P.M16618
set_option autoImplicit false

noncomputable section
namespace w230523
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma w232222 (s t : ℝ) : w221971 (s + t) = w221971 s * w221971 t := by
  unfold w221971; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma w294594 (t : ℝ) (k : ℤ) : w221971 (t + k) = w221971 t := by
  rw [w232222]
  have : w221971 k = 1 := by
    unfold w221971
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma w279352 (t : ℝ) : w221971 (-t) * w221971 t = 1 := by
  rw [← w232222, neg_add_cancel]; unfold w221971; simp

private lemma w593177 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    v407895 E (x + y) z = v407895 E x z + v407895 E y z := by
  simp [v407895, add_dotProduct]

private lemma w894169 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    v407895 E x (y + z) = v407895 E x y + v407895 E x z := by
  simp [v407895, mulVec_add, dotProduct_add]

private lemma w861230 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    v407895 E (c • x) y = c * v407895 E x y := by
  simp [v407895, smul_dotProduct]

private lemma w310673 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    v407895 E x (c • y) = c * v407895 E x y := by
  simp [v407895, mulVec_smul, dotProduct_smul]

private lemma w689224 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : v407895 E x y = -v407895 E y x := by
  unfold v407895
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma w216968 (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    v407895 E (w011396 a) (w011396 b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [v407895, w011396, dotProduct, mulVec]

private lemma w788862 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : w062698 E (w011396 a) θ = s • θ) (q : ι → ℝ) :
    θ (q + w011396 a) = s * w221971 (-v407895 E (w011396 a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [w062698, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination w221971 (-(v407895 E (w011396 a) q / 2)) * h - θ (q + w011396 a) * w279352 (v407895 E (w011396 a) q / 2)

private lemma w566738 (hA : v191352) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : w385834 E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • w011396 μ) = w221971 (-v407895 E (w011396 μ) p) * θ p := by
  have hT : w062698 E (w011396 μ) (w062698 E (w011396 μ) θ) = θ := by
    rcases hθ.w443008 μ with h | h <;> rw [h]
    · exact h
    · have : w062698 E (w011396 μ) (-θ) = -w062698 E (w011396 μ) θ := by funext x; simp [w062698]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (w011396 μ) (w011396 μ) θ
  have h0 : v407895 E (w011396 μ) (w011396 μ) = 0 := by
    have := w689224 hθ.w455305.w313531 (w011396 μ) (w011396 μ); linarith
  rw [hT, h0, zero_div, show w221971 0 = 1 by unfold w221971; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [w062698] at h3
  rw [w593177, show (v407895 E (w011396 μ) p + v407895 E (w011396 μ) p) / 2 = v407895 E (w011396 μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, w279352, one_mul]

omit [Fintype ι] in
private lemma w268264 (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((v040221 N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [v040221]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma w344999 (hA : v191352) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : w385834 E J θ) (N : ℕ) (hN : 0 < N) (a b w032096 w246440 : ι → ℤ) :
    w062698 E (v099498 N (a + (2 * (N : ℤ) ^ 2) • w032096)) θ (v099498 N (b + (2 * (N : ℤ) ^ 2) • w246440)) =
      w062698 E (v099498 N a) θ (v099498 N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      v099498 N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • w011396 u + (2 * N : ℝ) • w011396 c := by
    intro u c; funext i; simp [v099498, w011396]; field_simp
  have hf : ∀ u : ι → ℤ, v099498 N u = (N : ℝ)⁻¹ • w011396 u := by
    intro u; funext i; simp [v099498, w011396, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (w032096 i + w246440 i)
  have hμ : w011396 μ = (N : ℝ) • (w011396 w032096 + w011396 w246440) := by funext i; simp [μ, w011396]
  have w379370 : (N : ℝ)⁻¹ • w011396 b + (2 * N : ℝ) • w011396 w246440 + ((N : ℝ)⁻¹ • w011396 a + (2 * N : ℝ) • w011396 w032096)
      = ((N : ℝ)⁻¹ • w011396 b + (N : ℝ)⁻¹ • w011396 a) + (2 : ℝ) • w011396 μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [w062698]
  rw [w379370, w566738 hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← w294594 _ (a ⬝ᵥ (E *ᵥ w246440) + 2 * (N : ℤ) ^ 2 * (w032096 ⬝ᵥ (E *ᵥ w246440))
    - w032096 ⬝ᵥ (E *ᵥ a) - w246440 ⬝ᵥ (E *ᵥ b) - w246440 ⬝ᵥ (E *ᵥ a))]
  rw [← w232222, hμ]
  congr 1
  simp only [w593177, w894169, w861230, w310673, w216968]
  push_cast
  field_simp
  ring

private lemma w878796 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : w062698 E (w011396 a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : v407895 E y (w011396 a) = k) :
    w062698 E y θ (p + w011396 a) = s * w221971 (-v407895 E (w011396 a) p / 2) * w062698 E y θ p := by
  simp only [w062698]
  rw [add_right_comm, w788862 hs]
  have key : w221971 (v407895 E y (p + w011396 a) / 2) * w221971 (-v407895 E (w011396 a) (p + y) / 2)
      = w221971 (-v407895 E (w011396 a) p / 2) * w221971 (v407895 E y p / 2) := by
    conv_rhs => rw [← w232222, ← w294594 _ k]
    rw [← w232222]; congr 1
    rw [w894169, w894169, w689224 hE (w011396 a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem w512401 : v191352 → w817818 := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨w032096, hca⟩ := w268264 N hN a
    obtain ⟨w246440, hcb⟩ := w268264 N hN b
    have w986238 : (fun i => (((v040221 N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • w032096 := by
      funext i; simp [hca i]
    have w779527 : (fun i => (((v040221 N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • w246440 := by
      funext i; simp [hcb i]
    simp only [w389865]
    rw [w986238, w779527]
    exact w344999 hA hθ N hN a b w032096 w246440
  · rcases hθ.w443008 a with h | h
    · refine ⟨1 * w221971 (-v407895 E (w011396 a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact w878796 hθ.w455305.w313531 (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * w221971 (-v407895 E (w011396 a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact w878796 hθ.w455305.w313531 (by rw [h, neg_one_smul]) p y k hk
  · have w004449 : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.w455305.w317477
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix w004449
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, v407895 E y (w011396 (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have w573381 : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = w011396 z := by
      funext j
      have hs : w011396 (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [w011396, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [w011396] at hz ⊢
      rw [← hz j]
      change _ = v407895 E y (w011396 (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, w310673]
      unfold v407895
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = w011396 (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = w011396 (vecMul z E⁻¹) := by
            rw [w573381]; funext k; simp [w011396, vecMul, dotProduct]
    have w862039 : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [v099498]
    rw [← show (w011396 (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end w230523
