import P.M62577

noncomputable section
namespace w439130.v262029.v819083.w623282
open MvPolynomial NumberField w439130.V w439130.V.v817492
open w439130.v262029.w988133.v645707.w842788.w645874 (w206972 w839541)
open Fintype (card)

namespace w438540

theorem w336854 {F : Type} [Field F] [NumberField F] : house (1 : F) ≤ 1 := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simp

theorem w915336 {F : Type} [Field F] [NumberField F] : w439130.v896959.w168457 (1 : 𝓞 F) = 0 := by
  rw [w439130.v896959.w168457, show ((1 : 𝓞 F) : F) = 1 by simp]
  rw [max_eq_left w336854, Real.log_one]

theorem w376353 {F ι : Type} [Field F] [Fintype ι] (v : F → ℝ) (w573381 : ∀ a, 0 < v a ↔ a ≠ 0)
    (μ : ι → F) (I₀ : ι) (h₀ : μ I₀ ≠ 0) : ∃ I, μ I ≠ 0 ∧ ∀ I', v (μ I') ≤ v (μ I) := by
  obtain ⟨I, -, hI⟩ := Finset.exists_max_image Finset.univ (fun I => v (μ I)) ⟨I₀, Finset.mem_univ _⟩
  refine ⟨I, fun w579418 => ?_, fun I' => hI I' (Finset.mem_univ _)⟩
  have hle := hI I₀ (Finset.mem_univ _)
  have hzero' : ¬ 0 < v 0 := fun h => (w573381 0).1 h rfl
  rw [w579418] at hle
  exact hzero' (lt_of_lt_of_le ((w573381 _).2 h₀) hle)

end w438540

open w438540 in
theorem w568825 : w438540 := by
  intro F γ σ _ _ _ _ _ r 𝓛 c₀ x V A w552858 ρ hρ 𝒮 c t ϑ _ w721131 hA z' Λ hΛ w477261 hdir
  choose L hL using fun l => w206972 𝒮 c t ϑ l
  have hx := w552858.ne_zero
  have w748681 : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, w839541] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → F) l,
      x l * 𝒮.w481404 c t ϑ (Sum.elim (z' b) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.w481404 c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, w839541, w748681, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have w346771 : ∀ I, 𝒮.v015178 c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [w156643.v015178]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.v015178 c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have w313712 : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, w552858.w108307]
    rw [w346771, w313712, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have w557112 : ∀ I, 𝒮.v015178 c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI w579418 =>
    hI (by rw [w346771, w579418, mul_zero])
  have w225853 : ∀ b y (I : Fin 𝓛.s → σ ⊕ Fin r),
      (∀ j, ((fun l => x l * 𝒮.w481404 c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) (I j) = 0) →
      ∀ j, 𝒮.w481404 c t ϑ (Sum.elim (z' b) y) (I j) = 0 := by
    intro b y I w579418 j
    have h := w579418 j
    simp only [Pi.add_apply] at h
    rw [hsplit] at h
    exact (mul_eq_zero.1 h).resolve_left (hx _)
  have hquot : ∀ b y l, ((fun l => x l * 𝒮.w481404 c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) l / x l =
      𝒮.w481404 c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Pi.add_apply]
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  refine ⟨fun b i => ?_, fun w011396 => ?_, 1, one_ne_zero, by rw [w915336]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [w721131] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [w439130.V.w021680, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', w315725⟩ := w477261 fun i => w011396 i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := w315725 i
    rw [hL, w839541, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, w839541, w748681, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, hI, w651298⟩ := w376353 w (fun _ => FinitePlace.pos_iff) (𝒮.v015178 c t ϑ) _ hI₀
    refine ⟨I, w557112 I hI, fun b y w579418 l => ?_⟩
    have key := (((hdir b).2 I y hI (w225853 b y I w579418) l).1 w w651298)
    rw [hquot]
    simpa using key
  · obtain ⟨I, hI, w651298⟩ := w376353 w (fun _ => InfinitePlace.pos_iff) (𝒮.v015178 c t ϑ) _ hI₀
    refine ⟨I, w557112 I hI, fun b y w579418 l => ?_⟩
    rw [hquot]
    exact ((hdir b).2 I y hI (w225853 b y I w579418) l).2 w w651298

end w439130.v262029.v819083.w623282
