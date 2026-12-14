import P.M30886

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492
  w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.v801307 (specialize w807485 v810589 v834387)
open w439130.V.w618655 (v992012 w332159)
open w351061 (ht)
open Fintype (card)

private theorem w968632 {γ ι F : Type} [Field F] (c : γ → F) (t : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c t P = aeval (Sum.elim c t) P := by
  simp [w021680, aeval_def, algebraMap_int_eq]

private theorem w870521 {γ ι : Type} [Fintype γ] [Fintype ι] {G : ℕ → ℕ}
    (quot : w332159 G) {g : ℕ}
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F)
    (t : ι → F)
    (w513829 : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J) (hct : ∀ l, ht (t l) ≤ g * J)
    {P D : MvPolynomial (γ ⊕ ι) ℤ}
    (hP : v992012 g P) (w826361 : v992012 g D) (hD : w021680 c t D ≠ 0) :
    ht (w021680 c t P / w021680 c t D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  have hq : w439130.V.w618655.w913216 g (Sum.elim c t) (w021680 c t P / w021680 c t D) := by
    refine ⟨P, D, hP, w826361, ?_, ?_⟩
    · rwa [← w968632]
    · rw [← w968632, ← w968632, mul_div_cancel₀ _ hD]
  have h := quot g F (γ ⊕ ι) (Sum.elim c t) _ hq
  have w632629 : (0 : ℝ) ≤ J := zero_le_one.trans w513829
  have hsum : ∑ l, ht (Sum.elim c t l) ≤ (g : ℝ) * J + g * (g * J) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ a, ht (c a) ≤ (g : ℝ) * J := by
      calc ∑ a, ht (c a) ≤ ∑ _a : γ, J := Finset.sum_le_sum fun a _ => hc a
        _ = (card γ : ℝ) * J := by simp
        _ ≤ (g : ℝ) * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) w632629
    have h2 : ∑ l, ht (t l) ≤ (g : ℝ) * (g * J) := by
      calc ∑ l, ht (t l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hct l
        _ = (card ι : ℝ) * (g * J) := by simp
        _ ≤ (g : ℝ) * (g * J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (mul_nonneg (Nat.cast_nonneg _) w632629)
    linarith
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (w021680 c t P / w021680 c t D) ≤ G g * (1 + ∑ l, ht (Sum.elim c t l)) := h
    _ ≤ G g * (((g : ℝ) * g + g + 1) * J) := by
      refine mul_le_mul_of_nonneg_left ?_ hG
      nlinarith
    _ = (G g * (g * g + g + 1) : ℕ) * J := by push_cast; ring
theorem w890539 {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] (𝒜 : w712604 γ ι ζ φ μ κ)
    {G : ℕ → ℕ}
    (quot : w332159 G) {g : ℕ} (hsize : 𝒜.v074912 g) (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type)
        [Field F]
    [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (w513829 : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J)
    (hct : ∀ l, ht (t l) ≤ g * J) (hD : w021680 c t 𝒜.D ≠ 0) :
    (∀ j f i, ht (w021680 c t (𝒜.z j f i) / w021680 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J) ∧
      ∀ j f, ht (w021680 c t (𝒜.β j f) / w021680 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  obtain ⟨w826361, hz, hβ, -⟩ := hsize
  exact ⟨fun j f i => w870521 quot hγ hι F J c t w513829 hc hct (hz j f i) w826361 hD,
    fun j f => w870521 quot hγ hι F J c t w513829 hc hct (hβ j f) w826361 hD⟩

end w439130.w078010
