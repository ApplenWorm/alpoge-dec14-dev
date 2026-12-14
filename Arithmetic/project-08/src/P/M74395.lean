module
public import P.M35595
public import P.M35897

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

namespace w758358
open w494505

section Regular
variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem w896696 [CharZero k] (w637352 : w187995) (𝓑 : v354052 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.v374654 := by
  intro a
  have ht : Transcendental k 𝓑.t := 𝓑.transcendental
  obtain ⟨l₀, j⟩ := a
  have w846707 : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have w184031 : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [v354052.s]
  apply w196131 w846707
  · refine (w637352 k K 𝓑.t _ ht w184031).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := w716823 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (w713358 _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (w713358 _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have w848662 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [w053564]; exact w184031
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (w637352 k K 𝓑.t⁻¹ _ hti w848662).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (w053564 (k := k) 𝓑.t ▸ w713358 _ _)) (pow_mem ht' _))
    have h := w716823 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [w053564, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := w027036 w846707 (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end Regular

section w991617
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w552000 (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

private theorem w488754 (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _

omit [NumberField F] in
private theorem w694040 {P : F[X][X]} {n n' : ℕ} (h : w027929 P n) (hn : n ≤ n') : w027929 P n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  exact ⟨A, B, hB, w694040 hA hg, w259668.trans hg, fun i j => (w318764 i j).trans hH,
    fun j => (w081617 j).trans hH, he⟩

private theorem w035026 {b b' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hb : b ≤ b') :
    (b : ℝ) * (1 + H) ≤ b' * (1 + H) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)

end w991617

end w758358

open w758358

theorem w998941 : w998966 := by
  intro w121828 w740289 w947525 w418967 w637352 _ G G' w513829 hrep F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ w795580 hH
  have hG : w767388 G := w513829.1
  have w723954 : w126701 G g ≤ G' g := by simpa using w513829.2 g
  obtain ⟨-, -, -, hmono, -, -, -, -, w462571, -, -⟩ := w947525 G hG
  have h3 : G^[3] g ≤ w126701 G g :=
    (hmono 3 99 g g (by norm_num) le_rfl).trans (by simpa using w462571 1 (by norm_num) g)
  have w152520 : 0 ≤ H := (w488754 P₀).trans hH
  obtain ⟨t, y, P, e, hP, w295639, w686147, w274031, he, ht₀, hy₀, w110784, hinf⟩ :=
    w121828 G hG F K P₀ t₀ y₀ g H hK hP₀ w795580 hH
  obtain ⟨𝓑, rfl, hfin, w896121, hcard, hd, hbasis, htable⟩ :=
    w740289 w947525 w418967 w637352 G hG hrep F K t y P e g H hK hP w295639 w686147 w274031 he w152520 w110784 hinf
  have w633919 : G^[3] g ≤ G' g := h3.trans w723954
  have w837062 : ∀ {b : ℕ}, b ≤ G' g → (b : ℝ) * (1 + H) ≤ G' g * (1 + H) :=
    fun hb => w035026 w152520 hb
  refine ⟨𝓑, P, y, ⟨hK, hP, w694040 w686147 w633919, w274031.trans (w837062 w633919),
    w896696 w637352 𝓑 hfin w896121, hfin, w896121, hcard.trans w723954, fun l => (hd l).trans w723954,
    fun l => ⟨w645148 (hbasis l).1 w723954 (w837062 w723954), w645148 (hbasis l).2 w723954 (w837062 w723954)⟩,
    fun l l' a j => (htable l l' a j).trans (w837062 w723954)⟩,
    w645148 ht₀ w633919 (w837062 w633919), w645148 hy₀ w633919 (w837062 w633919)⟩

end w387988.w897473
