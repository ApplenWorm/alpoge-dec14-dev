module
public import P.M72428

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial IntermediateField

private def w696541 (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), f k

private theorem w272395 (f : ℕ → ℕ) : Monotone (w696541 f) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private theorem w101110 (f : ℕ → ℕ) (n : ℕ) : f n ≤ w696541 f n :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

def w535288 (G : ℕ → ℕ) (b : ℕ) : ℕ := 2 * b + 1 + G b

def w671418 (w259781 w938601 : ℕ → ℕ) (b : ℕ) : ℕ := w259781 (w535288 w938601 b)

theorem w612977 {σ : Type} {X n m : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : v721114 2 n P)
    (hnm : n ≤ m) : v721114 X m P :=
  ⟨h.1.trans hnm, h.2.trans ((Nat.pow_le_pow_left hX n).trans (Nat.pow_le_pow_right (by omega) hnm))⟩

theorem w359949 {X b s : ℕ} (hX : 2 ≤ X) {y : w658516 s} (h : ∀ χ : w658516 s →+* ℂ, ‖χ y‖ ≤ 1) :
    v489348 X b y := by
  intro χ r hr _
  refine (h χ).trans (one_le_pow₀ ?_)
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem w785669 (hH : w287648) {X a b s : ℕ} (hX : 2 ≤ X) {K : w246491 s} {f : K} (h : w046834 X a f)
    (hab : a ≤ b) : w046834 X b f := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, hf⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 w157985 hab, (hH s X a b z z hX).1 w787437 hab, w333658, hf⟩

private theorem w731671 {X b s : ℕ} (hX : 2 ≤ X) (K : w246491 s) : w046834 X b (1 : K) :=
  ⟨1, 1, by simp, by simp, w359949 hX fun χ => by simp,
    w359949 hX fun χ => by simp, one_ne_zero, by simp⟩

theorem w767764 {X b s : ℕ} (hX : 2 ≤ X) {K : w246491 s} {f : K} (h : w046834 X b f) : w046834 X b (w892626 f) := by
  unfold w892626
  split_ifs
  · exact w731671 hX K
  · exact h

theorem w996464 {s : ℕ} (Θ : w658516 s) : IsIntegral (w932981 s) (Θ : w384117 s) :=
  ((mem_integralClosure_iff (w222586 s) (w384117 s)).1 Θ.2).tower_top

theorem w225434 {s : ℕ} (Θ : w658516 s) :
    Module.finrank (w932981 s) (w947883 Θ) ≤ (minpoly (w222586 s) Θ).natDegree := by
  have hi : IsIntegral (w222586 s) (Θ : w384117 s) := (mem_integralClosure_iff (w222586 s) (w384117 s)).1 Θ.2
  rw [w947883, adjoin.finrank (w996464 Θ)]
  have hm := minpoly.monic hi
  have hp : ((minpoly (w222586 s) (Θ : w384117 s)).map (algebraMap (w222586 s) (w932981 s))) ≠ 0 :=
    (hm.map _).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (w932981 s) (Θ : w384117 s) hp
    (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have := Polynomial.natDegree_le_natDegree hd
  rw [hm.natDegree_map] at this
  have heq : minpoly (w222586 s) (Θ : w384117 s) = minpoly (w222586 s) Θ :=
    minpoly.algebraMap_eq Subtype.val_injective Θ
  rwa [heq] at this

theorem w632974 {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : w647568 X b₀ s d t c) :
    w046834 X b 𝔽.w579535 := by
  have hζ : v489348 X b 𝔽.ζ := w359949 hX fun χ => by
    have h1 : ‖χ 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).1 h1).le
  exact ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simp, hζ, w359949 hX fun χ => by simp, one_ne_zero,
    by simp [w647568.w579535]⟩

theorem w599657 {X b₀ s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : w647568 X b₀ s d t c)
    (i : Fin d) : w046834 X b₀ (𝔽.conj i) := by
  have hcast : ((𝔽.g₀ : w658516 s) : w384117 s) = (𝔽.g₀ : w384117 s) := by simp
  have w333658 : (𝔽.g₀ : w658516 s) ≠ 0 := by
    intro h
    have := congrArg 𝔽.χ h
    rw [map_intCast, map_zero, Int.cast_eq_zero] at this
    exact 𝔽.hg.1 this
  have hg0 : (𝔽.g₀ : w384117 s) ≠ 0 := by
    rw [← hcast]
    exact fun h => w333658 (Subtype.ext h)
  have w429106 : v489348 X b₀ (𝔽.g₀ : w658516 s) := by
    intro χ r hr _
    rw [map_intCast, Complex.norm_intCast]
    have h1 : |(𝔽.g₀ : ℝ)| ≤ (X : ℝ) ^ b₀ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast 𝔽.hg.2
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  refine ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hcast]; exact intCast_mem _ _, (𝔽.hy i).2.1, w429106, w333658, ?_⟩
  rw [hcast]
  simp only [w647568.conj, IntermediateField.coe_div, SubringClass.coe_intCast]
  exact div_mul_cancel₀ _ hg0

theorem w506106 (hH : w287648) (hG : w352716) {w259781 w938601 : ℕ → ℕ} (hF : w945755 w259781)
    (hS : w017585 w938601) (w707638 : Monotone w938601) {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ}
    (𝔽 : w647568 X b₀ s d t c) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hs : s ≤ b) (hd : d ≤ b) (a : v719381 d) :
    w046834 X (w671418 w259781 w938601 b) (a.v929462 𝔽.w579535 𝔽.conj) ∧
      w046834 X (w671418 w259781 w938601 b) (a.val 𝔽.w579535 𝔽.conj) := by
  haveI : FiniteDimensional (w932981 s) (w947883 𝔽.Θ) := adjoin.finiteDimensional (w996464 𝔽.Θ)
  obtain ⟨𝒟⟩ := hG s (w947883 𝔽.Θ)
  have w224255 : b ≤ w535288 w938601 b := by unfold w535288; omega
  have w768197 := hF X (w535288 w938601 b) s (w947883 𝔽.Θ) 𝒟 hX (hs.trans w224255)
    ((w225434 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans w224255)))
  obtain ⟨P, P', hP, hP', w000881⟩ := hS d a
  have w597734 := w000881 (w947883 𝔽.Θ) 𝔽.w579535 𝔽.conj
  have hconj : ∀ i, w046834 X (w535288 w938601 b) (𝔽.conj i) := fun i =>
    w785669 hH hX (w599657 hX 𝔽 i) (hb₀.trans w224255)
  have hargs : ∀ o : Option (Fin d × Bool), w046834 X (w535288 w938601 b)
      (o.elim 𝔽.w579535 fun p => if p.2 then (𝔽.conj p.1)⁻¹ else 𝔽.conj p.1) := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact w632974 hX 𝔽
    · exact hconj i
    · exact (w768197.1 _ (hconj i)).1
  have hcard : Fintype.card (Option (Fin d × Bool)) ≤ w535288 w938601 b := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, w535288]
    omega
  have w230428 : w938601 d ≤ w535288 w938601 b := (w707638 hd).trans (by unfold w535288; omega)
  refine ⟨?_, ?_⟩
  · rw [← w597734.1]
    exact w768197.2.2 _ _ P hcard hargs (w612977 hX hP w230428)
  · rw [← w597734.2]
    exact w768197.2.2 _ _ P' hcard hargs (w612977 hX hP' w230428)

end w439130.w966260.w930355

open w439130.w966260.w930355 in
theorem w439130.w966260.w930355.w297790 : w439130.w966260.w930355.w755300 := by
  rintro hH hG ⟨w259781, w927910⟩ ⟨w938601, w707638⟩
  refine ⟨w671418 (w696541 w259781) (w696541 w938601), fun G _ w912953 => ?_⟩
  have hF := w927910 _ (w272395 w259781) (w101110 w259781)
  have hS := w707638 _ (w272395 w938601) (w101110 w938601)
  intro X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  obtain ⟨h1, h2⟩ := w506106 hH hG hF hS (w272395 w938601) 𝔽 hX hb₀ hs hd a
  exact ⟨w785669 hH hX (w767764 hX h2) (w912953 b), w785669 hH hX (w767764 hX h1) (w912953 b)⟩
