module

public import P.M26065
public import P.M86618
public import P.M52190
import P.M67114
import P.M69373
import P.M79322
import P.M50049
import P.M01645
import P.M59085
import P.M04793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v359527.w897836

open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

private theorem w873493 {r m k n i₀ kl w202795 : ℕ} {g : w566519} {f : ℕ → ℕ} (w044520 : ∀ μ, w710799 g f μ ≤ n)
    (w539582 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + w202795) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ)
    (hij : (i : ℕ) + j < w710799 g f μ) :
    w601501 r m k n g i₀ kl w202795 i j μ = v795985.w313887 r m k (w710799 g f) i j μ := by
  classical
  have hpos : w710799 g f μ ≠ 0 := by omega
  obtain ⟨t, _, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hμt : μ ∈ g.w158275 t := by
    by_contra hc
    exact w713276 (if_neg hc)
  have hft : f t ≠ 0 := by
    intro hc
    exact w713276 (by simp [hc])
  obtain ⟨w038255, w342257⟩ := w539582 t hft
  have hjn : j < n := lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_lt_of_le hij (w044520 μ))
  have hnt : v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i) j μ = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) := by
    unfold v193216.w715442
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_Ico.2 ⟨by omega, w342257⟩)]
    · simp [if_pos w038255, Set.indicator_of_mem hμt]
    · intro t' _ ht'
      have hno : μ ∉ g.w158275 t' := fun hc => Set.disjoint_left.1 (w566519.w706957 g ht') hc hμt
      simp [hno]
  simp only [w601501, v795985.w313887, if_pos hjn, if_pos hij, hnt]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have h5 : (5 * (m : ℝ≥0)) ≠ 0 := by positivity
    have hc : (5 * (m : ℝ≥0)) * (((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m)) = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) := by
      field_simp
    rw [hc, Nat.cast_add]

private theorem w346514 {r m k n i₀ kl w202795 : ℕ} {g : w566519} {f : ℕ → ℕ} (w044520 : ∀ μ, w710799 g f μ ≤ n)
    (w539582 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + w202795) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    v795985.w313887 r m k (w710799 g f) i j μ ≤ w601501 r m k n g i₀ kl w202795 i j μ := by
  by_cases hij : (i : ℕ) + j < w710799 g f μ
  · exact (w873493 w044520 w539582 i j μ hij).ge
  · simp only [v795985.w313887, if_neg hij]
    positivity

private theorem w201526 {p : ℕ} [Fact p.Prime] {r m k n i₀ kl w202795 : ℕ} {g : w566519} {f : ℕ → ℕ}
    (w044520 : ∀ μ, w710799 g f μ ≤ n) (w539582 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + w202795) (i : Fin (m + 1)) :
    w883580.Cone.v376252 p n (w601501 r m k n g i₀ kl w202795 i) (v795985.w313887 r m k (w710799 g f) i) =
      w883580.Cone.v376252 p n (v795985.w313887 r m k (w710799 g f) i) (v795985.w313887 r m k (w710799 g f) i) := by
  unfold w883580.Cone.v376252
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w357961.w560388.w025060]
  congr 1
  funext μ
  by_cases hij : (i : ℕ) + j < w710799 g f μ
  · rw [show w883580.v036057 p (w601501 r m k n g i₀ kl w202795 i j) μ = w883580.v036057 p (v795985.w313887 r m k (w710799 g f) i j) μ by
      unfold w883580.v036057 Set.indicator
      rw [w873493 w044520 w539582 i j μ hij]]
  · have h0 : w883580.v036057 p (v795985.w313887 r m k (w710799 g f) i j) μ = 0 := by
      simp [w883580.v036057, Set.indicator_apply, v795985.w313887, hij]
    simp [h0]

theorem w500434 {w : w883580.w178017} {n : ℕ} {ϖ : ℝ≥0} {g : w566519} {f : ℕ → ℕ} {r m k i₀ kl w202795 : ℕ}
    (w062960 : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : v795985.w533285 P n ϖ (w710799 g f)) (w539582 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + w202795)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : w838105 δ (v795985.v475459 (w.sys P h7) n ϖ m k (w710799 g f))
      (w883580.Cone.v896483 (w.sys P h7) n (w601501 r m k n g i₀ kl w202795))) :
    w838105 (√(4 * δ * √(w183652 P n (v795985.w313887 r m k (w710799 g f)) (v795985.w313887 r m k (w710799 g f)))))
      (w883580.Cone.v896483 (w.sys P h7) n (v795985.w313887 r m k (w710799 g f))) (v795985.v475459 (w.sys P h7) n ϖ m k (w710799 g f)) := by
  classical
  have hW : w883580.w356041 := w.w012600
  have hmn : m ≤ n := by omega
  have w044520 : ∀ μ, w710799 g f μ ≤ n := hB.le
  have ha : ∀ i, w883580.w849085 n (v795985.w313887 r m k (w710799 g f) i) := v795985.w510778 hB
  have hb : ∀ i, w883580.w849085 n (w601501 r m k n g i₀ kl w202795 i) := fun i => by
    have hsplit : w601501 r m k n g i₀ kl w202795 i = ((5 * r - k : ℕ) : ℝ≥0) • w883580.Cone.w398937 n 1 +
        (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i) := by
      funext j μ
      simp only [w601501, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w883580.Cone.w398937]
      split_ifs <;> simp
    rw [hsplit]
    exact w883580.Cone.w569116.w390647 (w664613.w491507 (w664613.w447364 n) _)
      (w664613.w491507 (w664613.w172477 g hmn i₀ kl w202795 _) _)
  have he : ∀ E : w131897 → Fin (m + 1) → ZMod ((P : ℕ) ^ n), w369767 E →
      w530770 (w883580.Cone.v896483 (w.sys P h7) n (w601501 r m k n g i₀ kl w202795) E)
               (w883580.Cone.v896483 (w.sys P h7) n (v795985.w313887 r m k (w710799 g f)) E) -
        w530770 (v795985.v475459 (w.sys P h7) n ϖ m k (w710799 g f) E)
          (w883580.Cone.v896483 (w.sys P h7) n (v795985.w313887 r m k (w710799 g f)) E) ≤ 0 := by
    intro E hE
    rw [w883580.Cone.w241033 (w.sys P h7) hb ha hE]
    have h1 := v795985.w556301 (w.sys P h7) hW h7 hn hϖ hB w062960 hE
    have h2 : w085783 (w.sys P h7) n (v795985.w313887 r m k (w710799 g f)) E 0 =
        w883580.Cone.v896483 (w.sys P h7) n (v795985.w313887 r m k (w710799 g f)) E := by
      unfold w085783
      congr 1
      funext ω
      simp [w786356, w582252]
    rw [h2] at h1
    have h3 : ∑ α, w883580.Cone.v376252 P n (w601501 r m k n g i₀ kl w202795 α) (v795985.w313887 r m k (w710799 g f) α) =
        w183652 P n (v795985.w313887 r m k (w710799 g f)) (v795985.w313887 r m k (w710799 g f)) := by
      unfold w183652
      exact Finset.sum_congr rfl fun α _ => w201526 w044520 w539582 α
    rw [h3]
    linarith
  have key := v795985.w260613 (w.sys P h7) hW ha hb (fun i j μ _ => w346514 w044520 w539582 i j μ)
    (v795985.w845786 (w.sys P h7) hW h7 hn hϖ hB) hδ h he
  have hfin : (2 : ℝ) * 0 + 4 * δ * √(∑ α, w883580.Cone.v376252 P n (v795985.w313887 r m k (w710799 g f) α)
      (v795985.w313887 r m k (w710799 g f) α)) = 4 * δ * √(w183652 P n (v795985.w313887 r m k (w710799 g f)) (v795985.w313887 r m k (w710799 g f))) := by
    simp only [w183652, mul_zero, zero_add]
  rwa [hfin] at key

end w920300.v359527.w897836
