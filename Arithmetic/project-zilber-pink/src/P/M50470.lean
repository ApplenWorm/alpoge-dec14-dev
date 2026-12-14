import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (v936915)
open w439130.G (w036615 w536022)

namespace w033646

variable {A : v166225} {n : ℕ} {ι : Type}

theorem w890824 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    w038678 (C := C) (ψ ∘ φ) = w038678 ψ ∘ w038678 φ := rfl

theorem w853442 {σ C : Type} : w038678 (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : v479324 A n) (dep : ι → ℕ)

def w914027 (u : ℤ) (c : w036615 dep → ℕ) (v : w529675 K dep → ℤ) : w529675 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (w473205 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem w119026 (u : ℤ) : w914027 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [w914027]
  | inr x => rfl

theorem w982917 (τ : ι → ℝ≥0) (u : ℤ) :
    w914027 K dep u (fun β => v153280 K τ (G.w036615.v153197 β)) = w318681 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem w945210 (β : w036615 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    w473205 K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem w443880 (u : ℤ) (c : w036615 dep → ℕ) (v : w529675 K dep → ℤ)
    (β : w036615 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    w914027 K dep u c v (w473205 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (w473205 K dep β k) := by
  cases i with
  | zero => simp [w914027, w473205]
  | succ j =>
    rw [w945210 β (by omega)]
    simp only [w914027]
    simp only [hi, ↓reduceIte]

theorem w964251 [DecidableEq ι] (u : ℤ) (c : w036615 dep → ℕ) (β : w036615 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    w914027 K dep u (c + Pi.single β 1) =
      w137006 (w473205 K dep β (c β + 1)) (w473205 K dep β (c β)) u ∘ w914027 K dep u c := by
  funext v x
  have hr := w945210 (K := K) β hc
  simp only [Function.comp_apply, w137006]
  by_cases hx : x = w473205 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, w443880 u c v β le_rfl hc.le, hr]
    simp only [w914027, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have w500537 : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : w036615 dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have w713276 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [w914027]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, w500537.mpr h1, ↓reduceIte]
      · have h2 := mt w500537.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem w269637 [Fintype ι] [DecidableEq ι] (w689962 : w056097) {K : v479324 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (w727006 : w240415 K dep τ) {q : Nat.Primes}
    (Z : w529675 K dep × K.C → v936915) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (w512847 : ∀ α, Loc (Z α))
    (w424931 : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ v153280 K τ (G.w036615.v153197 β) →
      w737117 Z pt (w038678 (w137006 (w473205 K dep β (i + 1)) (w473205 K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : w036615 dep → ℕ), (∀ β, c β ≤ v153280 K τ (G.w036615.v153197 β)) → ∑ β, c β = N →
      w737117 Z pt (w038678 (w914027 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨w759487, -, hcomp, -⟩ := w689962 Z pt w512847
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [w119026, w853442] using w759487
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra w264725
      push Not at w264725
      simp [w264725] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have w435530 : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have w007298 : ∀ β', c₀ β' ≤ v153280 K τ (G.w036615.v153197 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have w736880 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ v153280 K τ (G.w036615.v153197 β) := w736880 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (w727006.w825512 (G.w036615.v153197 β)).2.1
      omega
    have w495259 := hcomp _ _ _ _ _ _ (ih c₀ w007298 w435530) (w424931 β (c₀ β) htop)
    rw [← w890824, ← w964251 u c₀ β hQ, ← hsplit] at w495259
    convert w495259 using 1 <;> push_cast <;> ring

end w033646

open w033646 in
theorem w341749 : w966727 := by
  intro w267844 w689962 A n ι _ _ K dep τ w700263 w353262 q Z pt u p δ w512847 hp hδ w424931
  have w727006 := w267844 K dep τ w700263 w353262
  obtain ⟨-, hmono, -, -⟩ := w689962 Z pt w512847
  have hN : ∑ β : w036615 dep, v153280 K τ (G.w036615.v153197 β) ≤ K.Q ^ 15 :=
    calc ∑ β : w036615 dep, v153280 K τ (G.w036615.v153197 β) ≤ ∑ _β : w036615 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (w727006.w825512 _).2.1
      _ = Fintype.card (w001217 K dep) := by simp [w001217, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := w727006.card.2.1
  have hN' : ((∑ β : w036615 dep, v153280 K τ (G.w036615.v153197 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have w495259 := w269637 w689962 w727006 Z pt u w512847 (fun β i hi => w424931 β i hi) _
    (fun β => v153280 K τ (G.w036615.v153197 β)) (fun _ => le_rfl) rfl
  rw [w982917] at w495259
  exact hmono _ _ _ _ _ w495259 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end w439130.w906888.w682013.v992012
