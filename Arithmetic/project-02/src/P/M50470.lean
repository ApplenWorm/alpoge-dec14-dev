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

theorem w218649 {σ : Type} {r : ℕ} (φ ψ : (σ → ℤ) → σ → ℤ) : w812860 (r := r) (ψ ∘ φ) = w812860 ψ ∘ w812860 φ := by
  funext v l
  by_cases h : l.2 = ∅ <;> simp [w812860, h]

theorem w714780 {σ : Type} {r : ℕ} : w812860 (r := r) (id : (σ → ℤ) → σ → ℤ) = id := by
  funext v ⟨α, I⟩
  by_cases h : I = ∅ <;> simp [w812860, h]

section
variable (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

def w914027 (u : ℤ) (c : w036615 dep → ℕ) (v : w529675 K dep → ℤ) : w529675 K dep → ℤ
  | .inl x => if top K τ (G.w036615.v153197 x.1) ≤ c x.1 + x.2 then w318681 K dep τ u v (.inl x) else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep τ}

theorem w119026 (u : ℤ) : w914027 K dep τ u 0 = id := by
  funext v x
  cases x with
  | inl x => simp +contextual [w914027, w318681, not_lt.2]
  | inr x => rfl

theorem w339181 (u : ℤ) : w914027 K dep τ u (fun β => top K τ (G.w036615.v153197 β)) = w318681 K dep τ u := by
  funext v x
  cases x with
  | inl x => exact if_pos (Nat.le_add_right _ _)
  | inr x => rfl

variable [Fintype ι] (w727006 : w240415 K dep τ)
include w727006

theorem w443880 (u : ℤ) (c : w036615 dep → ℕ) (v : w529675 K dep → ℤ) (β : w036615 dep) {i : ℕ}
    (hT : i ≤ top K τ (G.w036615.v153197 β)) : w914027 K dep τ u c v (w473205 K dep τ β i) =
      if i ≤ c β then ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (w473205 K dep τ β k) else v (w473205 K dep τ β i) := by
  cases i with
  | zero => simp [w914027, w473205]
  | succ j =>
    obtain ⟨x, hx⟩ : ∃ x, w473205 K dep τ β (j + 1) = .inl x := ⟨_, rfl⟩
    obtain ⟨rfl, -, e⟩ := w727006.w146306 _ _ x hT hx
    simp only [hx, w914027, w318681, ← e, Nat.add_le_add_iff_right, Nat.add_sub_cancel,
      show (x.2 : ℕ) < j + 1 + x.2 by omega, ↓reduceIte]

theorem w964251 [DecidableEq ι] (u : ℤ) (c : w036615 dep → ℕ) (β : w036615 dep)
    (hc : c β + 1 ≤ top K τ (G.w036615.v153197 β)) : w914027 K dep τ u (c + Pi.single β 1) =
      w137006 (w473205 K dep τ β (c β + 1)) (w473205 K dep τ β (c β)) u ∘ w914027 K dep τ u c := by
  funext v x
  simp only [Function.comp_apply, w137006]
  by_cases hx : x = w473205 K dep τ β (c β + 1)
  · subst hx
    rw [Function.update_self, w443880 w727006 u c v β hc, w443880 w727006 u _ v β hc,
      w443880 w727006 u c v β (by omega), if_pos (by simp), if_neg (by omega), if_pos le_rfl,
      Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      refine if_congr ?_ rfl rfl
      by_cases hb : x.1 = β
      · subst hb
        have w713276 : top K τ (G.w036615.v153197 x.1) ≠ c x.1 + 1 + x.2 := fun he => hx (by
          rw [← w727006.w077677 x (by omega), he, Nat.add_sub_cancel])
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hb]

end

theorem w269637 [Fintype ι] [DecidableEq ι] (w689962 : w056097) {K : v479324 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (w727006 : w240415 K dep τ) {q : Nat.Primes}
    (Z : w529675 K dep × K.C → v936915) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (w512847 : ∀ α, Loc (Z α))
    (w424931 : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ top K τ (G.w036615.v153197 β) →
      w737117 Z pt (w812860 (w137006 (w473205 K dep τ β (i + 1)) (w473205 K dep τ β i) u)) p δ) :
    ∀ (N : ℕ) (c : w036615 dep → ℕ), (∀ β, c β ≤ top K τ (G.w036615.v153197 β)) → ∑ β, c β = N →
      w737117 Z pt (w812860 (w914027 K dep τ u c)) (N * p) (N * δ) := by
  obtain ⟨w759487, -, hcomp, -⟩ := w689962 Z pt w512847
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [w119026, w714780] using w759487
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
    have w007298 : ∀ β', c₀ β' ≤ top K τ (G.w036615.v153197 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have w736880 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ top K τ (G.w036615.v153197 β) := w736880 ▸ hle β
    have w495259 := hcomp _ _ _ _ _ _ (ih c₀ w007298 w435530) (w424931 β (c₀ β) htop)
    rw [← w218649, ← w964251 w727006 u c₀ β htop, ← hsplit] at w495259
    convert w495259 using 1 <;> push_cast <;> ring

end w033646

open w033646 in
theorem w341749 : w966727 := by
  intro w267844 w689962 A n ι _ _ K dep τ w700263 w353262 q Z pt u p δ w512847 hp hδ w424931
  have w727006 := w267844 K dep τ w700263 w353262
  obtain ⟨-, hmono, -, -⟩ := w689962 Z pt w512847
  have hN : ∑ β : w036615 dep, top K τ (G.w036615.v153197 β) ≤ K.Q ^ 15 :=
    calc ∑ β : w036615 dep, top K τ (G.w036615.v153197 β) ≤ ∑ _β : w036615 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (w727006.top_mem _).2.2.1
      _ = Fintype.card (w001217 K dep) := by simp [w001217, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := w727006.card.2.1
  have hN' : ((∑ β : w036615 dep, top K τ (G.w036615.v153197 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have w495259 := w269637 w689962 w727006 Z pt u w512847 (fun β i hi => w424931 β i hi) _
    (fun β => top K τ (G.w036615.v153197 β)) (fun _ => le_rfl) rfl
  rw [w339181] at w495259
  exact hmono _ _ _ _ _ w495259 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end w439130.w906888.w682013.v992012
