import P.M40554
import P.M04901

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448.w591097
open w357961 w357961.w560388.w846893 MvPolynomial

namespace v622112
open w357961.w560388.w846893.w600693

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : w548559.w560912 S} {m : ℕ} {σ : Type}

theorem w904668 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, w548559.w265716 Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : w548559.w265716 Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine w548559.w265716.v078602 fun a ha => ?_
  have w728137 : ∀ s : Finset σ, w548559.w265716 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w548559.w265716.v122109
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).v712382 (by push_cast; ring)
  have hc : w548559.w265716 Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (w728137 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem w332484 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : v174850 dep) :
    Finsupp.weight (fun v => (w544844 p n T v : ℤ)) a = (Finsupp.weight (w544844 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end v622112

open v622112 w600693 in
theorem w678856 : w925301 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn w943557 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (w100584 p (fun _ : Fin d => n) K n Finset.univ).F := w548559.w957124 _
  have h : ev K dep (w292134 p n K dep Ξ) R ∈
      (w100584 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine w566167 _ hm (fun c => w548559.w789809 _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine w392503 (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (w317477 p (fun _ : Fin d => n) K) (Ξ l)) l
        (w904668 hm (fun c => w548559.w789809 _ c) zero_le_one (fun i => ?_) (w943557 l)) (le_refl j)
      simpa using w278581 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, w657401 hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w606670.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine w606670.2 fun a ha => ?_
  have h1 := w548559.w731466.1 h a ha
  rw [w332484, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, w096449] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end w439130.w906888.v285448.w591097
