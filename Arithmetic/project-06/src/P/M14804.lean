import P.M47801

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w183838 w562748 v931748 w904492 w049056 w067364 v356603)

namespace w838271

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w919870 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : v174850 (fun _ : w056039 ι Unit s => n))
    (h : v957260 p (w183838 n k τ) a ≤ E) : w439130.E.w735106.w544844 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : w056039 ι Unit s, w183838 n k τ t = (w562748 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [w183838, w562748]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (w439130.E.w735106.w544844 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * v957260 p (w183838 (m + 1) k τ) a := by
    simp only [w439130.E.w735106.w544844, v957260, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, w269440]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (w439130.E.w735106.w544844 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : w439130.E.w735106.w544844 p (m + 1) k τ a ≤ p ^ m * E)

theorem w986761 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n))
    (hF : ∀ a ∈ F.support, w439130.E.w735106.w544844 p n k τ a ≤ N) :
    w904492 p (w080701.w702044 p) n k hn τ N F ∈ w067364 p (w080701.w702044 p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show w439130.E.w735106.w544844 p n k τ _ = N
  have h1 : w439130.E.w735106.w544844 p n k τ (Finsupp.single (v356603 (ι := ι) (φ := Unit) (s := s) n hn) (N - w439130.E.w735106.w544844 p n k τ a)) =
      N - w439130.E.w735106.w544844 p n k τ a := by
    show Finsupp.weight (fun v : v973332 (fun _ : w056039 ι Unit s => n) => w562748 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show w439130.E.w735106.w544844 p n k τ (a + _) = w439130.E.w735106.w544844 p n k τ a + w439130.E.w735106.w544844 p n k τ _ from map_add _ _ _, h1]
  omega

end w838271

open w838271 in
theorem w381873 : w838271 := by
  intro _ _ w335322 w606282 w312687 ι s n k hn τ p _ E P hP m z' w917482 w579418
  set c : w080701.w702044 p := (z' w568198).coeff 0 with w839225
  have w171211 : m.coeff 0 * c = 1 := by
    rw [w839225, ← WittVector.mul_coeff_zero, w917482, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at w171211
    exact zero_ne_one w171211
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : w056039 ι Unit s → v608917 p := fun l => WittVector.teichmuller p (c⁻¹ ^ w562748 n k τ l) * z' l with hx
  have hxt : (x w568198).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show w562748 n k τ (w568198 : w056039 ι Unit s) = 1 from rfl, pow_one, ← w839225, inv_mul_cancel₀ hc]
  have hW := w986761 (k := k) hn τ (p ^ (n - 1) * E)
    (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P)
    fun a ha => w919870 hn τ E a (((Finsupp.mem_supported (w080701.w702044 p) _).mp hP) ha)
  have h1 := w335322 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (w080701.w702044 p) _ z' (w904492 p (w080701.w702044 p) n k hn τ (p ^ (n - 1) * E)
      (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P)) = 0 := w579418
  rw [h0, mul_zero] at h1
  have h2 : ev (w080701.w702044 p) _ x (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P) = 0 := by
    rw [← w606282 ι s n k hn τ p E _ x hxt]
    exact h1
  have w573381 : (WittVector.teichmuller p c * m) * x w568198 = 1 := by
    simp only [hx]
    rw [show w562748 n k τ (w568198 : w056039 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' w568198) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' w568198) by ring, hcc, w917482, one_mul]
  rw [w312687 ι s n k τ p P x _ hn hxt w573381] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (w080701.w702044 p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show w562748 n k τ (Sum.inl l : w056039 ι Unit s) = w927159 n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ w927159 n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ w927159 n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ w927159 n k τ l *
        (m ^ w927159 n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end w439130.w906888.w735106
