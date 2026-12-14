module
public import P.M39924
public import P.M45236
import all P.M58271

@[expose] public section

namespace w387988.v622112

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p}
  {m : w892617 p → Fin r → Fin r → w012249 p} {R : w892617 p → ℍ → ℍ → ℂ}

theorem w091115 (H : w778826 t N₀ m₀ c F) (ht : t ≠ 0) {ψ ψ' : w892617 p} (hψ : ψ.det = t)
    (hψ' : ψ'.det = t) (k : ℤ) : c ψ' k 0 = c ψ k 0 := by
  have hu : IsUnit ψ.det := (hψ ▸ ht).isUnit
  have hg : (ψ' * ψ⁻¹).det = 1 := by
    rw [det_mul, hψ', ← hψ, mul_comm, det_nonsing_inv_mul_det _ hu]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 ⟨ψ' * ψ⁻¹, hg⟩ 1 k 0
  simpa [Matrix.mul_assoc, nonsing_inv_mul _ hu] using h

theorem w277489 (hF : w286646) (w513829 : w871048) (hO : w828645) (hS : w579688)
    (H : w778826 t N₀ m₀ c F) (ht : t ≠ 0) (h : w699184 c m₀ N₀ t A r b β n m R) :
    w775361 t R := by
  intro ψ ψ' τ₁ τ₂ hψ hψ' hX
  obtain ⟨s, hs, hsum⟩ := w586201 w513829 hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have w728137 := w191909 (Finset.univ.filter fun ψ : w892617 p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.w112805 (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq w513829 H ht τ₁] at w728137
  rw [w179029 hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at w728137
  have hle := fun (φ : w892617 p) (hφ : φ.det = t) =>
    w271622 _ _ (fun ψ => (24 * ∑ X ∈ s, w335448 c ψ X).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφ⟩)
      (fun ψ' hψ' => h.w491430 hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs) w728137.ge
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle ψ' hψ'), (hle ψ hψ).trans
    (le_trans ?_ (h.w491430 hF H hψ' τ₁ τ₂ s hs))⟩
  refine Nat.cast_le.2 (Int.toNat_le_toNat (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun X hXs => ?_) (by norm_num)))
  by_cases hM : w472901 ψ X
  · unfold w335448
    rw [hX X (hs X hXs).1 hM, w091115 H ht hψ hψ']
  · rw [(w321745 H hψ (hs X hXs).1.1).2 hM]
    exact (w321745 H hψ' (hs X hXs).1.1).1

theorem w108923 (hE : w914032) (hF : w286646) (w513829 : w871048) (hO : w828645)
    (hSt : w579688) (hI : w158472) (hL : w418246) (hH : w794603)
    (hD : w682677) (hS : w303052) : w600639 := by
  intro p _ t hp ht
  obtain ⟨N₀, m₀, c, F, H⟩ := hE p t hp ht
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.w934492 hF hp ht
  exact ⟨N₀ / 50, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      w201653 := h.w201653
      level := h.level
      tensor := h.tensor
      twist := h.twist
      w635701 := h.w635701
      w013419 := h.w013419
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.v915263 hF w513829 hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size w513829 hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ },
    w277489 hF w513829 hO hSt H ht h⟩

end w387988.v622112
