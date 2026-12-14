module
public import P.M70934
public import P.M32122
public import P.M56538

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace w979426

variable {S : w979426 F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {f : Fin m → K}

theorem w453483 (hE : S.w026892 E k n D)
    (w217862 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.v922057 E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.v922057 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) {s : K} (hs : s ∈ E)
    (h : ∀ c ∈ S.w931462 l, ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D,
      l.valuation F ((S.frame c).w475886 k f γ i s) ≤ 1) :
    ((n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1)) • s ∈ S.v142819 E k l := by
  set U : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with hU
  have hfE : ∀ a, f a ∈ E := fun a => w217862 ▸ Submodule.subset_span ⟨a, rfl⟩
  have w073194 : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
  have w290557 : l.valuation F (N₀ : F) ≤ 1 := by simpa using l.valuation_le_one (N₀ : 𝓞 F)
  have key : ∀ t : ℕ, r ^ (t + 1) • U • s ∈ S.v142819 E k l → r ^ t • U • s ∈ S.v142819 E k l := by
    intro t h1
    rw [show r ^ t • U • s = r⁻¹ • r ^ (t + 1) • U • s by
      rw [smul_smul r⁻¹, pow_succ', inv_mul_cancel_left₀ hr0]]
    obtain ⟨w400209, hint⟩ := v903242.1 h1
    obtain ⟨x, hx, hxs⟩ := w616344 w217862 hf hN h1
    refine v903242.2 ⟨E.smul_mem _ w400209, fun c hc => ?_⟩
    have hu := hint c hc
    rw [map_smul]
    refine Frame.w044594 hu hr0 hr.le (hE.degree_le c) fun j hj => ?_
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (hj.trans_le (hE.degree_le c))
    have hw : (S.frame c).v702672 D ((S.frame c).triv k s) := hE.isBounded c s hs
    have hg : ∀ a, (S.frame c).v702672 D ((S.frame c).triv k (f a)) := fun a => hE.isBounded c _ (hfE a)
    have e1 : (S.frame c).triv k (r ^ (t + 1) • U • s) = (r ^ (t + 1) * U) • (S.frame c).triv k s := by
      rw [map_smul, map_smul, smul_smul]
    have hX : (S.frame c).triv k (∑ a, x a • f a) = (N₀ : F) • (S.frame c).triv k (r ^ (t + 1) • U • s) := by
      rw [← hxs, map_smul]
    have w978978 : (S.frame c).v024771 ((S.frame c).triv k (∑ a, x a • f a)) := by
      rw [hX]; exact IsIntegral.smul _ (Frame.w205679 hu)
    have w462571 : (S.frame c).triv k (r ^ (t + 1) • U • s) ^ (j + 1) = (((N₀ : F) ^ j)⁻¹ * (r ^ (t + 1) * U)) •
        ((S.frame c).triv k s * (S.frame c).triv k (∑ a, x a • f a) ^ j) := by
      rw [hX, e1]
      simp only [_root_.smul_pow, mul_smul_comm, smul_smul, ← pow_succ']
      congr 1
      field_simp
      ring
    rw [w462571, Frame.w071165 (IsIntegral.mul hw.1 (IsIntegral.pow w978978 j)), smul_smul]
    intro i
    rw [Polynomial.coeff_smul, smul_eq_mul]
    have hfac : ((j + q + 1).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hc' : (((j + q + 1).factorial : F) * r ^ (j + q + 1))⁻¹ * (((N₀ : F) ^ j)⁻¹ * (r ^ (t + 1) * U)) =
        r ^ t * (N₀ : F) ^ q := by
      rw [hU, show j + q + 1 - 1 = j + q by omega]
      field_simp
      ring
    rw [hc', map_mul, map_mul, map_pow, map_pow]
    refine mul_le_one' (mul_le_one' (pow_le_one' hr.le _) (pow_le_one' w290557 _)) ?_
    obtain ⟨γ, hγ, w639332⟩ := Frame.w950231 (fun a => (hg a).1) hw.1 x j i
    rw [w639332]
    refine Valuation.map_sum_le _ fun τ _ => ?_
    rw [map_mul, map_prod]
    refine mul_le_one' (Finset.prod_le_one fun b _ => hx _) ?_
    by_cases hi : i ≤ (j + q + 1) * D
    · exact h c hc (γ τ) (by rw [hγ τ]; omega) i hi
    · rw [Frame.w186159 (n := j + q + 1) hg hw (by rw [hγ τ]; omega) (not_le.1 hi), map_zero]
      exact zero_le
  obtain ⟨t, ht⟩ := w908211 w217862 hf hr (E.smul_mem U hs)
  induction t with
  | zero => simpa using ht
  | succ t ih => exact ih (key t ht)

end w979426

end w439130.w250134
