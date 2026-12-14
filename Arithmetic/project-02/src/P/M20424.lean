module
public import P.M33429
public import P.M61376
import P.M19194
import P.M70993

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace v963597
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} (Z : v963597 k r)

private theorem w969213 (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    w439130.w408040.v732650 ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.w924029, fun i => ⟨hρ i, ?_⟩⟩
  rw [← w936188, hρ i, map_zero]

private theorem w402341 {deg : ι → ℕ} (w795580 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) : w439130.w408040.v732650 ρ Z.ξ Z.ξ := by
  refine ⟨Z.w924029, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (w795580 i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

private theorem w181630 (δ : Derivation ℚ Z.K Z.K) (h : ∀ l, δ (Z.ξ l) = 0) : δ = 0 :=
  w444180 Z.ξ Z.adjoin δ h

private theorem w378317 {deg : ι → ℕ} (w795580 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : w352902 ρ) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (a : Fin ω.g) {b : Fin (r + 1)}
    (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.v489398 ω a δ = ∑ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.w969213 hρ δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.w611696 Z.K Z.ξ Z.ξ (Z.w402341 w795580 hρ)).mpr ⟨1, by simp⟩ a b
  have w220495 : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun l _ => w220495 l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end v963597

theorem w655028 : w573820 := by
  intro k _ _ r ι ρ deg w795580 ω Z hρ
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb
    have hmem : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M ∈ Z.w667821 b := by
      intro l
      have h : aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M =
          aeval (fun l => Z.ξ l / Z.ξ b) (ω.c a b l) := by
        rw [div_eq_iff (pow_ne_zero _ hb), mul_comm,
          ← (ω.homogeneous a b l).v526583]
        rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
      rw [h, v963597.w667821, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hu : ∀ l, Z.ξ l / Z.ξ b ∈ Z.w667821 b := fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    have h : (fun i => Z.v489398 ω a (Z.D i)) =
        ∑ l, (⟨_, hmem l⟩ : Z.w667821 b) • Z.w466165 (Z.ξ l / Z.ξ b) := by
      funext i
      rw [Z.w378317 w795580 ω hρ a hb]
      simp [v963597.w466165, Finset.sum_apply, Subalgebra.smul_def]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hu l, rfl⟩)
  · by_contra w713276
    obtain ⟨f, w029106, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr w713276)
    set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ w, f w = ∑ i, v i * w i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
      intro u
      simp
    have w365541 : ∀ a, Z.v489398 ω a (∑ i, v i • Z.D i) = 0 := by
      intro a
      have h : Z.v489398 ω a (∑ i, v i • Z.D i) = f (fun i => Z.v489398 ω a (Z.D i)) := by
        rw [hf]
        simp only [v963597.v489398, hδ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h]
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
    have hT := Z.w969213 hρ (∑ i, v i • Z.D i)
    have w264725 : ∀ a b, ∑ l, aeval Z.ξ (ω.c a b l) * (∑ i, v i • Z.D i) (Z.ξ l) = 0 := by
      intro a b
      have hg := ω.glue Z.K Z.ξ _ hT a b Z.o
      rw [Z.one, one_pow, one_mul] at hg
      rw [hg]
      exact mul_eq_zero_of_right _ (w365541 a)
    obtain ⟨t, ht⟩ := (ω.w611696 Z.K Z.ξ _ hT).mp w264725
    have w846707 : t = 0 := by
      have h := congrFun ht Z.o
      simp only [Z.one, Derivation.map_one_eq_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h
      exact h.symm
    have w522544 : ∑ i, v i • Z.D i = 0 :=
      Z.w181630 _ fun l => by simpa [w846707] using congrFun ht l
    have w961853 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v w522544
    exact w029106 (LinearMap.ext fun w => by simp [hf, w961853])
  · intro w005232 a δ δ'
    have hc := w005232 Z.K Z.ξ (fun l => δ (Z.ξ l)) (fun l => δ' (Z.ξ l)) (Z.w969213 hρ δ)
      (Z.w969213 hρ δ') a Z.o Z.one (by simp [Z.one]) (by simp [Z.one])
    rw [Finset.sum_comm] at hc
    have w788733 : ∀ l, δ' (Z.ξ l) * ∑ j, δ (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) -
        δ (Z.ξ l) * ∑ j, δ' (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) =
        ∑ j, aeval Z.ξ (pderiv j (ω.c a Z.o l)) *
          (δ (Z.ξ j) * δ' (Z.ξ l) - δ (Z.ξ l) * δ' (Z.ξ j)) := by
      intro l
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← sub_eq_zero, ← hc]
    simp only [v963597.v489398, map_sum, Derivation.leibniz, smul_eq_mul, w936188,
      Derivation.commutator_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination w788733 l

end w387988.w607049
