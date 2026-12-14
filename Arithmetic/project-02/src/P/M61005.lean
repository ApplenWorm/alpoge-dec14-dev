import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w826384 : w050196 := by
  intro cl hK hD hL k F _ _ _ hc X σ R e e' i hσ s hs
  have := hc.w734117
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hloc := (hK k F X).1
  have hz := R.w768506 cl.w477299
  have w333658 := R.w211839 cl.w477299
  set z := R.v901826
  have h0 := (X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 R hz).1
  obtain ⟨w573381, -⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs.2
  have hδ : ((X.D z)⁻¹ • X.D) z = 1 := by simp [h0]
  generalize (X.D z)⁻¹ • X.D = δ at w573381 hδ
  have up : ∀ n f, R.v494659 n f → R.v494659 n (σ f) := fun n f h => h.imp (fun h => by simp [h]) fun h => by rwa [hσ]
  have down : ∀ (j : ℕ) n f, R.v494659 n f → R.v494659 (n - j) (δ^[j] f) := fun j n f h => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := ((hD k F X R z hz).1 0 _ (w004236 δ)).1 0 (by norm_num)
        (Or.inr (by simp [hδ, R.v976526 cl.w633397])) _ _ ih
      exact R.w826404 (by push_cast; omega) this
  have hε : ∀ j : ℕ, R.v494659 j ((σ z - z) ^ j) := fun j => by
    induction j with
    | zero => exact Or.inr (by simp [R.v976526 cl.w633397])
    | succ j ih =>
      rw [pow_succ]
      exact R.w058150 cl.w633397 ih (R.w305260 cl.w633397 cl.w252861 (up _ _ (Or.inr hz.ge)) (Or.inr hz.ge))
  let π := Algebra.TensorProduct.productMap (AlgHom.id k F) σ
  let T : F ⊗[k] F →ₗ[k] F := π.toLinearMap -
    ∑ j ∈ Finset.range i, ((j.factorial : k)⁻¹) • LinearMap.mulRight k ((σ z - z) ^ j) ∘ₗ w656176 δ j
  have hT : ∀ s, T s = π s - ∑ j ∈ Finset.range i, algebraMap k F (j.factorial : k)⁻¹ * (w656176 δ j s * (σ z - z) ^ j) :=
    fun s => by simp [T, LinearMap.sum_apply, Algebra.smul_def]
  have w857782 : ∀ u f, T (u ⊗ₜ f) = u * T (1 ⊗ₜ f) := fun u f => by
    simp only [hT, w406714, π, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, mul_sub, Finset.mul_sum,
      one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have w857491 : ∀ m j : ℕ, δ^[j] (z ^ m) = m.descFactorial j * z ^ (m - j) := fun m j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ, Derivation.leibniz, Derivation.leibniz_pow, hδ]
      simp [Nat.sub_sub]
      ring
  have mono : ∀ m < i, T (1 ⊗ₜ (z ^ m)) = 0 := fun m hm => by
    have e1 : π (1 ⊗ₜ (z ^ m)) = (σ z - z + z) ^ m := by simp [π]
    rw [hT, e1, add_pow, sub_eq_zero, Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ i))
      fun j _ hj => by simp [Nat.choose_eq_zero_of_lt (by simpa using hj : m < j)]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (j.factorial : F) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [w406714, w857491, Nat.descFactorial_eq_factorial_mul_choose, map_inv₀, map_natCast]
    push_cast
    field_simp
  have taylor : ∀ d m : ℕ, m + d = i → ∀ f, R.v494659 m f → R.v494659 i (T (1 ⊗ₜ f)) := by
    intro d
    induction d with
    | zero =>
      rintro m rfl f hf
      rw [hT]
      refine R.w305260 cl.w633397 cl.w252861 (by simpa [π] using up _ _ hf) (R.w479887 cl.w252861 _ _ _ fun j _ => ?_)
      have := R.w058150 cl.w633397 (R.w133803 cl.w041664 (j.factorial : k)⁻¹)
        (R.w058150 cl.w633397 (down j _ _ hf) (hε j))
      rw [w406714, one_mul]
      exact R.w826404 (by simp) this
    | succ d ih =>
      intro m hm f hf
      have hp : R.v121985 (z ^ m) = m := by rw [R.v182947 cl.w633397 w333658, hz, mul_one]
      have h1 : R.v494659 0 (f * (z ^ m)⁻¹) := by
        simpa using R.w058150 cl.w633397 hf (Or.inr (by rw [R.w926864 cl.w633397 (pow_ne_zero _ w333658), hp]) :
          R.v494659 (-m) (z ^ m)⁻¹)
      have h2 := R.w058150 cl.w633397 (R.w424189 cl h1) (Or.inr hp.ge)
      rw [sub_mul, inv_mul_cancel_right₀ (pow_ne_zero _ w333658), ← Algebra.smul_def] at h2
      have := ih (m + 1) (by omega) _ (R.w826404 (by push_cast; omega) h2)
      rwa [tmul_sub, tmul_smul, map_sub, map_smul, mono m (by omega), smul_zero, sub_zero] at this
  have w438876 : ∀ n : ℤ, R.v494659 n (z ^ n) := fun n => Or.inr (by rw [R.w674486 cl.w633397 w333658, hz, mul_one])
  have h1 := w866021 (p := fun s => R.v494659 i (T s))
    (fun u hu q hq => by
      rw [w857782]
      simpa using R.w058150 cl.w633397 ((hloc _ _ _).1 hu) (taylor i 0 (by simp) q ((hloc _ _ _).1 hq)))
    (fun s s' h h' => by rw [map_add]; exact cl.w252861 k F R _ _ _ h h')
    (w580702 (W := v807956 R 0) (W' := v807956 R 0)
      (fun f hf => (hloc _ _ _).2 (by simpa using R.w058150 cl.w633397 (w438876 (-e)) ((hloc _ _ _).1 hf)))
      (fun f hf => (hloc _ _ _).2 (by simpa using R.w058150 cl.w633397 (w438876 (-e')) ((hloc _ _ _).1 hf))) hs.1 :
        (z ^ (-e)) ⊗ₜ[k] (z ^ (-e')) * s ∈ _)
  rw [hT, Finset.sum_eq_zero fun j hj => by rw [w069638.1 w573381 j (Finset.mem_range.1 hj), zero_mul, mul_zero],
    sub_zero] at h1
  have h2 := R.w058150 cl.w633397 (R.w058150 cl.w633397 (w438876 e) (up _ _ (w438876 e'))) h1
  have e2 : z ^ e * σ (z ^ e') = π ((z ^ e) ⊗ₜ (z ^ e')) := rfl
  rwa [e2, ← map_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← zpow_add₀ w333658, ← zpow_add₀ w333658,
    add_neg_cancel, add_neg_cancel, zpow_zero, ← Algebra.TensorProduct.one_def, one_mul] at h2

end w439130.w902588.v878938
