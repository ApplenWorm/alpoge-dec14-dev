module

public import P.M67033
public import P.M85005
public import P.M47837

@[expose] public section

noncomputable section

namespace w920300.w403676.w364719

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

theorem w385700 {K : Type} [Field K] (c : K) (e : ℕ) (i j : Fin e) :
    w741098 !![1, -c; 0, 1] e i j = ((Polynomial.X - Polynomial.C c) ^ (j : ℕ)).coeff i := by
  have h0 : w881701 !![1, -c; 0, 1] 0 = Polynomial.X - Polynomial.C c := by
    simp [w881701, sub_eq_add_neg]
  have h1 : w881701 !![1, -c; 0, 1] 1 = 1 := by
    simp [w881701]
  simp only [w741098, h0, h1, one_pow, mul_one]

theorem w792710 {K : Type} [Field K] (c : K) (n i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((Polynomial.X - Polynomial.C c) ^ j).coeff i * ((n.choose j : K) * c ^ (n - j)) =
      if i = n then 1 else 0 := by
  have w427748 : (Polynomial.X : K[X]) ^ n = ∑ j ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C c) ^ j * Polynomial.C ((n.choose j : K) * c ^ (n - j)) := by
    have hX : (Polynomial.X : K[X]) = (Polynomial.X - Polynomial.C c) + Polynomial.C c := by ring
    conv_lhs => rw [hX]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, C_pow, map_natCast]
    ring
  have h := congrArg (fun p : K[X] => p.coeff i) w427748
  simp only [coeff_X_pow, finset_sum_coeff, coeff_mul_C] at h
  exact h.symm

theorem w031946 {K : Type} [Field K] (c : ℤ) (e : ℕ) :
    w741098 !![1, -(c : K); 0, 1] e * w837720 K (w785500 c e e) = 1 := by
  ext i n
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [w385700, w837720, Matrix.map_apply, w785500, Matrix.of_apply]
  push_cast
  let g : ℕ → K := fun j =>
    ((Polynomial.X - Polynomial.C (c : K)) ^ j).coeff (i : ℕ) * (((n : ℕ).choose j : K) * (c : K) ^ ((n : ℕ) - j))
  have hsum : ∑ j : Fin e, g j = ∑ j ∈ Finset.range (n + 1), g j := by
    rw [(Finset.sum_range g).symm]
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
    · simp only [Finset.mem_range] at hj ⊢
      omega
    · simp only [Finset.mem_range, not_lt] at hj
      simp only [g]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  refine (hsum.trans (w792710 (c : K) (n : ℕ) (i : ℕ))).trans ?_
  simp [Fin.ext_iff]

theorem w036033 {K : Type} [Field K] (c : ℤ) (b e : ℕ) :
    w837720 K (w785500 c b e) = w194193 !![1, -(c : K); 0, 1] b e := by
  have hinv : (w741098 !![1, -(c : K); 0, 1] e)⁻¹ = w837720 K (w785500 c e e) :=
    Matrix.inv_eq_right_inv (w031946 c e)
  rw [w194193, hinv]
  ext j n
  rw [Matrix.mul_apply]
  simp only [trunc, w837720, Matrix.map_apply, w785500, Matrix.of_apply]
  by_cases hj : (j : ℕ) < e
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have : (j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  · have hc : (n : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz : ∀ k : Fin e, (if (j : ℕ) = k then (1 : K) else 0) = 0 := fun k => by
      have : (j : ℕ) ≠ k := by omega
      simp [this]
    simp [hz, hc]

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w287296 (ℓ : Nat.Primes) {𝔟 : w657597 A.M} (w028456 : 𝔟.w015542) (b : ℕ) (m : Fin k) :
    Filter.Tendsto (fun e => (A.pl ℓ).T.v857391 (w817146 F ℓ 𝔟 b e m)) Filter.atTop
      (nhds (b * 𝔟.v857391 - w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b)) := by
  have hkv : w883580.w392221 ℓ (F.node m : ZMod ℓ) = ((F.node m : ℤ) : w637941 ℓ) := by
    rw [w883580.w392221, ZMod.natCast_val, ZMod.cast_intCast]
    exact dvd_refl _
  have w573381 : w004295 (w883580.w155892 ℓ (F.node m : ZMod ℓ)) = !![1, -((F.node m : ℤ) : w637941 ℓ); 0, 1] := by
    simp only [w004295, w883580.w155892, OnePoint.elim_some, hkv]
  have hrk : ∀ e, w322504.w553964 (M := (A.res ℓ).M) ((w883580.w682873 ℓ 𝔟 e).map
      (w194193 (w004295 (w883580.w155892 ℓ (F.node m : ZMod ℓ))) b e)) = (A.pl ℓ).T.v857391 (w817146 F ℓ 𝔟 b e m) := by
    intro e
    rw [w817146, ← w883580.w405581 ℓ (w785500 (F.node m) b e) (𝔟.b e), w573381, w036033]
    rfl
  have hlim : (b : ℝ) * 𝔟.v857391 - w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b =
      w322504.w553964 (w883580.w331390 ℓ 𝔟 (F.node m : ZMod ℓ) b) := by
    unfold w883580.v121985
    ring
  rw [hlim]
  exact (w883580.w470873 ℓ 𝔟 (F.node m : ZMod ℓ) b).congr hrk

end w920300.w403676.w364719
