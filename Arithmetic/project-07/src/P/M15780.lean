module
public import P.M78959

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial

private lemma w461212 {G : ℚ[X][X]} {r s : ℕ} (hrs : r ≤ s) (hG : w384671 G r) :
    w384671 G s :=
  fun i j h => hG i j (by omega)

private lemma w925058 {ι : Type*} {s : Finset ι} {f : ι → ℚ[X][X]} {r : ℕ}
    (hf : ∀ k ∈ s, w384671 (f k) r) : w384671 (∑ k ∈ s, f k) r := by
  intro i j h
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k hk => hf k hk i j h

private lemma w684184 {G H : ℚ[X][X]} {r : ℕ} (hG : w384671 G r) (hH : w384671 H r) :
    w384671 (G + H) r := by
  intro i j h
  rw [coeff_add, coeff_add, hG i j h, hH i j h, add_zero]

private lemma w470501 {G H : ℚ[X][X]} {r s : ℕ} (hG : w384671 G r) (hH : w384671 H s) :
    w384671 (G * H) (r + s) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun kl w794563 => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun w544947 hmn => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at w794563 hmn
  by_cases h1 : r < kl.1 + w544947.1
  · rw [hG _ _ h1, zero_mul]
  · rw [hH kl.2 w544947.2 (by omega), mul_zero]

private lemma w738238 (c : ℚ) : w384671 (C (C c)) 0 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_C]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma w157125 : w384671 (C X) 1 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_X]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma w672647 : w384671 (X : ℚ[X][X]) 1 := by
  intro i j h
  rw [coeff_X]
  split_ifs with hi
  · subst hi
    rw [coeff_one]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma w162117 {G : ℚ[X][X]} {r : ℕ} (hG : w384671 G r) (n : ℕ) :
    w384671 (G ^ n) (n * r) := by
  induction n with
  | zero => simpa using w738238 1
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using w470501 ih hG

private lemma w478407 (G : ℚ[X][X]) :
    G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, C (C ((G.coeff i).coeff j)) * (C X) ^ j * X ^ i := by
  calc G = ∑ i ∈ G.support, C (G.coeff i) * X ^ i := G.as_sum_support_C_mul_X_pow
    _ = _ := Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]

private def w930311 (a b : ℚ) : ℚ[X][X] →+* ℚ[X][X] :=
  (compRingHom (X + C (C b))).comp (mapRingHom (compRingHom (X + C a)))

private lemma w013464 (G : ℚ[X][X]) (a b : ℚ) : shift G a b = w930311 a b G := rfl

private lemma w166954 (a b c : ℚ) : w930311 a b (C (C c)) = C (C c) := by
  simp [w930311]

private lemma w921581 (a b : ℚ) : w930311 a b (C X) = C X + C (C a) := by
  simp [w930311]

private lemma w927924 (a b : ℚ) : w930311 a b X = X + C (C b) := by
  simp [w930311]

theorem w339635 : w418830 := by
  intro G a b r hG
  rw [w013464, w478407 G, map_sum]
  refine w925058 fun i _ => ?_
  rw [map_sum]
  refine w925058 fun j hj => ?_
  have hij : i + j ≤ r := by
    by_contra h
    exact (mem_support_iff.mp hj) (hG i j (by omega))
  rw [map_mul, map_mul, map_pow, map_pow, w166954, w921581, w927924]
  have hx : w384671 (C X + C (C a) : ℚ[X][X]) 1 :=
    w684184 w157125 (w461212 (by omega) (w738238 a))
  have hy : w384671 (X + C (C b) : ℚ[X][X]) 1 :=
    w684184 w672647 (w461212 (by omega) (w738238 b))
  refine w461212 ?_
    (w470501 (w470501 (w738238 _) (w162117 hx j))
      (w162117 hy i))
  omega

end w439130.w979832.w569116
