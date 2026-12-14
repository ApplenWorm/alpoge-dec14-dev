module
public import P.M53012

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R S : Type} [CommRing R] [CommRing S]

private theorem w150921 {ι : Type} (s : Finset ι) (e : ι → ℕ × ℕ) (A : ι → R) (i j : ℕ) :
    ((∑ q ∈ s, monomial (e q).2 (monomial (e q).1 (A q)) : R[X][Y]).coeff j).coeff i =
      ∑ q ∈ s, if e q = (i, j) then A q else 0 := by
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_monomial]
  by_cases h2 : (e q).2 = j
  · rw [ite_eq_left h2, coeff_monomial]
    by_cases h1 : (e q).1 = i
    · rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 h2)]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (by rw [h])]
  · rw [ite_eq_right h2, coeff_zero, ite_eq_right fun h => h2 (by rw [h])]

private def w965451 {d i j : ℕ} (h : i + j ≤ d) : v126896 d :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private theorem w062703 {d : ℕ} (A : v126896 d → R) (i j : ℕ) :
    ((w548488 A).coeff j).coeff i = if h : i + j ≤ d then A (w965451 h) else 0 := by
  have := w150921 Finset.univ (fun q : v126896 d => (q.1.1.val, q.1.2.val)) A i j
  rw [w548488, this]
  split_ifs with h
  · rw [Finset.sum_eq_single (w965451 h)]
    · simp [w965451]
    · intro q _ hq
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hq (Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
    · simp
  · refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro he
    simp only [Prod.mk.injEq] at he
    exact h (he.1 ▸ he.2 ▸ q.2)

theorem w738862 {d : ℕ} (A : v126896 d → R) : w984790 d (w548488 A) = A := by
  funext q
  rw [w984790, w062703, dite_eq_left q.2]
  rfl

theorem w316789 {d : ℕ} (A : v126896 d → R) {i j : ℕ} (h : d < i + j) :
    ((w548488 A).coeff j).coeff i = 0 := by
  rw [w062703, dite_eq_right (by omega)]

theorem w412945 {d : ℕ} {u : R[X][Y]} (hu : ∀ i j : ℕ, (u.coeff j).coeff i ≠ 0 → i + j ≤ d) :
    w548488 (w984790 d u) = u := by
  ext j i
  rw [w062703]
  split_ifs with h
  · rfl
  · by_contra w713276
    exact h (hu i j (Ne.symm w713276))

theorem w104757 (f : R →+* S) {d : ℕ} (A : v126896 d → R) :
    w548488 (fun q => f (A q)) = (w548488 A).map (mapRingHom f) := by
  simp only [w548488, Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom]

theorem w027930 {d : ℕ} (A : v126896 d → R) :
    w548488 A = ∑ q : v126896 d, A q • (monomial q.1.2.val (monomial q.1.1.val 1) : R[X][Y]) := by
  simp only [w548488, smul_monomial, smul_eq_mul, mul_one]

theorem w791738 (f : R →+* S) (d : ℕ) (u : R[X][Y]) (q : v126896 d) :
    w984790 d (u.map (mapRingHom f)) q = f (w984790 d u q) := by
  simp only [w984790, coeff_map, coe_mapRingHom]

private theorem w190299 {n : ℕ} (A : v126896 n → R) :
    (w548488 fun q => if q.1.2.val < n then A q else 0).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  ext i
  rw [w062703, coeff_zero]
  split_ifs with h h'
  · exact absurd h' (by simp [w965451]; omega)
  · rfl
  · rfl

theorem w896318 {n : ℕ} (A : v126896 n → R) : (w332808 A).Monic := by
  nontriviality R
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  exact w190299 A

theorem w424228 [Nontrivial R] {n : ℕ} (A : v126896 n → R) :
    (w332808 A).natDegree = n := by
  rw [w332808, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact w190299 A

theorem w264274 {n : ℕ} (A : v126896 n → R) {i j : ℕ} (h : n < i + j) :
    ((w332808 A).coeff j).coeff i = 0 := by
  rw [w332808, coeff_add, coeff_add, w316789 _ h, add_zero, coeff_X_pow]
  split_ifs with hj
  · rw [coeff_one, ite_eq_right (by omega)]
  · rw [coeff_zero]

theorem w004193 (f : R →+* S) {n : ℕ} (A : v126896 n → R) :
    w332808 (fun q => f (A q)) = (w332808 A).map (mapRingHom f) := by
  rw [w332808, w332808, Polynomial.map_add, Polynomial.map_pow, map_X, ← w104757]
  congr 2
  funext q
  split_ifs <;> simp

theorem w880701 {n : ℕ} {G : R[X][Y]} (hm : G.coeff n = 1)
    (hG : ∀ i j : ℕ, (G.coeff j).coeff i ≠ 0 → i + j ≤ n) : w332808 (w984790 n G) = G := by
  ext j i
  rw [w332808, coeff_add, coeff_add, w062703, coeff_X_pow]
  by_cases hj : j = n
  · subst hj
    rw [ite_eq_left rfl, hm]
    split_ifs with h h'
    · exact absurd h' (by simp [w965451])
    all_goals rw [add_zero]
  · rw [ite_eq_right hj, coeff_zero, zero_add]
    split_ifs with h h'
    · rfl
    · exact absurd (by simp only [w965451]; omega) h'
    · by_contra w713276
      exact h (hG i j (Ne.symm w713276))

theorem w693289.map {α : Type} [DecidableEq α] {d : ℕ} {L : α → v126896 d → R} {v : α → R[X][Y]}
    (h : w693289 L v) (f : R →+* S) : w693289 (fun a q => f (L a q)) fun a => (v a).map (mapRingHom f) := by
  intro a b
  simp only [w791738, ← map_mul, ← map_sum, h a b]
  split_ifs <;> simp

private theorem w345247 {α : Type} [Fintype α] {d : ℕ} (c : α → R) (v : α → R[X][Y])
    (q : v126896 d) : w984790 d (∑ a, c a • v a) q = ∑ a, c a * w984790 d (v a) q := by
  simp only [w984790, finsetSum_coeff, coeff_smul, smul_eq_mul]

theorem w693289.v500185 {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → v126896 d → R}
    {v : α → R[X][Y]} (h : w693289 L v) {c : α → R} (hc : ∑ a, c a • v a = 0) : c = 0 := by
  funext a
  have key : ∑ q, L a q * w984790 d (∑ b, c b • v b) q = c a := by
    simp only [w345247, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (L a _), ← Finset.mul_sum, h a, mul_ite, mul_one, mul_zero]
    simp
  rw [← key, hc]
  simp [w984790]

theorem w693289.w003902 {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → v126896 d → R}
    {G : R[X][Y]} (hG : G.Monic) {v : α → R[X][Y]} (h : w693289 L fun a => v a %ₘ G) {c : α → R}
    (hc : G ∣ ∑ a, c a • v a) : c = 0 := by
  refine h.v500185 ?_
  have w245098 : ∀ a, c a • v a %ₘ G = c a • (v a %ₘ G) := fun a => by
    rw [← algebraMap_smul R[X] (c a) (v a), smul_modByMonic, algebraMap_smul]
  rw [← (modByMonic_eq_zero_iff_dvd hG).2 hc, ← modByMonicHom_apply, map_sum]
  simp only [modByMonicHom_apply, w245098]

theorem w351353 {n : ℕ} {u : R[X][Y]} (hY : u.natDegree + 2 ≤ n)
    (hX : ∀ j, (u.coeff j).natDegree ≤ n) : ∃ c : Fin (n + 1) × Fin (n - 1) → R, u = ∑ a, c a • w460232 R n a := by
  refine ⟨fun a => (u.coeff a.2.val).coeff a.1.val, ?_⟩
  simp only [w460232, smul_monomial, smul_eq_mul, mul_one]
  ext j i
  rw [w150921 Finset.univ (fun a : Fin (n + 1) × Fin (n - 1) => (a.1.val, a.2.val))]
  by_cases h : i ≤ n ∧ j < n - 1
  · rw [Finset.sum_eq_single (⟨i, by omega⟩, ⟨j, h.2⟩)]
    · rw [ite_eq_left rfl]
    · intro a _ ha
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact ha (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
    · simp
  · rw [Finset.sum_eq_zero]
    · rcases not_and_or.1 h with hi | hj
      · exact coeff_eq_zero_of_natDegree_lt (by have := hX j; omega)
      · simp [coeff_eq_zero_of_natDegree_lt (show u.natDegree < j by omega)]
    · intro a _
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact h ⟨he.1 ▸ by omega, he.2 ▸ a.2.2⟩

end w439130.w250134
