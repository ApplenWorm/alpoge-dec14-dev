import P.M04125

noncomputable section
namespace w439130.w660845.w118774
open Polynomial

variable {R : Type} [CommRing R]

def w487488 (G : MvPolynomial (Fin 2) R) (N : ℕ) : R[X] :=
  ∑ d ∈ G.support, if d 0 + d 1 = N then monomial (d 0) (G.coeff d) else 0

def v957874 (a c : R) : R[X][X] := C (C a * X) + C (C c) * X

def v440542 (a c : R) (p : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range p, v957874 a c ^ i * (C (C c) * X) ^ (p - 1 - i)

def term (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (d : Fin 2 →₀ ℕ) : R[X][X] :=
  if d 0 + d 1 < N then C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1)))) * v957874 a c ^ d 0 * X ^ d 1
  else C (C (G.coeff d) * X) * v440542 a c (d 0) * X ^ d 1

def w381272 (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) : R[X][X] :=
  X ^ N + ∑ d ∈ G.support, term G N a c d

theorem w327060 (a c : R) (p : ℕ) : v440542 a c p * C (C a * X) + (C (C c) * X) ^ p = v957874 a c ^ p :=
  geom_sum₂_mul_add _ _ p

theorem w198534 {G : MvPolynomial (Fin 2) R} {N : ℕ} (hG : G.totalDegree ≤ N) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) : d 0 + d 1 ≤ N := by
  have h := (MvPolynomial.le_totalDegree hd).trans hG
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

def w335756 (A : R[X][X]) (e : ℕ) : Prop := ∀ j, (A.coeff j).natDegree ≤ e - j ∧ (e < j → A.coeff j = 0)

theorem w335756.v764731 {A : R[X][X]} {e : ℕ} (h : w335756 A e) : w052118 A e := fun j hj ↦ by
  have h1 := (h j).1
  have h2 : j ≤ e := by
    by_contra h'
    exact hj ((h j).2 (by omega))
  omega

theorem w335756.mono {A : R[X][X]} {e f : ℕ} (h : w335756 A e) (he : e ≤ f) : w335756 A f := fun j ↦
  ⟨(h j).1.trans (by omega), fun hj ↦ (h j).2 (by omega)⟩

theorem w587232 (e : ℕ) : w335756 (0 : R[X][X]) e := fun j ↦ by simp

theorem w335756.add {A B : R[X][X]} {e : ℕ} (ha : w335756 A e) (hb : w335756 B e) : w335756 (A + B) e := fun j ↦ by
  rw [coeff_add]
  exact ⟨(natDegree_add_le _ _).trans (max_le (ha j).1 (hb j).1),
    fun hj ↦ by rw [(ha j).2 hj, (hb j).2 hj, add_zero]⟩

theorem w335756.mul {A B : R[X][X]} {e f : ℕ} (ha : w335756 A e) (hb : w335756 B f) : w335756 (A * B) (e + f) := fun j ↦ by
  rw [coeff_mul]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · by_cases h2 : x.2 ≤ f
      · have h3 := (ha x.1).1
        have h4 := (hb x.2).1
        exact natDegree_mul_le.trans (by omega)
      · rw [(hb x.2).2 (by omega), mul_zero, natDegree_zero]
        exact Nat.zero_le _
    · rw [(ha x.1).2 (by omega), zero_mul, natDegree_zero]
      exact Nat.zero_le _
  · intro hj
    refine Finset.sum_eq_zero (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · rw [(hb x.2).2 (by omega), mul_zero]
    · rw [(ha x.1).2 (by omega), zero_mul]

theorem w426371 (p : R[X]) {e : ℕ} (hp : p.natDegree ≤ e) : w335756 (C p) e := fun j ↦ by
  rw [coeff_C]
  split_ifs with h
  · subst h
    exact ⟨by simpa using hp, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem w529364 : w335756 (X : R[X][X]) 1 := fun j ↦ by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simp
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem w335756.pow {A : R[X][X]} {e : ℕ} (ha : w335756 A e) (n : ℕ) : w335756 (A ^ n) (n * e) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1]
    exact w426371 _ (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul ha

theorem w335756.v078602 {ι : Type*} {e : ℕ} (s : Finset ι) (F : ι → R[X][X]) (h : ∀ i ∈ s, w335756 (F i) e) :
    w335756 (∑ i ∈ s, F i) e :=
  Finset.sum_induction F (fun A ↦ w335756 A e) (fun _ _ ha hb ↦ ha.add hb) (w587232 e) h

theorem w960918 (a : R[X]) : (C a * X : R[X][X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem w473860 (c : R) : w335756 (C (C c) * X : R[X][X]) 1 := by
  have h := (w426371 (C c) (e := 0) (natDegree_C c).le).mul w529364
  rwa [zero_add] at h

theorem w311110 (a c : R) : w335756 (v957874 a c) 1 :=
  (w426371 _ ((natDegree_C_mul_le a X).trans natDegree_X_le)).add (w473860 c)

theorem w050517 (a c : R) (p : ℕ) : w335756 (v440542 a c p) (p - 1) :=
  w335756.v078602 _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    exact (((w311110 a c).pow i).mul ((w473860 c).pow (p - 1 - i))).mono (by omega)

theorem w832246 (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hG : G.totalDegree ≤ N) :
    w052118 (w381272 G N a c) N := by
  refine w335756.v764731 (w335756.add ?_ (w335756.v078602 _ _ fun d hd ↦ ?_))
  · have h := (w529364 (R := R)).pow N
    rwa [mul_one] at h
  · have hs := w198534 hG hd
    unfold term
    split_ifs with h
    · exact (((w426371 _ (natDegree_C _).le).mul ((w311110 a c).pow _)).mul (w529364.pow _)).mono (by omega)
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rw [h0, show v440542 a c 0 = 0 by simp [v440542], mul_zero, zero_mul]
        exact w587232 N
      · exact (((w426371 _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).mul (w050517 a c _)).mul
          (w529364.pow _)).mono (by omega)

theorem w949625 (a c : R) : (v957874 a c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) (w960918 _))

theorem w787438 (a c : R) (p : ℕ) : (v440542 a c p).natDegree ≤ p - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have h1 := natDegree_pow_le_of_le i (w949625 a c)
    have h2 := natDegree_pow_le_of_le (p - 1 - i) (w960918 (C c))
    exact natDegree_mul_le.trans (by omega)

theorem w173390 [Nontrivial R] (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) :
    (w381272 G N a c).Monic ∧ (w381272 G N a c).natDegree = N := by
  have htail : (∑ d ∈ G.support, term G N a c d).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun d hd ↦ by
      have hs := w198534 hG hd
      unfold term
      split_ifs with h
      · have h1 := natDegree_pow_le_of_le (d 0) (w949625 a c)
        have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
        have h3 := natDegree_C (R := R[X]) (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))
        refine natDegree_mul_le.trans ?_
        have h4 := (natDegree_mul_le (p := C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))) (q := v957874 a c ^ d 0))
        omega
      · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
        · rw [h0, show v440542 a c 0 = 0 by simp [v440542], mul_zero, zero_mul, natDegree_zero]
          exact Nat.zero_le _
        · have h1 := w787438 a c (d 0)
          have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
          have h3 := natDegree_C (R := R[X]) (C (G.coeff d) * X)
          refine natDegree_mul_le.trans ?_
          have h4 := (natDegree_mul_le (p := C (C (G.coeff d) * X)) (q := v440542 a c (d 0)))
          omega
  have w795580 : (∑ d ∈ G.support, term G N a c d).degree < (N : WithBot ℕ) :=
    (degree_le_of_natDegree_le htail).trans_lt (by exact_mod_cast (by omega : N - 1 < N))
  refine ⟨monic_X_pow_add w795580, ?_⟩
  rw [w381272, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem w767951 {L : Type*} [CommRing L] (φ : R →+* L) (G : MvPolynomial (Fin 2) R) (N : ℕ) (c : R)
    (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) (t y : L) :
    φ ((w487488 G N).eval c) * (w381272 G N ((w487488 G N).eval c) c).eval₂ (eval₂RingHom φ t) (φ ((w487488 G N).eval c) * y)
      = φ ((w487488 G N).eval c) ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by
  set a := (w487488 G N).eval c with ha
  set A := φ a with hA
  set ev : R[X][X] →+* L := eval₂RingHom (eval₂RingHom φ t) (A * y) with w000881
  change A * ev (w381272 G N a c) = _
  have w491196 : ∀ x, ev (C (C x)) = φ x := fun x ↦ by simp [ev]
  have hCX : ∀ x, ev (C (C x * X)) = φ x * t := fun x ↦ by simp [ev]
  have hX : ev X = A * y := by simp [ev]
  have w562137 : ev (C (C c) * X) = φ c * (A * y) := by rw [map_mul, w491196, hX]
  have w745081 : ev (v957874 a c) = A * (t + φ c * y) := by
    rw [v957874, map_add, hCX, w562137]
    ring
  have htail : ∀ p, ev (v440542 a c p) * (A * t) = (A * (t + φ c * y)) ^ p - (φ c * (A * y)) ^ p := fun p ↦ by
    have h := congrArg ev (w327060 a c p)
    rw [map_add, map_mul, map_pow, map_pow, hCX, w562137, w745081] at h
    linear_combination h
  have w220495 : ∀ d ∈ G.support, A * ev (term G N a c d) = A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
      - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0) := by
    intro d hd
    have hs := w198534 hG hd
    unfold term
    split_ifs with h1 h2 h2
    · omega
    · rw [map_mul, map_mul, map_pow, map_pow, w745081, w491196, hX, map_mul, map_pow]
      have hN' : N = (N - 1 - (d 0 + d 1)) + d 0 + d 1 + 1 := by omega
      generalize N - 1 - (d 0 + d 1) = k at hN' ⊢
      rw [← hA, hN']
      simp only [mul_pow]
      ring
    · rw [map_mul, map_mul, map_pow, hX, hCX]
      have h := htail (d 0)
      rw [← h2]
      simp only [mul_pow] at h ⊢
      linear_combination (φ (G.coeff d) * (A * y) ^ d 1) * h
    · omega
  have htop : A = ∑ d ∈ G.support, if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0 := by
    rw [hA, ha, w487488, eval_finset_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have w405861 : MvPolynomial.eval₂ φ ![t + φ c * y, y] G =
      ∑ d ∈ G.support, φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1) := by
    rw [MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  calc A * ev (w381272 G N a c) = A * (A * y) ^ N + ∑ d ∈ G.support, A * ev (term G N a c d) := by
        rw [w381272, map_add, map_pow, hX, map_sum, mul_add, Finset.mul_sum]
    _ = A * (A * y) ^ N + ∑ d ∈ G.support, (A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
          - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0)) := by
        rw [Finset.sum_congr rfl w220495]
    _ = A * (A * y) ^ N + A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G - A ^ N * y ^ N * A := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← htop, w405861]
        ring
    _ = A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by ring

end w439130.w660845.w118774
