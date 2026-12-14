import P.M63488
import P.M42316

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959
open w357961.w560388.w846893.w360855 (w556696)

section w768832
variable {K : Type} [Field K]

theorem w372056 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le

theorem w309983 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem w682989 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def w804113 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h

theorem w553320 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : w804113 h ≠ 0 := by
  have w759487 : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun w759487 h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold w804113 at e
  rw [e, map_zero]

theorem w375484 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (w804113 h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [w804113] using this

def w209608 {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → v574918 r × Fin d := ![(v574918.a, i), (v574918.c, i)]

theorem w515878 {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (w209608 r i) (w804113 h) = w368838 K d r h i := by
  have : (rename (w209608 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (v574918.a, i), X (v574918.c, i) - X (v574918.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [w209608]
  exact DFunLike.congr_fun this h

end w768832

section w712947
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)

def w454067 : MvPolynomial (v574918 r × Fin d) K :=
  X (v574918.t, i) * X (v574918.a, i) + X (v574918.s, i) * (X (v574918.c, i) - X (v574918.a, i))

def w334672 (G k : ℕ) : MvPolynomial (v574918 r × Fin d) K :=
  X (v574918.t, i) ^ k * X (v574918.s, i) ^ (G - k) * (G.choose k : MvPolynomial (v574918 r × Fin d) K)

def w163401 (G : ℕ) : MvPolynomial (v574918 r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (v574918.m, i) ^ j * w454067 K r i ^ (G - 1 - j)

theorem w725103 : (w454067 K r i).totalDegree ≤ 2 := by
  unfold w454067
  have h1 := totalDegree_mul (X (v574918.t, i) : MvPolynomial (v574918 r × Fin d) K) (X (v574918.a, i))
  have h2 := totalDegree_mul (X (v574918.s, i) : MvPolynomial (v574918 r × Fin d) K) (X (v574918.c, i) - X (v574918.a, i))
  have h3 := totalDegree_sub (X (v574918.c, i) : MvPolynomial (v574918 r × Fin d) K) (X (v574918.a, i))
  have h4 := totalDegree_add (X (v574918.t, i) * X (v574918.a, i) : MvPolynomial (v574918 r × Fin d) K)
    (X (v574918.s, i) * (X (v574918.c, i) - X (v574918.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (v574918.t, i) * X (v574918.a, i) : MvPolynomial (v574918 r × Fin d) K).totalDegree
      (X (v574918.s, i) * (X (v574918.c, i) - X (v574918.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5

theorem w940014 {G k : ℕ} (hk : k ≤ G) : (w334672 K r i G k).totalDegree ≤ G := by
  unfold w334672
  have h1 := totalDegree_mul (X (v574918.t, i) ^ k * X (v574918.s, i) ^ (G - k) : MvPolynomial (v574918 r × Fin d) K)
    (G.choose k : MvPolynomial (v574918 r × Fin d) K)
  have h2 := totalDegree_mul (X (v574918.t, i) ^ k : MvPolynomial (v574918 r × Fin d) K) (X (v574918.s, i) ^ (G - k))
  rw [w682989] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem w966111 (G j : ℕ) (hj : j < G) :
    (X (v574918.s, i) * (X (v574918.m, i) ^ j * w454067 K r i ^ (G - 1 - j)) : MvPolynomial (v574918 r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (v574918.m, i) ^ j * w454067 K r i ^ (G - 1 - j) : MvPolynomial (v574918 r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (v574918.s, i) : MvPolynomial (v574918 r × Fin d) K)
    (X (v574918.m, i) ^ j * w454067 K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (v574918.m, i) ^ j : MvPolynomial (v574918 r × Fin d) K) (w454067 K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (w454067 K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (w725103 K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega

theorem w534451 (G : ℕ) : (w163401 K r i G).totalDegree ≤ 2 * G :=
  w309983 _ _ _ fun j hj => (w966111 K r i G j (Finset.mem_range.mp hj)).2

theorem w800307 (G : ℕ) : (X (v574918.s, i) * w163401 K r i G).totalDegree ≤ 2 * G := by
  unfold w163401
  rw [Finset.mul_sum]
  exact w309983 _ _ _ fun j hj => (w966111 K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)

end w712947

section w922641
variable {K : Type} [Field K] {d r : ℕ}

theorem w396054 (i : Fin d) :
    w889142 K d r 4 i = X (v574918.c, i) - (X (v574918.a, i) + X (v574918.b, i)) := by
  have : rel r 4 = X v574918.c - (X v574918.a + X v574918.b) := rfl
  simp [w889142, this]

theorem w096355 (i : Fin d) :
    w889142 K d r 5 i = X (v574918.m, i) - (X (v574918.s, i) * X (v574918.b, i) + X (v574918.t, i) * X (v574918.a, i)) := by
  have : rel r 5 = X v574918.m - (X v574918.s * X v574918.b + X v574918.t * X v574918.a) := rfl
  simp [w889142, this]

theorem w916619 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (v574918 r × Fin d) K)
    (hsum : w368838 K d r h i * Q₁ + X (v574918.c, i) ^ G * Q₂ = X (v574918.c, i) ^ δ * w454067 K r i ^ G) :
    X (v574918.c, i) ^ δ * X (v574918.m, i) ^ G = w368838 K d r h i * Q₁ + X (v574918.c, i) ^ G * Q₂ +
      w889142 K d r 4 i * (-(X (v574918.c, i) ^ δ * (X (v574918.s, i) * w163401 K r i G))) +
      w889142 K d r 5 i * (X (v574918.c, i) ^ δ * w163401 K r i G) := by
  have hg : w163401 K r i G * (X (v574918.m, i) - w454067 K r i) = X (v574918.m, i) ^ G - w454067 K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [w396054, w096355]
  unfold w454067 at hsum hg
  linear_combination (-1 : MvPolynomial (v574918 r × Fin d) K) * hsum - X (v574918.c, i) ^ δ * hg

theorem w431771 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (v574918 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      w368838 K d r h i * Q₁ + X (v574918.c, i) ^ G * Q₂ = X (v574918.c, i) ^ δ * w454067 K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = w804113 h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := w556696 (w553320 h0) (w375484 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), w334672 K r i G k * rename (w209608 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), w334672 K r i G k * rename (w209608 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine w309983 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (w940014 K r i hk')
      ((totalDegree_rename_le _ _).trans (w372056 (h₁ k)))).trans (by omega))
  · refine w309983 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (w940014 K r i hk')
      ((totalDegree_rename_le _ _).trans (w372056 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, w454067, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have w568829 := congrArg (rename (w209608 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have w085608 : w209608 r i 0 = (v574918.a, i) := rfl
    have f1 : w209608 r i 1 = (v574918.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, w515878, w085608, f1] at w568829
    unfold w334672
    simp only [mul_pow]
    linear_combination (-(X (v574918.t, i) ^ k * X (v574918.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (v574918 r × Fin d) K))) * w568829

theorem v545052 : w022056 := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := w431771 (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (v574918.c, i) ^ δ * (X (v574918.s, i) * w163401 K r i G)), X (v574918.c, i) ^ δ * w163401 K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, w916619 h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (v574918.c, i) ^ δ : MvPolynomial (v574918 r × Fin d) K) (X (v574918.s, i) * w163401 K r i G)
    have := w800307 K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (v574918.c, i) ^ δ : MvPolynomial (v574918 r × Fin d) K) (w163401 K r i G)
    have := w534451 K r i G
    simp only [totalDegree_X_pow] at *
    omega

end w922641

end w439130.A
