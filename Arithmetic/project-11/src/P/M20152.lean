import P.M33011
import P.M42316
section

noncomputable section
namespace w403962.w560503.w670563
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial

section copy
variable {K : Type} [Field K] {σ : Type}

theorem w840866 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem w159623 (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k :
      MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega

theorem w741130 (s x t y : σ) : (X s * X x + X t * X y : MvPolynomial σ
    K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;>
      simp

theorem w526800 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous
    δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C
          M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (1
            : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := w360855.w556696 h0 hh hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  have w994600 : rename ![x, y] h = aeval ![X x, X y] h := by
    have : (rename ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K) = aeval ![X x, X y] :=
      algHom_ext fun j => by fin_cases j <;> simp
    exact DFunLike.congr_fun this h
  set L : MvPolynomial σ K := X s * X x + X t * X y with hL
  have hsum : aeval ![X x, X y] h * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k)) +
      X y ^ G * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂
          k)) = X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have w568829 := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      w994600] at w568829
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * w568829
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := w741130 s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine w840866 _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have w694113 := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at w694113
    have w033666 := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) *
      rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ
        K) * rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine w840866 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (w159623 s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine w840866 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (w159623 s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G -
        1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg

end copy

theorem w755195 (d w568087 : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * w568087 + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ w478309 d w568087 G (n + 1) := by
  induction n with
  | zero => simp [w478309]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ w478309 d w568087 G (n + 1) + w568087 + (d - 1) * G (n + 2)
    omega

theorem w634997 (d w568087 : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    w478309 d w568087 G (a + 1) ≤ w478309 d w568087 G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ w478309 d w568087 G (b + 1) + w568087 + (d - 1) * G (b + 2)
    omega

theorem w486257 (d w568087 : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (w568087 + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤ w478309 d w568087 G (n +
        1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then (d - 1) * G (i + 2) else 0) d
  rw [e1]
  have hs : ∑ i ∈ Finset.range d, (if i < n then (d - 1) * G (i + 2) else 0) =
      ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact w755195 d w568087 G n

section w382262
variable {K : Type} [Field K] {d : ℕ}

def w354913 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)

def w886519 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)

def w540746 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin
    d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then w354913 h i else w886519 δ G i

def w249105 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, w540746 h δ G n i

theorem w096006 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (w354913 h i).totalDegree ≤ δ i := by
  have H : (w354913 h i).IsHomogeneous (1 * δ i) := by
    unfold w354913
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le

theorem w639473 {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem w838987 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (w886519 (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold w886519
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := w639473 (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 :
        Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1

theorem w362999 {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ →
    ℕ) {w568087 : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ w568087) (n : ℕ) (i : Fin d) :
    (w540746 h δ G n i).totalDegree ≤ w568087 + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) +
        2) else 0 := by
  unfold w540746
  by_cases hni : n ≤ (i : ℕ)
  · rw [if_pos hni, if_neg (by omega), add_zero]
    exact (w096006 h δ hh i).trans (hδ i)
  · rw [if_neg hni, if_pos (by omega)]
    exact (w838987 δ G i).trans (by have := hδ i; omega)

theorem w792397 {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {w568087
    : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ w568087) {n : ℕ} (hn : n ≤ d) :
    (w249105 h δ G n).totalDegree ≤ w478309 d w568087 G (n + 1) := by
  unfold w249105
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => w362999 G hh hδ n i)).trans (w486257
        d w568087 G hn)

theorem w856585 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) {j :
    ℕ} (hj : j < d) :
    w249105 h δ G j = w354913 h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, w540746 h δ G j i ∧
    w249105 h δ G (j + 1) = w886519 δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, w540746 h δ G j i := by
  constructor
  · rw [w249105, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [w540746]
  · rw [w249105, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [w540746]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have w713276 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [w540746]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

variable {ι : Type}

def w165049 (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)

def w994820 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (ι × Fin d) K :=
  rename (w165049 a cc) (w249105 h δ G n)

theorem w392857 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (w165049 a cc) (w354913 h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (w165049 a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [w165049]
  exact DFunLike.congr_fun this (h i)

theorem w430911 (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (w165049 a cc) (w886519 (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [w886519, w165049, map_prod]

theorem w053018 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    w994820 a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold w994820 w249105
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by
      rw [w540746, if_pos (Nat.zero_le _), w392857]

theorem w081061 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, w994820 a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
  let P : MvPolynomial (ι × Fin d) K → Prop := fun f => ∃ e : Fin d → ℕ, f = ∏ i, X (cc, i) ^ e i
  have hmul : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    exact ⟨e₁ + e₂, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]⟩
  have w313712 : P 1 := ⟨0, by simp⟩
  have w462571 : ∀ f (n : ℕ), P f → P (f ^ n) := by
    rintro f n ⟨e, rfl⟩
    exact ⟨fun i => e i * n, by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm⟩
  have hX : ∀ i : Fin d, P (X (cc, i)) := by
    intro i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have w728137 : ∀ s : Finset (Fin d), P (∏ i ∈ s, X (cc, i)) :=
    fun s => Finset.prod_induction _ P hmul w313712 fun i _ => hX i
  show P (w994820 a cc h δ G d)
  unfold w994820 w249105
  rw [map_prod]
  refine Finset.prod_induction _ P hmul w313712 fun i _ => ?_
  rw [w540746, if_neg (not_le.2 i.isLt), w430911]
  exact hmul _ _ (w462571 _ _ (hX i)) (w462571 _ _ (w728137 _))

theorem w461263 (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G :
    ℕ → ℕ) (M : K)
    {w568087 : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ w568087) {j : ℕ} (hj : j < d) :
    ∃ A B w189078 : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ w478309 d w568087 G (j + 1) + (G (j + 2) + w568087) ∧
      w189078.totalDegree ≤ w478309 d w568087 G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + w568087) ∧
      C (M ^ G (j + 2)) * w994820 a cc h δ G (j + 1) = w994820 a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * w189078 := by
  obtain ⟨hF, w203289⟩ := w856585 h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with w802658
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := w526800 (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, w540746 h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j +
      2) with hC'
  have w344235 : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j
      + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (w165049 a cc) (w886519 (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    w430911 a cc δ G i0
  have w759487 : C (M ^ G (j + 2)) * w994820 a cc h δ G (j + 1) = w994820 a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (w165049 a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) * (rename (w165049 a cc) R * C'
          * Q₃) := by
    unfold w994820
    rw [w203289, hF, map_mul, map_mul, hM, w392857]
    linear_combination (rename (w165049 a cc) R * C') * hE + (rename (w165049 a cc) R *
        Q₂) * w344235
  have w528665 : R.totalDegree ≤ w478309 d w568087 G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      w362999 G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans (w486257 d w568087 G
          hj.le)
  have w771121 := (totalDegree_rename_le (w165049 a cc) R).trans w528665
  have w904794 : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := w639473 (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (w165049 a cc) R * Q₂, rename (w165049 a cc) R * C' * Q₃, ?_,
      ?_, ?_, w759487⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (w165049 a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (w165049 a cc) R) C'
    omega

end w382262

theorem w540276 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} [Fintype
    ι] [Fintype κ]
    [DecidableEq ι] {d m k w219224 w568087 kY : ℕ} {r : w300491 p (κ × Fin d) (v129527 K fun _ : ι × Fin d => m + 1)}
    {w031609 : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : v129527 K fun _ : ι × Fin d => m + 1} {w410238 : ℝ} {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d
        → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → w031609 j = cc ∧ g j = G (j + 1) ∧
      w410238 + max (τ a) (τ cc) * w478309 d w568087 G (j + 1) ≤ γ j)
    (w058584 : kY + 4 * (w478309 d w568087 G (d + 1) + G (d + 1) + w568087 + 2) ≤ w219224) (hk : 2 * w219224 ≤ k)
    (hrel : ∀ i, w199037 p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈ w783971 p K (m +
        1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ w568087)
    (w722820 : Y ∈ w271546 p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (w615822 : Y ∈ w271546 p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) w410238)
    (w203289 : Y * w199037 p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (w945959 p K d m k r w031609 τ γ g 1 ⊔ w783971 p K (m + 1) k r) * w271546 p (fun _ : ι × Fin d => m +
          1) K 1 w219224) :
    ∃ e : Fin d → ℕ, Y * w199037 p _ K (∏ i, X (cc, i) ^ e i) ∈ w945959 p K d m k r w031609 τ γ g (d +
        1) := by
  obtain ⟨e, he⟩ := w081061 (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have w978027 : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have w984976 : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (w165049 a cc v) ≤ max (τ
      a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · first | exact le_max_left _ _ | simp [w165049]
    · first | exact le_max_right _ _ | simp [w165049]
  have w795580 : ∀ n, 1 ≤ n → n ≤ d →
      Y * w199037 p _ K (w994820 a cc h δ G n) ∈ w271546 p (fun _ : ι × Fin d => m + 1) K 1 (k : ℝ) ∧
      Y * w199037 p _ K (w994820 a cc h δ G n) ∈ w271546 p (fun _ : ι × Fin d => m + 1) K (fun x => τ
          x.1) (γ n) := by
    intro n h1 hn
    have hdn := w792397 G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := w634997 d w568087 G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := w815832 (p := p) (m := m) (w994820 a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine w282860 (w294710 w722820 hb) ?_
      exact_mod_cast (show kY + w478309 d w568087 G (d + 1) ≤ k by omega)
    · have hb := w965442 (p := p) (m := m) (ω := fun x : ι × Fin d => τ
        x.1) w978027 (w165049 a cc) w984976 (w249105 h δ G n)
      refine w282860 (w294710 w615822 hb) (le_trans ?_ hγ)
      have hc : ((w249105 h δ G n).totalDegree : ℝ) ≤ w478309 d w568087 G (n + 1) := by
          exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc w978027]
  refine w416676 (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, w199037 p (fun _ : ι × Fin d => m + 1) K (X (w031609 j, i))) ^ g j)
    (w219224 := w219224) (fun n => Y * w199037 p _ K (w994820 a cc h δ G n)) hd hk ?_ ?_ w795580
  · show Y * w199037 p _ K (w994820 a cc h δ G 0) ∈ _
    rw [w053018]
    exact w203289
  · intro j hj _
    obtain ⟨w294678, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, w189078, dA, w187344, w849597, w759487⟩ := w461263 a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ w478309 d w568087 G (j + 2) := by
      show _ ≤ w478309 d w568087 G (j + 1) + w568087 + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ w478309 d w568087 G (d + 1) :=
      hA1.trans (w634997 d w568087 G (show j + 1 ≤ d by omega))
    have w074646 : w478309 d w568087 G (j + 1) ≤ w478309 d w568087 G (d + 1) := w634997 d w568087 G hj.le
    have hG : G (j + 2) ≤ w478309 d w568087 G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ w219224 →
        w199037 p (fun _ : ι × Fin d => m + 1) K f ∈ w271546 p (fun _ : ι × Fin d => m + 1) K 1 (w219224 : ℝ) :=
      fun f N hf hN => w815832 f (hf.trans hN)
    have w099323 : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ w219224 →
        Y * w199037 p (fun _ : ι × Fin d => m + 1) K f ∈ w271546 p (fun _ : ι × Fin d => m + 1) K 1 (w219224 :
            ℝ) :=
      fun f N hf hN => w282860 (w294710 w722820 (w815832 f hf)) (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * w199037 p _ K (w994820 a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, w199037 p (fun _ : ι × Fin d => m + 1) K (X (w031609 (j + 1), i))) ^ g (j +
            1)} ⊔ w783971 p K (m + 1) k r ⊔
        Submodule.span K {Y * w199037 p _ K (w994820 a cc h δ G j)}) * w271546 p (fun _ : ι × Fin d => m
            + 1) K 1 (w219224 : ℝ)
    rw [w294678, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have w640775 := congrArg (w199037 p (fun _ : ι × Fin d => m + 1) K) w759487
    simp only [map_add, map_mul, map_pow, map_prod, w198864] at w640775
    have key : (M₀ ^ G (j + 2)) • (Y * w199037 p _ K (w994820 a cc h δ G (j + 1))) =
        Y * w199037 p _ K (w994820 a cc h δ G j) * w199037 p _ K A +
        (∏ i, w199037 p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) * (Y * w199037 p _ K B) +
        w199037 p _ K (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M₀) *
          (Y * w199037 p _ K w189078) := by
      rw [Algebra.smul_def, map_pow]
      linear_combination Y * w640775
    rw [key]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (hb A _ dA (by omega))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (w099323 B _ w187344 (by omega))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hrel _)))
        (w099323 w189078 _ w849597 (by omega))

end w403962.w560503.w670563

namespace w403962.w560503
open w439130
open w357961

theorem w451207 : w294331 := by
  intro p _ ι κ _ _ _ d m k w219224 w568087 kY r w031609 τ γ g G a cc s₀ t₀ M₀ Y w410238 h δ hd _ hM hτ hst w058584 hk
      hrel hh w722820 w615822 w203289
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  have hM' : ((M₀ : ℤ) : w080701.w702044 p) ≠ 0 := fun e => hM ((CharP.intCast_eq_zero_iff
      (w080701.w702044 p) p M₀).1 e)
  exact w670563.w540276 hd hM' hτ hst w058584 hk hrel hh w722820 w615822 w203289

end w403962.w560503
