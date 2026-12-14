module
public import P.M46497

@[expose] public section

noncomputable section

namespace w439130.w611278.w974276

open Matrix Complex MvPolynomial Filter Topology

def w075646 {g : ℕ} (L : ℕ) (a : (w574215 g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : w574215 g → ℤ) : ℂ :=
  a T * exp (2 * Real.pi * I * (∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

theorem w073613 {g : ℕ} {T : w574215 g → ℤ}
    (hT : w232899 T) (i : Fin g) : 0 ≤ T ⟨(i, i), le_rfl⟩ := by
  have h := hT (Pi.single i 1)
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩] at h
  · simpa using h
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem w708192 {g : ℕ} (T : w574215 g → ℤ) (i : Fin g) :
    ∑ q : w574215 g, (T q : ℝ) * ((Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.2) = T ⟨(i, i), le_rfl⟩ := by
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
  · simp
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem w926663 {g : ℕ} (T : w574215 g → ℤ) (p : w574215 g)
    (hp : p.1.1 ≠ p.1.2) :
    ∑ q : w574215 g, (T q : ℝ) * ((Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.2 + (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.2) = T p := by
  rw [Finset.sum_eq_single p]
  · simp [Ne.symm hp]
  · intro q _ hq
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hq (Subtype.ext (Prod.ext a b))
    have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨a, b⟩ =>
      hp (le_antisymm p.2 (by rw [← a, ← b]; exact q.2))
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  · simp

theorem w440121 {b : ℤ} {d : ℝ} (h : ∀ s : ℝ, 0 ≤ s * b + d) :
    b = 0 := by
  by_contra hb
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    exact_mod_cast this
  nlinarith [h 0, h (-(d + 1) * b)]

theorem w594618 {g : ℕ} {T : w574215 g → ℤ} (hT : w232899 T)
    {j : Fin g} (hj : T ⟨(j, j), le_rfl⟩ = 0) (p : w574215 g) (hp : p.1.1 = j ∨ p.1.2 = j) :
    T p = 0 := by
  rcases eq_or_ne p.1.1 p.1.2 with hpp | hpp
  · have : p = ⟨(j, j), le_rfl⟩ := by
      apply Subtype.ext
      rcases hp with h | h
      · exact Prod.ext h (hpp ▸ h)
      · exact Prod.ext (hpp.trans h) h
    rw [this]; exact hj
  · set u : Fin g → ℝ := Pi.single p.1.1 1
    set v : Fin g → ℝ := Pi.single p.1.2 1
    have w354342 : ∀ α β : ℝ, ∑ q : w574215 g, (T q : ℝ) * (α • u + β • v) q.1.1 *
        (α • u + β • v) q.1.2 = α ^ 2 * T ⟨(p.1.1, p.1.1), le_rfl⟩ + α * β * T p +
          β ^ 2 * T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
      intro α β
      rw [← w708192 T p.1.1, ← w926663 T p hpp, ← w708192 T p.1.2,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    rcases hp with h | h
    · have h0 : (⟨(p.1.1, p.1.1), le_rfl⟩ : w574215 g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine w440121 (d := T ⟨(p.1.2, p.1.2), le_rfl⟩) fun s => ?_
      have := hT (s • u + (1 : ℝ) • v)
      rw [w354342, h0, hj] at this
      simpa using this
    · have h0 : (⟨(p.1.2, p.1.2), le_rfl⟩ : w574215 g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine w440121 (d := T ⟨(p.1.1, p.1.1), le_rfl⟩) fun s => ?_
      have := hT ((1 : ℝ) • u + s • v)
      rw [w354342, h0, hj] at this
      simp at this
      linarith

theorem w173746 {g : ℕ} (L : ℕ) (a : (w574215 g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : w574215 g → ℤ) (j : Fin g) (y : ℝ) :
    w075646 L a (w191557 τ j y) T =
      (Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ) *
        w075646 L a τ T := by
  have hsum : ∑ p : w574215 g, (T p : ℂ) * w191557 τ j y p.1.1 p.1.2 =
      ∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2 +
        (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I) := by
    simp only [w191557, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
    · simp
    · intro q _ hq
      have hq' : ¬ (j = q.1.1 ∧ j = q.1.2) := fun ⟨h1, h2⟩ =>
        hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hq']
    · simp
  unfold w075646
  rw [hsum]
  have he : 2 * Real.pi * I * (∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2 +
      (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I)) / L =
      2 * Real.pi * I * (∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2) / L +
        ((-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem w630615 {g L : ℕ} (hL : 0 < L) {a : (w574215 g → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → w232899 T) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ τ, w137641 τ → HasSum (w075646 L a τ) (F τ)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (j : Fin g) :
    Tendsto (fun y : ℝ => F (w191557 τ j y)) atTop
      (𝓝 (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then w075646 L a τ T else 0)) := by
  have w017395 : Summable fun T => ‖w075646 L a τ T‖ :=
    summable_norm_iff.mpr (hF τ hτ).summable
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun y T => w075646 L a (w191557 τ j y) T)
    (g := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then w075646 L a τ T else 0) w017395 ?_ ?_
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hF _ (w106545 hτ j hy)).tsum_eq
  · intro T
    by_cases ha0 : a T = 0
    · simp [w075646, ha0]
    · have hd := w073613 (ha T ha0) j
      simp only [w173746]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < T ⟨(j, j), le_rfl⟩ := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm h0)
        have hk : 0 < 2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) / L := by positivity
        have w745081 : Tendsto (fun y : ℝ => -(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L)
            atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop hk)).congr
            fun y => ?_
          simp only [Function.comp_apply, id]
          ring
        have w354342 := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp w745081)
        simpa using w354342.mul_const (w075646 L a τ T)
  · filter_upwards [eventually_ge_atTop 0] with y hy T
    rw [w173746, norm_mul]
    by_cases ha0 : a T = 0
    · simp [w075646, ha0]
    · have hd : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by
        exact_mod_cast w073613 (ha T ha0) j
      have h1 : ‖(Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hd) hy)) hL'.le
      exact mul_le_of_le_one_left (norm_nonneg _) h1



def w882366 {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun a b => (finSuccEquiv' j a).elim ((finSuccEquiv' j b).elim I fun _ => 0)
    fun i => (finSuccEquiv' j b).elim 0 fun k => τ' i k

theorem w402588 {g : ℕ} (j : Fin (g + 1)) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : w137641 τ') : w137641 (w882366 j τ') := by
  classical
  have w610183 : w882366 j τ' j j = I := by simp [w882366, finSuccEquiv'_at]
  have hjk : ∀ k, w882366 j τ' j (j.succAbove k) = 0 := by
    intro k; simp [w882366, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hkj : ∀ k, w882366 j τ' (j.succAbove k) j = 0 := by
    intro k; simp [w882366, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hik : ∀ i k, w882366 j τ' (j.succAbove i) (j.succAbove k) = τ' i k := by
    intro i k; simp [w882366, finSuccEquiv'_succAbove]
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    induction a using Fin.succAboveCases j with
    | x =>
      induction b using Fin.succAboveCases j with
      | x => rfl
      | p k => rw [hjk, hkj]
    | p i =>
      induction b using Fin.succAboveCases j with
      | x => rw [hjk, hkj]
      | p k => rw [hik, hik, hτ'.1.apply]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [Matrix.map_apply, star_trivial]
      induction a using Fin.succAboveCases j with
      | x =>
        induction b using Fin.succAboveCases j with
        | x => rfl
        | p k => rw [hjk, hkj]
      | p i =>
        induction b using Fin.succAboveCases j with
        | x => rw [hjk, hkj]
        | p k => rw [hik, hik, hτ'.1.apply]
    · have hq : star x ⬝ᵥ ((w882366 j τ').map Complex.im *ᵥ x) =
          x j * x j + star (x ∘ j.succAbove) ⬝ᵥ
            ((τ'.map Complex.im) *ᵥ (x ∘ j.succAbove)) := by
        simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Function.comp_apply,
          Fin.sum_univ_succAbove _ j, w610183, hjk, hkj, hik]
        simp
      rw [hq]
      by_cases hx' : x ∘ j.succAbove = 0
      · have hxj : x j ≠ 0 := by
          intro h0
          apply hx
          funext a
          induction a using Fin.succAboveCases j with
          | x => exact h0
          | p i => exact congrFun hx' i
        rw [hx']
        simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
        exact mul_self_pos.mpr hxj
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hτ'.2.dotProduct_mulVec_pos hx')

theorem w893177 {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    w774583 j (w882366 j τ') = τ' := by
  ext i k
  simp [w774583, w882366, finSuccEquiv'_succAbove]

def w665254 {g : ℕ} (j : Fin (g + 1)) (T : w574215 g → ℤ) :
    w574215 (g + 1) → ℤ :=
  fun p => (finSuccEquiv' j p.1.1).elim 0 fun i => (finSuccEquiv' j p.1.2).elim 0 fun k =>
    if h : i ≤ k then T ⟨(i, k), h⟩ else 0

def w260648 {g : ℕ} (j : Fin (g + 1)) (q : w574215 g) : w574215 (g + 1) :=
  ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_le_succAbove_iff.2 q.2⟩

theorem w681874 {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (w260648 (g := g) j) := by
  intro q q' h
  have h1 := congrArg (fun p : w574215 (g + 1) => p.1.1) h
  have h2 := congrArg (fun p : w574215 (g + 1) => p.1.2) h
  simp only [w260648] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
    (Fin.succAbove_right_injective h2))

theorem w534529 {g : ℕ} (j : Fin (g + 1))
    {p : w574215 (g + 1)} (hp : p ∉ Set.range (w260648 j)) : p.1.1 = j ∨ p.1.2 = j := by
  by_cases h1 : p.1.1 = j
  · exact Or.inl h1
  by_cases h2 : p.1.2 = j
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
  have hik : i ≤ k := Fin.succAbove_le_succAbove_iff.1 (by rw [hi, hk]; exact p.2)
  exact hp ⟨⟨(i, k), hik⟩, Subtype.ext (Prod.ext hi hk)⟩

theorem w222145 {g : ℕ} (j : Fin (g + 1)) (T : w574215 g → ℤ)
    (q : w574215 g) : w665254 j T (w260648 j q) = T q := by
  simp only [w665254, w260648, finSuccEquiv'_succAbove, Option.elim_some]
  split_ifs with h
  · rfl
  · exact absurd q.2 h

theorem w315321 {g : ℕ} (j : Fin (g + 1))
    (T : w574215 g → ℤ) {p : w574215 (g + 1)} (hp : p ∉ Set.range (w260648 j)) :
    w665254 j T p = 0 := by
  rcases w534529 j hp with h | h
  · simp only [w665254, h, finSuccEquiv'_at, Option.elim_none]
  · simp only [w665254, h, finSuccEquiv'_at, Option.elim_none]
    cases finSuccEquiv' j p.1.1 <;> rfl

theorem w340634 {g : ℕ} {R : Type*} [CommRing R] (j : Fin (g + 1))
    (T : w574215 g → ℤ) (φ : Fin (g + 1) → Fin (g + 1) → R) :
    ∑ p : w574215 (g + 1), (w665254 j T p : R) * φ p.1.1 p.1.2 =
      ∑ q : w574215 g, (T q : R) * φ (j.succAbove q.1.1) (j.succAbove q.1.2) := by
  symm
  refine Fintype.sum_of_injective (w260648 j) (w681874 j) _ _ ?_ ?_
  · intro p hp
    simp [w315321 j T hp]
  · intro q
    rw [w222145]
    rfl

theorem w262412 {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (w665254 (g := g) j) := by
  intro T T' h
  funext q
  rw [← w222145 j T q, ← w222145 j T' q, h]

theorem w340473 {g L : ℕ} {t : ℝ} {a : (w574215 (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → w232899 T ∧ t ≤ w051544 T)
    {F : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ}
    (hF : ∀ τ, w137641 τ → HasSum (w075646 L a τ) (F τ)) (j : Fin (g + 1))
    {F' : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF' : ∀ τ, w137641 τ →
      (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then w075646 L a τ T else 0) = F' (w774583 j τ)) :
    w751571 g L t F' := by
  have w610183 : ∀ T' : w574215 g → ℤ, w665254 j T' ⟨(j, j), le_rfl⟩ = 0 := by
    intro T'
    simp only [w665254, finSuccEquiv'_at, Option.elim_none]
  refine ⟨fun T' => a (w665254 j T'), fun T' hT' => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨w790116, w592256⟩ := ha _ hT'
    refine ⟨fun x' => ?_, ?_⟩
    · have key := w340634 (R := ℝ) j T'
        (fun a b => (finSuccEquiv' j a).elim 0 x' * (finSuccEquiv' j b).elim 0 x')
      have h0 := w790116 (fun b => (finSuccEquiv' j b).elim 0 x')
      simp only [finSuccEquiv'_succAbove, Option.elim_some] at key
      simp only [mul_assoc] at h0 ⊢
      rw [key] at h0
      exact h0
    · have htrace : w051544 (w665254 j T') = w051544 T' := by
        unfold w051544
        rw [Fin.sum_univ_succAbove _ j, w610183, zero_add]
        exact Finset.sum_congr rfl fun i _ => w222145 j T' ⟨(i, i), le_rfl⟩
      rw [← htrace]
      exact w592256
  · set τ := w882366 j τ' with w357142
    have hτ : w137641 τ := w402588 j hτ'
    have hm : ∀ i k, τ (j.succAbove i) (j.succAbove k) = τ' i k := fun i k =>
      congrFun (congrFun (w893177 j τ') i) k
    have e := hF' τ hτ
    rw [w357142, w893177] at e
    have hs : Summable (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then w075646 L a τ T else 0) := by
      have := (hF τ hτ).summable.indicator {T | T ⟨(j, j), le_rfl⟩ = 0}
      convert this using 1
      funext T
      simp [Set.indicator_apply]
    have hsum : HasSum (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then w075646 L a τ T else 0)
        (F' τ') := by
      rw [← e]
      exact hs.hasSum
    have hoff : ∀ T ∉ Set.range (w665254 j),
        (if T ⟨(j, j), le_rfl⟩ = 0 then w075646 L a τ T else 0) = 0 := by
      intro T hT
      split_ifs with h
      · by_cases ha0 : a T = 0
        · simp [w075646, ha0]
        · exfalso
          apply hT
          refine ⟨T ∘ w260648 j, ?_⟩
          funext p
          by_cases hp : p ∈ Set.range (w260648 j)
          · obtain ⟨q, rfl⟩ := hp
            rw [w222145]
            rfl
          · rw [w315321 j _ hp]
            exact (w594618 (ha T ha0).1 h p
              (w534529 j hp)).symm
      · rfl
    have := ((w262412 j).hasSum_iff hoff).2 hsum
    convert this using 1
    funext T'
    simp only [Function.comp_apply, w610183, ↓reduceIte, w075646]
    congr 4
    rw [w340634 (R := ℂ) j T' (fun a b => τ a b)]
    simp only [hm]

def w468228 {g M : ℕ} (j : Fin (g + 1))
    (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M) (ζ : w935068 (g + 1) M → ℂ)
    (G : MvPolynomial (w935068 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    MvPolynomial (w935068 g M) ℂ :=
  aeval (Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (w850889 j (σ c))
    else 0) fun _ => 0) G

def w050721 {g M : ℕ} (j : Fin (g + 1)) :
    w935068 (g + 1) M ≃ (Fin M × Fin M) × w935068 g M where
  toFun d := ((d.1 j, d.2 j), w850889 j d)
  invFun q := (Fin.insertNth j q.1.1 q.2.1, Fin.insertNth j q.1.2 q.2.2)
  left_inv d := by
    obtain ⟨a, b⟩ := d
    ext i <;> induction i using Fin.succAboveCases j <;> simp [w850889]
  right_inv q := by
    obtain ⟨⟨x, y⟩, a, b⟩ := q
    simp [w850889, Function.comp_def]

def w999617 {g M : ℕ} (j : Fin (g + 1)) (σ' : w935068 g M ≃ w935068 g M) :
    w935068 (g + 1) M ≃ w935068 (g + 1) M :=
  ((w050721 j).trans (Equiv.prodShear (Equiv.refl _)
    fun p => if (p.1 : ℕ) = 0 then σ' else Equiv.refl _)).trans (w050721 j).symm

theorem w389808 {g M : ℕ} (j : Fin (g + 1))
    (σ' : w935068 g M ≃ w935068 g M) (d : w935068 (g + 1) M) :
    (w999617 j σ' d).1 j = d.1 j ∧
      ((d.1 j : ℕ) = 0 → w850889 j (w999617 j σ' d) = σ' (w850889 j d)) := by
  have h : w050721 j (w999617 j σ' d) =
      ((d.1 j, d.2 j), if (d.1 j : ℕ) = 0 then σ' (w850889 j d) else w850889 j d) := by
    simp only [w999617, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [w050721, Equiv.coe_fn_mk, Equiv.prodShear_apply, Equiv.coe_refl, id]
    split_ifs <;> rfl
  refine ⟨congrArg (fun q => q.1.1) h, fun hd => ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [hd, w050721] using h2

theorem w073775 {g M k : ℕ} (j : Fin (g + 1))
    (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M) (ζ : w935068 (g + 1) M → ℂ)
    {G : MvPolynomial (w935068 (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (w098135 (g + 1) M) k) :
    (w468228 j σ ζ G).IsHomogeneous k := by
  classical
  set s : w935068 (g + 1) M ⊕ Frame (g + 1) M → MvPolynomial (w935068 g M) ℂ :=
    Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (w850889 j (σ c)) else 0)
      fun _ => 0 with hs
  have w401429 : ∀ v, (s v).IsHomogeneous (w098135 (g + 1) M v) := by
    rintro (c | f)
    · simp only [hs, Sum.elim_inl, w098135]
      split_ifs
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  unfold w468228
  rw [← hs, G.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw := hG (mem_support_iff.mp hd)
  have w728137 : (d.prod fun v e => s v ^ e).IsHomogeneous
      (d.sum fun v e => e * w098135 (g + 1) M v) := by
    unfold Finsupp.prod Finsupp.sum
    refine IsHomogeneous.prod _ _ _ fun v _ => ?_
    simpa [mul_comm] using (w401429 v).pow (d v)
  have hk : (d.sum fun v e => e * w098135 (g + 1) M v) = k := by
    rw [← hw, Finsupp.weight_apply]
    simp [smul_eq_mul]
  rw [hk] at w728137
  simpa [algebraMap_eq] using w728137.C_mul (G.coeff d)

theorem w787101 {g M : ℕ} (j : Fin (g + 1))
    (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M) (ζ : w935068 (g + 1) M → ℂ)
    (G : MvPolynomial (w935068 (g + 1) M ⊕ Frame (g + 1) M) ℂ)
    (x : w935068 g M → ℂ) :
    eval x (w468228 j σ ζ G) = aeval (Sum.elim (fun c => ζ c *
      if ((σ c).1 j : ℕ) = 0 then x (w850889 j (σ c)) else 0) fun _ => 0) G := by
  unfold w468228
  change aeval x (aeval _ G) = _
  rw [comp_aeval_apply]
  refine congrArg (fun s => aeval s G) (funext fun v => ?_)
  rcases v with c | f
  · simp only [Sum.elim_inl]
    split_ifs <;> simp
  · simp

theorem w317569 {g M : ℕ} (j : Fin (g + 1))
    (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M) (ζ : w935068 (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) (σ' : w935068 g M ≃ w935068 g M)
    (ζ' : w935068 g M → ℂ) (hζ' : ∀ c, ζ' c ^ (8 * M ^ 2) = 1)
    (G : MvPolynomial (w935068 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    ∃ (σ₁ : w935068 (g + 1) M ≃ w935068 (g + 1) M)
      (ζ₁ : w935068 (g + 1) M → ℂ), (∀ c, ζ₁ c ^ (8 * M ^ 2) = 1) ∧
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, aeval (w143567 j σ₁ ζ₁ τ') G =
        eval (fun c => ζ' c * w667951 M τ' (σ' c)) (w468228 j σ ζ G) := by
  refine ⟨σ.trans (w999617 j σ'), fun c => ζ c *
    if ((σ c).1 j : ℕ) = 0 then ζ' (w850889 j (σ c)) else 1, fun c => ?_, fun τ' => ?_⟩
  · rw [mul_pow, hζ]
    split_ifs
    · rw [hζ', one_mul]
    · rw [one_pow, one_mul]
  · rw [w787101]
    refine congrArg (fun s => aeval s G) (funext fun v => ?_)
    rcases v with c | f
    · obtain ⟨h1, h2⟩ := w389808 j σ' (σ c)
      simp only [w143567, Sum.elim_inl, Equiv.trans_apply, h1]
      split_ifs with hc
      · rw [h2 hc]
        ring
      · ring
    · simp [w143567]

end w439130.w611278.w974276
