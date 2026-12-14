module
public import P.M99757

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

namespace w115111

variable {g : ℕ}

def w232899 (T : w574215 g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : w574215 g, (T p : ℝ) * x p.1.1 * x p.1.2

def w075646 (L : ℕ) (T : w574215 g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  exp (2 * Real.pi * I * (∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

def w935909 (L : ℕ) (c : (w574215 g → ℤ) → ℂ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Prop :=
  (∀ T, c T ≠ 0 → w232899 T) ∧ (∀ T, IsAlgebraic ℚ (c T)) ∧
    ∀ τ, w137641 τ → Summable (fun T => ‖c T * w075646 L T τ‖) ∧
      HasSum (fun T => c T * w075646 L T τ) (F τ)

theorem w838456 {T₁ T₂ : w574215 g → ℤ} (h₁ : w232899 T₁)
    (h₂ : w232899 T₂) : w232899 (T₁ + T₂) := by
  intro x
  have := add_nonneg (h₁ x) (h₂ x)
  rw [← Finset.sum_add_distrib] at this
  simpa [add_mul] using this

theorem w933406 {x : ℂ} :
    IsAlgebraic ℚ x ↔ x ∈ integralClosure ℚ ℂ := by
  rw [mem_integralClosure_iff, isAlgebraic_iff_isIntegral]

theorem w088870 (L : ℕ) (T₁ T₂ : w574215 g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w075646 L (T₁ + T₂) τ = w075646 L T₁ τ * w075646 L T₂ τ := by
  unfold w075646
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem w150926 (L : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w075646 L 0 τ = 1 := by
  simp [w075646]

theorem w495266 {L : ℕ} {N : Type*} (d : N → ℂ) (φ : N → w574215 g → ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) {v : ℂ}
    (hs : Summable fun n => ‖d n * w075646 L (φ n) τ‖)
    (w573381 : HasSum (fun n => d n * w075646 L (φ n) τ) v) :
    Summable (fun T => ‖(∑' n : {n // φ n = T}, d n) * w075646 L T τ‖) ∧
      HasSum (fun T => (∑' n : {n // φ n = T}, d n) * w075646 L T τ) v := by
  let e := Equiv.sigmaFiberEquiv φ
  let f : (Σ T : w574215 g → ℤ, {n // φ n = T}) → ℂ := fun x => d x.2 * w075646 L x.1 τ
  have hf : ∀ x, f x = d (e x) * w075646 L (φ (e x)) τ := by
    rintro ⟨T, n, hn⟩
    simp [f, e, Equiv.sigmaFiberEquiv, hn]
  have w596599 : Summable fun x => ‖f x‖ := by
    have h1 : (fun x => ‖f x‖) = (fun n => ‖d n * w075646 L (φ n) τ‖) ∘ e :=
      funext fun x => by simp only [Function.comp_apply, hf]
    rw [h1]
    exact (e.summable_iff (f := fun n => ‖d n * w075646 L (φ n) τ‖)).mpr hs
  have hfv : HasSum f v := by
    have h1 : f = (fun n => d n * w075646 L (φ n) τ) ∘ e :=
      funext fun x => by simp only [Function.comp_apply, hf]
    rw [h1]
    exact (e.hasSum_iff (f := fun n => d n * w075646 L (φ n) τ)).mpr w573381
  have w423081 : ∀ T, HasSum (fun n : {n // φ n = T} => f ⟨T, n⟩)
      ((∑' n : {n // φ n = T}, d n) * w075646 L T τ) := by
    intro T
    have h1 : Summable fun n : {n // φ n = T} => f ⟨T, n⟩ := w596599.of_norm.sigma_factor T
    have w713276 : w075646 L T τ ≠ 0 := Complex.exp_ne_zero _
    have h2 : Summable fun n : {n // φ n = T} => d n := by
      have := h1.mul_right (w075646 L T τ)⁻¹
      simpa [f, mul_assoc, mul_inv_cancel₀ w713276] using this
    exact h2.hasSum.mul_right _
  refine ⟨?_, hfv.sigma w423081⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) w596599.sigma
  rw [← (w423081 T).tsum_eq]
  exact norm_tsum_le_tsum_norm (w596599.sigma_factor T)

theorem w367972 (L : ℕ) : ∃ c, w935909 (g := g) L c (fun _ => 1) := by
  classical
  refine ⟨fun T => if T = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro T hT
    have : T = 0 := by by_contra h; simp [h] at hT
    subst this
    intro x
    simp
  · intro T
    show IsAlgebraic ℚ (if T = 0 then (1 : ℂ) else 0)
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · intro τ _
    have h : HasSum (fun T : w574215 g → ℤ =>
        (if T = 0 then (1 : ℂ) else 0) * w075646 L T τ) 1 := by
      convert hasSum_ite_eq (0 : w574215 g → ℤ) (1 : ℂ) using 1
      funext T
      split_ifs with h
      · subst h; simp [w150926]
      · simp
    refine ⟨?_, h⟩
    refine summable_of_ne_finset_zero (s := {0}) (fun T hT => ?_)
    simp only [Finset.mem_singleton] at hT
    simp [hT]

theorem w312138 {L : ℕ} {F₁ F₂ : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (h₁ : ∃ c, w935909 L c F₁) (h₂ : ∃ c, w935909 L c F₂) :
    ∃ c, w935909 L c (fun τ => F₁ τ + F₂ τ) := by
  obtain ⟨c₁, p₁, a₁, s₁⟩ := h₁
  obtain ⟨c₂, p₂, a₂, s₂⟩ := h₂
  refine ⟨c₁ + c₂, ?_, ?_, ?_⟩
  · intro T hT
    by_cases h : c₁ T = 0
    · exact p₂ T (by simpa [h] using hT)
    · exact p₁ T h
  · intro T
    rw [w933406] at *
    exact add_mem ((w933406).mp (a₁ T))
      ((w933406).mp (a₂ T))
  · intro τ hτ
    obtain ⟨u₁, v₁⟩ := s₁ τ hτ
    obtain ⟨w188269, v₂⟩ := s₂ τ hτ
    refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) (u₁.add w188269), ?_⟩
    · simp only [Pi.add_apply, add_mul]
      exact norm_add_le _ _
    · simpa [add_mul] using v₁.add v₂

theorem w303098 {L : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ} {a : ℂ}
    (ha : IsAlgebraic ℚ a) (h : ∃ c, w935909 L c F) :
    ∃ c, w935909 L c (fun τ => a * F τ) := by
  obtain ⟨c, p, al, s⟩ := h
  refine ⟨fun T => a * c T, ?_, ?_, ?_⟩
  · intro T hT
    exact p T (right_ne_zero_of_mul hT)
  · intro T
    exact (w933406).mpr (mul_mem
      ((w933406).mp ha)
      ((w933406).mp (al T)))
  · intro τ hτ
    obtain ⟨u, v⟩ := s τ hτ
    refine ⟨?_, ?_⟩
    · simpa [mul_assoc] using u.mul_left ‖a‖
    · simpa [mul_assoc] using v.mul_left a

theorem w221585 (T : w574215 g → ℤ) (x y : Fin g → ℝ) :
    ∑ p : w574215 g, (T p : ℝ) * (x + y) p.1.1 * (x + y) p.1.2 =
      ∑ p : w574215 g, (T p : ℝ) * x p.1.1 * x p.1.2 +
        ∑ p : w574215 g, (T p : ℝ) * y p.1.1 * y p.1.2 +
        ∑ p : w574215 g, (T p : ℝ) * (x p.1.1 * y p.1.2 + y p.1.1 * x p.1.2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.add_apply]
  ring

theorem w127026 (T : w574215 g → ℤ) (j : Fin g) (s : ℝ) :
    ∑ p : w574215 g, (T p : ℝ) * (Pi.single j s : Fin g → ℝ) p.1.1 *
      (Pi.single j s : Fin g → ℝ) p.1.2 = s ^ 2 * T ⟨(j, j), le_rfl⟩ := by
  classical
  rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
  · simp; ring
  · intro p _ hp
    by_cases h1 : p.1.1 = j
    · by_cases h2 : p.1.2 = j
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
      · simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem w642597 {T : w574215 g → ℤ} {j k : Fin g} (hjk : j < k) (s : ℝ) :
    ∑ p : w574215 g, (T p : ℝ) * ((Pi.single j 1 : Fin g → ℝ) p.1.1 *
      (Pi.single k s : Fin g → ℝ) p.1.2 + (Pi.single k s : Fin g → ℝ) p.1.1 *
        (Pi.single j 1 : Fin g → ℝ) p.1.2) = s * T ⟨(j, k), hjk.le⟩ := by
  classical
  rw [Finset.sum_eq_single ⟨(j, k), hjk.le⟩]
  · simp [hjk.ne, hjk.ne']; ring
  · intro p _ hp
    have hp2 := p.2
    by_cases h1 : p.1.1 = j
    · by_cases h2 : p.1.2 = k
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
      · have h3 : p.1.1 ≠ k := by rw [h1]; exact hjk.ne
        simp [Pi.single_apply, h2, h3]
    · by_cases h3 : p.1.1 = k
      · have h4 : p.1.2 ≠ j := by
          intro h4; rw [h3, h4] at hp2; exact absurd hjk (not_lt.mpr hp2)
        simp [Pi.single_apply, h1, h4]
      · simp [Pi.single_apply, h1, h3]
  · simp

theorem w232899.v849809 {T : w574215 g → ℤ} (hT : w232899 T) (j : Fin g) :
    0 ≤ T ⟨(j, j), le_rfl⟩ := by
  have := hT (Pi.single j 1)
  rw [w127026] at this
  exact_mod_cast (by simpa using this : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩)

theorem w232899.w074140 {T : w574215 g → ℤ} (hT : w232899 T)
    (p : w574215 g) :
    |T p| ≤ T ⟨(p.1.1, p.1.1), le_rfl⟩ + T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
  obtain ⟨⟨j, k⟩, hjk⟩ := p
  rcases hjk.lt_or_eq with h | h
  · have key : ∀ s : ℝ, s = 1 ∨ s = -1 →
        0 ≤ (T ⟨(j, j), le_rfl⟩ : ℝ) + T ⟨(k, k), le_rfl⟩ + s * T ⟨(j, k), hjk⟩ := by
      intro s hs
      have := hT (Pi.single j 1 + Pi.single k s)
      rw [w221585, w127026, w127026, w642597 h] at this
      rcases hs with rfl | rfl <;> nlinarith
    have a1 := key 1 (Or.inl rfl)
    have a2 := key (-1) (Or.inr rfl)
    rw [_root_.abs_le]
    constructor
    · have : (-(T ⟨(j, j), le_rfl⟩ + T ⟨(k, k), le_rfl⟩) : ℝ) ≤ T ⟨(j, k), hjk⟩ := by linarith
      exact_mod_cast this
    · have : (T ⟨(j, k), hjk⟩ : ℝ) ≤ T ⟨(j, j), le_rfl⟩ + T ⟨(k, k), le_rfl⟩ := by linarith
      exact_mod_cast this
  · obtain rfl : j = k := h
    have := hT.v849809 j
    rw [abs_of_nonneg this]
    linarith

theorem w789841 (T : w574215 g → ℤ) :
    {q : (w574215 g → ℤ) × (w574215 g → ℤ) |
      q.1 + q.2 = T ∧ w232899 q.1 ∧ w232899 q.2}.Finite := by
  classical
  let β : w574215 g → ℤ := fun p => T ⟨(p.1.1, p.1.1), le_rfl⟩ + T ⟨(p.1.2, p.1.2), le_rfl⟩
  let box : Finset (w574215 g → ℤ) := Fintype.piFinset fun p => Finset.Icc (-β p) (β p)
  have hsub : {q : (w574215 g → ℤ) × (w574215 g → ℤ) |
      q.1 + q.2 = T ∧ w232899 q.1 ∧ w232899 q.2} ⊆
      (fun T₁ => (T₁, T - T₁)) '' (box : Set (w574215 g → ℤ)) := by
    rintro ⟨T₁, T₂⟩ ⟨hsum, h₁, h₂⟩
    refine ⟨T₁, ?_, ?_⟩
    · simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro p
      have hb := h₁.w074140 p
      have d1 : T₁ ⟨(p.1.1, p.1.1), le_rfl⟩ ≤ T ⟨(p.1.1, p.1.1), le_rfl⟩ := by
        have := h₂.v849809 p.1.1
        rw [← hsum]; simp only [Pi.add_apply]; linarith
      have d2 : T₁ ⟨(p.1.2, p.1.2), le_rfl⟩ ≤ T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
        have := h₂.v849809 p.1.2
        rw [← hsum]; simp only [Pi.add_apply]; linarith
      rw [_root_.abs_le] at hb
      constructor <;> simp only [β] <;> linarith [hb.1, hb.2]
    · simp only [Prod.mk.injEq, true_and]
      rw [← hsum]; abel
  exact ((box.finite_toSet).image _).subset hsub

theorem w286004 {L : ℕ} {F₁ F₂ : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (h₁ : ∃ c, w935909 L c F₁) (h₂ : ∃ c, w935909 L c F₂) :
    ∃ c, w935909 L c (fun τ => F₁ τ * F₂ τ) := by
  classical
  obtain ⟨c₁, p₁, a₁, s₁⟩ := h₁
  obtain ⟨c₂, p₂, a₂, s₂⟩ := h₂
  let φ : (w574215 g → ℤ) × (w574215 g → ℤ) → w574215 g → ℤ := fun q => q.1 + q.2
  let d : (w574215 g → ℤ) × (w574215 g → ℤ) → ℂ := fun q => c₁ q.1 * c₂ q.2
  have w579418 : ∀ T, ∀ n : {n // φ n = T}, d n ≠ 0 →
      n.1 ∈ {q : (w574215 g → ℤ) × (w574215 g → ℤ) |
        q.1 + q.2 = T ∧ w232899 q.1 ∧ w232899 q.2} := by
    intro T n hn
    exact ⟨n.2, p₁ _ (left_ne_zero_of_mul hn), p₂ _ (right_ne_zero_of_mul hn)⟩
  refine ⟨fun T => ∑' n : {n // φ n = T}, d n, ?_, ?_, ?_⟩
  · intro T hT
    by_contra w790116
    apply hT
    show (∑' n : {n // φ n = T}, d n) = 0
    have h0 : (fun n : {n // φ n = T} => d n) = fun _ => 0 := by
      funext n
      by_contra hn
      have := w579418 T n hn
      exact w790116 (n.2 ▸ w838456 this.2.1 this.2.2)
    rw [h0, tsum_zero]
  · intro T
    have hfin : (Function.support fun n : {n // φ n = T} => d n).Finite := by
      refine ((w789841 T).preimage Subtype.val_injective.injOn).subset ?_
      intro n hn
      exact w579418 T n hn
    show IsAlgebraic ℚ (∑' n : {n // φ n = T}, d n)
    rw [tsum_eq_sum (s := hfin.toFinset) (fun n hn => by simpa using hn)]
    rw [w933406]
    refine Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ ?_ ?_
    · exact (w933406).mp (a₁ _)
    · exact (w933406).mp (a₂ _)
  · intro τ hτ
    obtain ⟨u₁, v₁⟩ := s₁ τ hτ
    obtain ⟨w188269, v₂⟩ := s₂ τ hτ
    have w728137 : ∀ q : (w574215 g → ℤ) × (w574215 g → ℤ),
        d q * w075646 L (φ q) τ =
          (c₁ q.1 * w075646 L q.1 τ) * (c₂ q.2 * w075646 L q.2 τ) := by
      intro q
      simp only [d, φ, w088870]
      ring
    have hs : Summable fun q => ‖d q * w075646 L (φ q) τ‖ := by
      simpa [w728137] using u₁.mul_norm w188269
    have w573381 : HasSum (fun q => d q * w075646 L (φ q) τ) (F₁ τ * F₂ τ) := by
      have hsum := summable_mul_of_summable_norm u₁ w188269
      have heq := tsum_mul_tsum_of_summable_norm u₁ w188269
      rw [v₁.tsum_eq, v₂.tsum_eq] at heq
      simp only [w728137]
      rw [heq]
      exact hsum.hasSum
    exact w495266 d φ τ hs w573381

theorem w292871 {L : ℕ} {F G : Matrix (Fin g) (Fin g) ℂ → ℂ} (hFG : F = G)
    (h : ∃ c, w935909 L c F) : ∃ c, w935909 L c G := hFG ▸ h

theorem w539199 {L : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ} (h : ∀ i ∈ s, ∃ c, w935909 L c (F i)) :
    ∃ c, w935909 L c (fun τ => ∑ i ∈ s, F i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact w292871 (by funext τ; simp)
      (w303098 isAlgebraic_zero (w367972 (g := g) L))
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact w292871 (by funext τ; rw [Finset.sum_insert hi])
      (w312138 h1 h2)

theorem w931263 {L : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ} (h : ∀ i ∈ s, ∃ c, w935909 L c (F i)) :
    ∃ c, w935909 L c (fun τ => ∏ i ∈ s, F i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact w292871 (by funext τ; simp) (w367972 (g := g) L)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact w292871 (by funext τ; rw [Finset.prod_insert hi])
      (w286004 h1 h2)

def w562234 (j k : Fin g) : w574215 g :=
  if h : j ≤ k then ⟨(j, k), h⟩ else ⟨(k, j), le_of_not_ge h⟩

theorem w400510 (j k : Fin g) : w562234 j k = w562234 k j := by
  unfold w562234
  by_cases h₁ : j ≤ k <;> by_cases h₂ : k ≤ j
  · have : j = k := le_antisymm h₁ h₂
    subst this
    rfl
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · exact absurd (le_of_not_ge h₁) h₂

theorem w792000 (p : w574215 g) : w562234 p.1.1 p.1.2 = p := by
  simp [w562234, p.2]

def w244943 (L : ℕ) (x : w574215 g → ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun j k => (L : ℂ) * x (w562234 j k) + if j = k then I else 0

theorem w045435 (L : ℕ) (x : w574215 g → ℝ) : w137641 (w244943 L x) := by
  constructor
  · ext j k
    simp [w244943, Matrix.transpose_apply, w400510 j k, eq_comm]
  · have : (w244943 L x).map Complex.im = 1 := by
      ext j k
      by_cases h : j = k <;> simp [w244943, Matrix.one_apply, h]
    rw [this]
    exact Matrix.PosDef.one

def w840104 (k : w574215 g → ℤ) (x : w574215 g → ℝ) : ℂ :=
  exp (2 * Real.pi * I * ∑ p, (k p : ℂ) * x p)

theorem w016831 {L : ℕ} (hL : 0 < L) (T : w574215 g → ℤ)
    (x : w574215 g → ℝ) :
    w075646 L T (w244943 L x) = w075646 L T (w244943 L 0) * w840104 T x := by
  unfold w075646 w840104 w244943
  rw [← Complex.exp_add]
  congr 1
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [Matrix.of_apply, w792000, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    zero_add]
  have hsum : ∑ p : w574215 g, (T p : ℂ) * ((L : ℂ) * (x p : ℂ) +
      if p.1.1 = p.1.2 then I else 0) = (L : ℂ) * ∑ p : w574215 g, (T p : ℂ) * (x p : ℂ) +
      ∑ p : w574215 g, (T p : ℂ) * (if p.1.1 = p.1.2 then I else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsum]
  field_simp
  ring

theorem w424916 (k : w574215 g → ℤ) :
    ∫ x in Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1, w840104 k x =
      if k = 0 then 1 else 0 := by
  have h1 : ∀ n : ℤ, ∫ t in Set.Icc (0 : ℝ) 1, exp (2 * Real.pi * I * ((n : ℂ) * t)) =
      if n = 0 then 1 else 0 := by
    intro n
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    split_ifs with hn
    · simp [hn]
    · have hc : 2 * Real.pi * I * n ≠ 0 := by
        have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        simp [Real.pi_ne_zero, I_ne_zero, this]
      have := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
      simp only [mul_assoc] at this ⊢
      rw [this]
      have he : exp (2 * (Real.pi * (I * (n * ((1 : ℝ) : ℂ))))) = 1 := by
        rw [← Complex.exp_int_mul_two_pi_mul_I n]
        congr 1
        push_cast
        ring
      rw [he]
      simp
  have w728137 : ∀ x : w574215 g → ℝ, w840104 k x =
      ∏ p, exp (2 * Real.pi * I * ((k p : ℂ) * x p)) := by
    intro x
    rw [w840104, Finset.mul_sum, Complex.exp_sum]
  simp_rw [w728137]
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun p (t : ℝ) => exp (2 * Real.pi * I *
      ((k p : ℂ) * (t : ℂ))))]
  simp_rw [h1]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simpa using hp)

theorem w824411 {L : ℕ} (hL : 0 < L) (c : (w574215 g → ℤ) → ℂ)
    (hs : ∀ τ, w137641 τ → Summable (fun T => ‖c T * w075646 L T τ‖))
    (h : ∀ τ, w137641 τ → HasSum (fun T => c T * w075646 L T τ) 0) : c = 0 := by
  set a : (w574215 g → ℤ) → ℂ := fun T => c T * w075646 L T (w244943 L 0) with ha
  have hsa : Summable fun T => ‖a T‖ := hs _ (w045435 L 0)
  have w579418 : ∀ x, HasSum (fun T => a T * w840104 T x) 0 := by
    intro x
    have e : (fun T => c T * w075646 L T (w244943 L x)) =
        fun T => a T * w840104 T x := by
      funext T
      rw [w016831 hL, ha, mul_assoc]
    have := h _ (w045435 L x)
    rwa [e] at this
  have hnorm : ∀ (k : w574215 g → ℤ) (x : w574215 g → ℝ), ‖w840104 k x‖ = 1 := by
    intro k x
    have : 2 * Real.pi * I * ∑ p, (k p : ℂ) * (x p : ℂ) =
        ((2 * Real.pi * ∑ p, (k p : ℝ) * x p : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [w840104, this, Complex.norm_exp_ofReal_mul_I]
  set B : Set (w574215 g → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 with hB
  have hBc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : ∀ k : w574215 g → ℤ, Continuous (w840104 k) := by
    intro k
    unfold w840104
    fun_prop
  funext T'
  let F : (w574215 g → ℤ) → (w574215 g → ℝ) → ℂ :=
    fun T x => a T * w840104 (T - T') x
  have hsplit : ∀ T x, w840104 (T - T') x = w840104 T x * w840104 (-T') x := by
    intro T x
    rw [w840104, w840104, w840104, ← Complex.exp_add]
    congr 1
    simp only [Pi.sub_apply, Pi.neg_apply, Int.cast_sub, Int.cast_neg]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hint : ∀ T, MeasureTheory.Integrable (F T) (MeasureTheory.volume.restrict B) := by
    intro T
    exact ((continuous_const.mul (hcont _)).continuousOn).integrableOn_compact hBc
  have hsum : Summable fun T => ∫ x in B, ‖F T x‖ := by
    have : ∀ T, (∫ x in B, ‖F T x‖) = ‖a T‖ * (MeasureTheory.volume.restrict B).real Set.univ := by
      intro T
      simp only [F, norm_mul, hnorm, mul_one]
      rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
    simp_rw [this]
    exact hsa.mul_right _
  have key := MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum
  have hlhs : ∑' T, ∫ x in B, F T x = a T' := by
    have : ∀ T, (∫ x in B, F T x) = if T = T' then a T' else 0 := by
      intro T
      simp only [F]
      rw [MeasureTheory.integral_const_mul, hB, w424916]
      by_cases hT : T = T'
      · simp [hT]
      · simp [hT, sub_eq_zero]
    simp_rw [this]
    simp
  have hrhs : ∫ x in B, ∑' T, F T x = 0 := by
    have : ∀ x, ∑' T, F T x = 0 := by
      intro x
      simp only [F, hsplit, ← mul_assoc]
      rw [tsum_mul_right, (w579418 x).tsum_eq, zero_mul]
    simp [this]
  have w404379 : a T' = 0 := by rw [← hlhs, key, hrhs]
  have w713276 : w075646 L T' (w244943 L 0) ≠ 0 := Complex.exp_ne_zero _
  simpa [ha, w713276] using w404379

end w115111

end w439130.w611278
