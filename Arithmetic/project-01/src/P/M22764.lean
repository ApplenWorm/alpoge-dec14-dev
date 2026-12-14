import P.M73876
import P.M65134

noncomputable section

open Metric

namespace w439130.w772194.v795747.w991441

open w439130.w772194.w243892 w439130.w772194.v795747.w834107

variable {N n R P : ℕ}

private theorem w201680 (v : v506607 n) : w142498 v = (star v ⬝ᵥ v).re := by
  simp only [w142498, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem w194870 (v : v506607 N) : star v ⬝ᵥ v = (w142498 v : ℂ) := by
  simp only [w142498, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

theorem w347061 (M : Matrix (Fin n) (Fin n) ℂ) (w : v506607 n) :
    w142498 (M.mulVec w) = w098123 (M.conjTranspose * M) w := by
  rw [w201680, w098123, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

theorem w337009 (s : Matrix (Fin R) (Fin n) ℂ) (h : Matrix (Fin R) (Fin R) ℂ)
    (w : v506607 n) : w098123 (s.conjTranspose * h * s) w = w098123 h (s.mulVec w) := by
  simp only [w098123]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem w639061 (y V : v506607 N) (l : Fin N) :
    w892567 y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (w142498 y : ℂ)) := by
  simp only [w892567, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem w751652 {y : v506607 N} (hy : y ≠ 0) (l : Fin N) : w892567 y l ⬝ᵥ y = 0 := by
  have hm : (w142498 y : ℂ) ≠ 0 := by exact_mod_cast (w584023 hy).ne'
  rw [w639061, w194870, div_self hm, mul_one, sub_self]

private theorem w966501 {y : v506607 N} (hy : y ≠ 0) (V : v506607 N) :
    w189011 y V = (∑ l, ‖w892567 y l ⬝ᵥ V‖ ^ 2) / w142498 y := by
  have hm := w584023 hy
  have w171211 : (w142498 y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖w892567 y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (w142498 V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (w142498 y : ℂ) := by
    rw [← w194870 V]
    push_cast
    simp_rw [w639061, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (w142498 y : ℂ) := w194870 y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (w142498 y : ℂ))) *
        (V l - y l * (p / (w142498 y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (w142498 y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (w142498 y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (w142498 y : ℂ)) * (p / (w142498 y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have w401429 : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [w401429]
    field_simp
    ring
  have w415429 : (∑ l, ‖w892567 y l ⬝ᵥ V‖ ^ 2 : ℝ) = w142498 V - ‖star y ⬝ᵥ V‖ ^ 2 / w142498 y := by
    exact_mod_cast key
  rw [w415429, w189011]
  field_simp

theorem w737334 {K : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N) (u : Fin K → ℂ)
    (b : Fin K → v506607 R) : v279246 σ y (∑ a, u a • b a) = ∑ a, u a • v279246 σ y (b a) := by
  funext l
  simp only [v279246, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem w212046 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N) (i : Fin R) :
    v279246 σ y (Pi.single i 1) = fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [v279246, Pi.single_apply]

theorem w909421 {k m : ℕ} {v : Fin k → v506607 m} {L : Fin k → v506607 m}
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem w491058 {C : Pair N n} {T : ℝ} {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R}
    {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.v359387 (X z) (c z) :=
  ⟨(hX.1 z hz).1, w909421 (hX.1 z hz).2⟩

theorem w378073 (hPL : w245994) {C : Pair N n} {T : ℝ} {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R}
    {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (i : Fin C.R) : ∃ a₀ : ℂ, (fun a => MvPolynomial.eval (X z) (C.value i a)) =
      a₀ • C.v157218 (X z) (c z) 0 + ∑ k, v812463 C.value L X z i k • v279246 C.value (X z) (c z k) ∧
      (fun l => MvPolynomial.eval (X z) (C.field i l)) =
      a₀ • X z + ∑ k, v812463 C.value L X z i k • v279246 C.field (X z) (c z k) := by
  have w637352 := (hX.1 z hz).2
  obtain ⟨a₀, a, w573381, hf⟩ := ((hPL N n C (X z) (hX.1 z hz).1).2.1 (c z) (w491058 hX hz)).1
    (Pi.single i 1)
  have ha : ∀ k, a k = v812463 C.value L X z i k := by
    intro k
    have h1 := congrArg (fun v => L z k.succ ⬝ᵥ v) w573381
    have h2 : ∀ j, L z k.succ ⬝ᵥ v279246 C.value (X z) (c z j) = if k = j then 1 else 0 := fun j => by
      simpa [Pair.v157218, Fin.succ_inj] using w637352 k.succ j.succ
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, h2, w637352 k.succ 0, w212046] at h1
    simpa [v812463, Fin.succ_ne_zero] using h1.symm
  refine ⟨a₀, ?_, ?_⟩
  · rw [← w212046, w573381]
    simp only [ha]
  · rw [← w212046, hf]
    simp only [ha]

theorem w708238 (hPL : w245994) {C : Pair N n} {T : ℝ} {X : ℂ → v506607 N}
    {c : ℂ → Fin n → v506607 C.R} {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ζ : v506607 N} (hζ : ζ ⬝ᵥ X z = 0) :
    (fun i => ζ ⬝ᵥ fun l => MvPolynomial.eval (X z) (C.field i l)) =
      (v812463 C.value L X z).mulVec fun k => ζ ⬝ᵥ v279246 C.field (X z) (c z k) := by
  funext i
  obtain ⟨a₀, -, hf⟩ := w378073 hPL hX hz i
  show _ = ∑ k, v812463 C.value L X z i k * (ζ ⬝ᵥ v279246 C.field (X z) (c z k))
  rw [hf, dotProduct_add, dotProduct_smul, hζ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem w502214 (hPL : w245994) {C : Pair N n} {T : ℝ} {X : ℂ → v506607 N}
    {c : ℂ → Fin n → v506607 C.R} {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : v506607 C.P}
    (hξ : (ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.euler a)) = 0) :
    (fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.value i a)) =
      (v812463 C.value L X z).mulVec fun k => ξ ⬝ᵥ v279246 C.value (X z) (c z k) := by
  funext i
  obtain ⟨a₀, w573381, -⟩ := w378073 hPL hX hz i
  show _ = ∑ k, v812463 C.value L X z i k * (ξ ⬝ᵥ v279246 C.value (X z) (c z k))
  have h0 : C.v157218 (X z) (c z) 0 = fun a => MvPolynomial.eval (X z) (C.euler a) := rfl
  rw [w573381, dotProduct_add, dotProduct_smul, h0, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem w848773 {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → v506607 C.R) (z : ℂ)
    (y ζ : v506607 N) : (fun j => ζ ⬝ᵥ v279246 C.field y (w291105 U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ζ ⬝ᵥ v279246 C.field y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ζ ⬝ᵥ v279246 C.field y (c z a))
  simp only [w291105, w737334, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem w679398 {C : Pair N n} {X : ℂ → v506607 N} {z : ℂ} (w966046 : X z ≠ 0)
    (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → v506607 C.R) :
    ∑ j, w189011 (X z) (v279246 C.field (X z) (w291105 U c z j)) =
      (∑ l, w142498 ((Matrix.of (U z)).mulVec fun a => w892567 (X z) l ⬝ᵥ v279246 C.field (X z) (c z a))) /
        w142498 (X z) := by
  simp_rw [w966501 w966046, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← w848773]
  rfl

private theorem w518966 (hPL : w245994) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R}
    {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (l : Fin N) :
    w098123 (Matrix.of (w364656 C.value h L X z)) (fun a => w892567 (X z) l ⬝ᵥ v279246 C.field (X z) (c z a)) =
      w098123 (w782822.w177019 h (X z)) fun i => w892567 (X z) l ⬝ᵥ fun k =>
        MvPolynomial.eval (X z) (C.field i k) := by
  rw [w708238 hPL hX hz (w751652 (hX.1 z hz).1.1 l)]
  exact w337009 _ _ _

theorem w088494 (hPL : w245994) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R} {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, w142498 (X z) ^ β * w098123 (Matrix.of (w364656 C.value h L X z)) w ≤
      w142498 ((Matrix.of (U z)).mulVec w)) :
    w142498 (X z) ^ β * v668546 C.field h (X z) ≤ ∑ j, w189011 (X z) (v279246 C.field (X z) (w291105 U c z j)) := by
  have w966046 := (hX.1 z hz).1.1
  rw [w679398 w966046, v668546, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (w584023 w966046).le
  rw [← w518966 hPL h hX hz l]
  exact hle _

theorem w219326 (hPL : w245994) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R} {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (w959747 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (w364656 C.value h L X z)) :
    ∑ j, w189011 (X z) (v279246 C.field (X z) (w291105 U c z j)) = v668546 C.field h (X z) := by
  rw [w679398 (hX.1 z hz).1.1, v668546]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w347061, w959747, w518966 hPL h hX hz l]

end w439130.w772194.v795747.w991441
