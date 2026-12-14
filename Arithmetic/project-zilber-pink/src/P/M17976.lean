import P.M78536
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ w223361 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem w211988 {X Y : Matrix ι ι ℝ} (h : v708981 X = v708981 Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem w023002 {X : ℕ → Matrix ι ι ℤ} (h : ∀ K, 0 < K → w687699 K (X K) = 1) : w943200 fun K => w871141 (X K) - 1 :=
  (w138995 (B := fun _ => 1) fun K hK => w545402.2 ((h K hK).trans (map_one _).symm)).congr fun _ _ => by
    rw [← map_one w871141]; rfl
theorem w943200.v159054 {X : ℕ → Matrix ρ ρ ℂ} (h : w943200 X) : w943200 fun K => w932147 (X K) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨w932147 Z, by ext; simp [e, w932147, w646542, trace, Finset.mul_sum]⟩⟩
theorem w614787 (D : w194980 Ω χ J Θ) (D' : w194980 Ω χ' J' w223361) (h : w568688 Ω σ Θ w223361 u) {π : Matrix ι ι ℂ}
    (w889891 : w488775 fun _ => π) (h1 : π * π = π) (h2 : πᵀ * w871141 Ω = w871141 Ω * π) (h3 : π * v708981 J = v708981 J * π) :
    ∃ (π' : Matrix ι ι ℂ) (A A' : Matrix ι ι ℤ) (d : ℕ), 0 < d ∧ Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω ∧ w093127 A * J = J * w093127 A ∧
      A'ᵀ * Ω * A' = ((d : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → w217210 N (u N * A) (A' * u N)) ∧
      π + π - 1 = (d : ℂ)⁻¹ • w871141 A ∧ π' + π' - 1 = (d : ℂ)⁻¹ • w871141 A' ∧ (w488775 fun _ => π') ∧ π' * π' = π' ∧
      π'ᵀ * w871141 Ω = w871141 Ω * π' ∧ π' * v708981 J' = v708981 J' * π' ∧ (w943200 fun K => w871141 (u K) * π - π' * w871141 (u K)) ∧
      π'.trace = π.trace ∧ ∀ X : Matrix ι ι ℂ, (w488775 fun _ => X) → (w943200 fun K => X * w871141 (u K)) → X = 0 := by
  have w747348 : w488775 fun _ : ℕ => (1 : Matrix ι ι ℂ) := by simpa using w741317 fun _ => (1 : Matrix ι ι ℤ)
  obtain ⟨d, hd, hA⟩ := (w889891.add w889891).v121055 w747348
  obtain ⟨A, hA⟩ := hA 0
  replace hA : w871141 A = (d : ℂ) • (π + π - 1) := hA.symm
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω := w484738 (by
    rw [map_mul, map_mul, w425287, hA, w946478]
    simp only [transpose_smul, transpose_sub, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul,
      h2, one_mul]
    simp only [mul_sub, mul_add, mul_assoc, h1, mul_one]
    push_cast; module)
  have a2 : w093127 A * J = J * w093127 A := w211988 (by
    simp only [map_mul, w779682, hA, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_sub, mul_add, h3, one_mul, mul_one])
  obtain ⟨A', a3, link, w560602⟩ := v233583 D D D' D' h h hd a1 a2
  obtain ⟨w, -, hw⟩ := h.v308409 D'
  have w585824 : w943200 fun K => w871141 (u K) * w871141 (w K) - 1 :=
    (w023002 fun K hK => (map_mul _ _ _).trans (hw K hK).2).congr fun _ _ => by rw [map_mul]
  have w413722 : w943200 fun K => w871141 (w K) * w871141 (u K) - 1 :=
    (w023002 fun K hK => (map_mul _ _ _).trans (hw K hK).1).congr fun _ _ => by rw [map_mul]
  have can : ∀ X : Matrix ι ι ℂ, (w488775 fun _ => X) → (w943200 fun K => X * w871141 (u K)) → X = 0 := fun X a b =>
    (((b.mul (w741317 w)).v121055 (a.w998765 w585824)).congr fun _ _ => by noncomm_ring).v665726
  have sβ := w049528 hd a3
  have cβ : (d : ℂ)⁻¹ • w871141 A' * v708981 J' = v708981 J' * (d : ℂ)⁻¹ • w871141 A' := by
    rw [smul_mul_assoc, mul_smul_comm, ← w779682, ← map_mul, ← map_mul, w560602]
  have w591022 := (w741317 fun _ => A').v964276 hd
  have e₁ : w943200 fun K => w871141 (u K) * (π + π - 1) - (d : ℂ)⁻¹ • w871141 A' * w871141 (u K) :=
    ((w138995 link).v964276 hd).congr fun K _ => by
      rw [← inv_smul_smul₀ h0 (π + π - 1), ← hA, w110250, w110250, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  refine ⟨((2 : ℕ) : ℂ)⁻¹ • (1 + (d : ℂ)⁻¹ • w871141 A'), A, A', d, hd, a1, a2, a3, link, by rw [hA, inv_smul_smul₀ h0], ?_⟩
  generalize (d : ℂ)⁻¹ • w871141 A' = β at *
  have w452491 : β * β = 1 := sub_eq_zero.1 (can _ ((w591022.mul w591022).v121055 w747348)
    (((w591022.w998765 e₁).add (e₁.mul ((w889891.add w889891).v121055 w747348))).v480196.congr fun K _ => by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h1, mul_one, one_mul]; abel))
  have w327383 : βᵀ * w871141 Ω = w871141 Ω * β := by rw [← mul_one (βᵀ * _), ← w452491, ← mul_assoc, sβ]
  have w238862 := (w747348.add w591022).v964276 two_pos
  have e : w943200 fun K => w871141 (u K) * π - ((2 : ℕ) : ℂ)⁻¹ • (1 + β) * w871141 (u K) := (e₁.v964276 two_pos).congr fun K _ => by
    simp only [smul_mul_assoc, mul_sub, mul_add, add_mul, mul_one, one_mul, Nat.cast_ofNat]; module
  refine ⟨by simp only [Nat.cast_ofNat]; module, w238862, ?_, ?_, ?_, e, ?_, can⟩
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, w452491, Nat.cast_ofNat]; module
  · simp only [transpose_smul, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one,
      one_mul, w327383]
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, cβ]
  · generalize ((2 : ℕ) : ℂ)⁻¹ • (1 + β) = π' at *
    have := ((((w889891.w998765 w413722).v121055 (e.mul (w741317 w))).v121055 (w238862.w998765 w585824)).v159054.congr (X' := fun _ => w932147 (π' - π))
      fun K _ => by
        ext
        simp only [w932147, of_apply, mul_sub, sub_mul, trace_sub, mul_one, mul_assoc, trace_mul_comm (w871141 (u K))]
        ring).v665726
    exact sub_eq_zero.1 ((trace_sub _ _).symm.trans (congrFun (congrFun this ()) ()))
theorem w056506 {R : Type} [Ring R] {p r : R} (h1 : p * p = p) (h2 : p * r * p = 0) :
    (1 - r - (1 + r) * (p + p - 1)) * ((p + p - 1) * (1 + r)) + (4 : ℕ) • ((1 - p) * r) =
      (1 - p) * ((2 : ℕ) • ((1 - r * p) * ((p + p - 1) * (1 + r))) + (4 : ℕ) • r) * (1 - p) := by
  have a1 : ∀ z, p * (p * z) = p * z := fun z => by rw [← mul_assoc, h1]
  have a2 : ∀ z, p * (r * (p * z)) = 0 := fun z => by rw [← mul_assoc, ← mul_assoc, h2, zero_mul]
  have a3 : p * (r * p) = 0 := by rw [← mul_assoc, h2]
  simp only [smul_mul_assoc, mul_smul_comm, zero_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, h1, a1, a2, a3, mul_zero]
  abel
def w909851 {R : Type} [CommRing R] (ι : Type) [DecidableEq ι] (μ : Matrix ρ ρ R) : Matrix (ι × ρ) (ι × ρ) R :=
  Matrix.of fun p q => if p.1 = q.1 then μ q.2 p.2 else 0
omit [DecidableEq ρ] in
theorem w714309 {R : Type} [CommRing R] (X : Matrix ι ρ R) (μ : Matrix ρ ρ R) : w427383 (X * μ) = w909851 ι μ * w427383 X := by
  ext ⟨i, j⟩ k; simp [w427383, w909851, mul_apply, Fintype.sum_prod_type, mul_comm]
theorem w206404 {R : Type} [CommRing R] (X : Matrix ι ι R) (μ : Matrix ρ ρ R) : w909851 ι μ * w236842 ρ X = w236842 ρ X * w909851 ι μ := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [w236842, w909851, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_comm]
omit [DecidableEq ι] in
theorem w049976 {R : Type} [CommRing R] (X : Matrix ι ι R) (Y : Matrix ι ρ R) : w236842 ρ X * w427383 Y = w427383 (X * Y) := by
  ext ⟨i, j⟩ k; simp [w236842, w427383, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
omit [DecidableEq ι] [DecidableEq ρ] in
theorem w305027 {R : Type} [CommRing R] (X Y : Matrix ι ρ R) : (w427383 X)ᵀ * w427383 Y = w932147 (Xᵀ * Y) := by
  ext; simp [w427383, w932147, mul_apply, trace, Fintype.sum_prod_type_right]
theorem w830114 (D : w194980 Ω χ J Θ) (D' : w194980 Ω χ' J' w223361) (S : w428393 Ω σ Θ w223361 u κ) (l : w325772 Ω σ Θ w223361 u κ v v' s s' B C)
    (w830936 : w178482 v) (w197432 : w178482 v') {π : Matrix (ι × ρ) (ι × ρ) ℂ} (w889891 : w488775 fun _ => π) (h1 : π * π = π)
    (h2 : πᵀ * w236842 ρ (w871141 Ω) = w236842 ρ (w871141 Ω) * π) (h3 : π * w236842 ρ (v708981 J) = w236842 ρ (v708981 J) * π) (h4 : π * w427383 v = w427383 v) :
    ∃ (π' : Matrix (ι × ρ) (ι × ρ) ℂ) (b₀ : Matrix ι ρ ℂ), (w488775 fun _ => π') ∧ (w488775 fun _ => b₀) ∧ π' * π' = π' ∧
      π'ᵀ * w236842 ρ (w871141 Ω) = w236842 ρ (w871141 Ω) * π' ∧ π' * w236842 ρ (v708981 J') = w236842 ρ (v708981 J') * π' ∧
      (w943200 fun K => w236842 ρ (w871141 (u K)) * π - π' * w236842 ρ (w871141 (u K))) ∧ π'.trace = π.trace ∧ w427383 b₀ = (1 - π') * w427383 v' ∧
      (w943200 fun K => w427383 b₀ - (1 - π') * w427383 (w646542 (B K))) ∧ ∀ μ : Matrix ρ ρ ℤ, μ.IsSymm → π * w909851 ι (w646542 μ) * π = 0 →
        (s * w646542 μ).trace = 0 → π' * w909851 ι (w646542 μ) * π' = 0 ∧
          w943200 fun K => w932147 ((s' - w646542 (C K) + b₀ᵀ * w871141 Ω * (v' - w646542 (B K))) * w646542 μ) := by
  obtain ⟨π', A, A', d, hd, a1, a2, a3, link, hγ, hβ, w238862, p1, p2, w042049, e, w182631, can⟩ :=
    w614787 D.pow D'.pow S.h.pow w889891 h1 (by rwa [w435620]) (by rwa [w573015])
  simp only [w435620, w573015] at p2 w042049 e can
  choose! k hk using fun K (hK : 0 < K) => w405044 σ hK
  have w277002 : ∀ {a b : Type}, w488775 fun _ : ℕ => (0 : Matrix a b ℂ) := ⟨1, one_pos, fun _ => ⟨0, by ext; simp [w646542]⟩⟩
  have w747348 : w488775 fun _ : ℕ => (1 : Matrix (ι × ρ) (ι × ρ) ℂ) := by simpa using w741317 fun _ => (1 : Matrix (ι × ρ) _ ℤ)
  have m1 : w646542 (1 : Matrix ρ ρ ℤ) = 1 := map_one w871141
  have vp : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), w427383 (X * w646542 (1 + μ)) = (1 + w909851 ι (w646542 μ)) * w427383 X := fun X μ => by
    rw [w612702, m1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← w714309]; rfl
  have w951490 : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), w427383 (X * w646542 (1 - μ)) = (1 - w909851 ι (w646542 μ)) * w427383 X := fun X μ => by
    rw [w067803, m1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← w714309]; rfl
  have tr : ∀ (X : Matrix ρ ρ ℂ) (μ : Matrix ρ ρ ℤ), μ.IsSymm → w932147 ((w646542 (1 + μ))ᵀ * X * w646542 (1 + μ)) =
      w932147 ((w646542 (1 - μ))ᵀ * X * w646542 (1 - μ)) + (4 : ℂ) • w932147 (X * w646542 μ) := fun X μ h => by
    ext
    simp only [← w999007, transpose_add, transpose_sub, transpose_one, h.eq, w612702, w067803, m1, w932147, of_apply, add_mul,
      mul_add, sub_mul, mul_sub, one_mul, mul_one, trace_add, trace_sub, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      trace_mul_comm (w646542 μ) X]
    ring
  have w517237 : ∀ {X : Matrix ι ρ ℂ} (μ : Matrix ρ ρ ℤ), w178482 X → w178482 (w427383 (X * w646542 μ)) := fun μ h p _ => by
    simp [w427383, mul_apply, w646542, h _]
  have main := fun (μ : Matrix ρ ρ ℤ) (hμ : μ.IsSymm) (h5 : π * w909851 ι (w646542 μ) * π = 0) (w911673 : (s * w646542 μ).trace = 0) =>
    w225939 D.pow D.pow D'.pow D'.pow S.h.pow S.h.pow S.v.pow S.v.pow S.w939029 hd a1 a2 a3 link hγ hβ (w517237 _ w197432) (w517237 _ w830936)
      (w517237 _ w197432) w277002 w277002 (by
        rw [vp, w951490, add_zero, ← h4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1
        simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, h1, h5]; abel)
      (fun m => by
        rw [tr s μ hμ, show w932147 (s * w646542 μ) = 0 by ext; exact w911673]; simp) hk (l.pull (1 + μ)).pow (l.pull (1 - μ)).pow
      fun _ => rfl
  have w575353 : w909851 ι (w646542 (0 : Matrix ρ ρ ℤ)) = 0 := by ext; simp [w909851, w646542]
  have w011396 : ∀ (X : Matrix ι ρ ℤ) (μ : Matrix ρ ρ ℤ), w646542 (w427383 (X * μ)) = w427383 (w646542 X * w646542 μ) := fun X μ => by rw [← w110250]; rfl
  have ε : w943200 fun K => (1 - π') * w427383 v' - (1 - π') * w427383 (w646542 (B K)) :=
    ((main 0 isSymm_zero (by simp [w575353]) (by simp [w646542])).1.v964276 two_pos).congr fun K _ => by
      simp only [m1, Matrix.mul_one, show w646542 (w427383 (B K)) = w427383 (w646542 (B K)) from rfl, add_zero, sub_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.sub_mul, Matrix.add_mul,
        Nat.cast_ofNat]
      module
  have w128421 := w563182 ε ((w747348.v121055 w238862).mul (w569865 fun K => w427383 (B K)))
  obtain ⟨b₀, hb⟩ : ∃ b₀, w427383 b₀ = (1 - π') * w427383 v' := ⟨Matrix.of fun i j => ((1 - π') * w427383 v' : Matrix _ Unit ℂ) (i, j) (), rfl⟩
  refine ⟨π', b₀, w238862, (hb ▸ w128421).w942729 (fun i j => (i, j)) fun _ _ => (), p1, p2, w042049, e, w182631, hb, hb ▸ ε,
    fun μ hμ h5 w911673 => ?_⟩
  have w595790 : w488775 fun _ : ℕ => w909851 ι (w646542 μ) := ⟨1, one_pos, fun _ => ⟨w909851 ι μ, by ext; simp [w909851, w646542]⟩⟩
  have q : π' * w909851 ι (w646542 μ) * π' = 0 := can _ ((w238862.mul w595790).mul w238862)
    ((((e.mul w595790).mul w889891).add ((w238862.mul w595790).w998765 e)).v480196.congr fun K _ => by
      rw [sub_mul, sub_mul, mul_assoc _ π, mul_assoc _ _ π, h5, mul_assoc π' (w236842 _ _), ← w206404]
      noncomm_ring)
  have w604354 : (w909851 ι (w646542 μ))ᵀ * w236842 ρ (w871141 Ω) = w236842 ρ (w871141 Ω) * w909851 ι (w646542 μ) := by
    rw [← w206404]; congr 1; ext p q; simp [w909851, w646542, eq_comm, hμ.apply p.2 q.2]
  have w635820 : w488775 fun _ : ℕ => w236842 ρ (w871141 Ω) := by simpa only [w435620] using w741317 fun _ => w236842 ρ Ω
  have bN := ((w747348.v121055 (w595790.mul w238862)).mul (((w238862.add w238862).v121055 w747348).mul (w747348.add w595790))).v298397 fun _ => 2
  have w534402 := ((main μ hμ h5 w911673).2.v964276 two_pos).congr (X' := fun K => _) fun K _ =>
    (show ∀ X : Matrix Unit Unit ℂ, X = ((2 : ℕ) : ℂ)⁻¹ • (X + Xᵀ) from fun X => by ext; simp; ring) _
  refine ⟨q, (((((w128421.T.mul w635820).mul (bN.add (w595790.v298397 fun _ => 4))).w998765 ε).v121055 w534402).v964276 four_pos).congr fun K _ => ?_⟩
  have w882505 : ∀ ν : Matrix ρ ρ ℤ, w646542 (w932147 (νᵀ * C K * ν)) = w932147 ((w646542 ν)ᵀ * w646542 (C K) * w646542 ν) := fun ν => by
    rw [← w999007, ← w110250, ← w110250]; ext; simp [w932147, w646542, trace]
  have t1 : w932147 ((s' - w646542 (C K) + b₀ᵀ * w871141 Ω * (v' - w646542 (B K))) * w646542 μ) = w932147 (s' * w646542 μ) - w932147 (w646542 (C K) * w646542 μ) +
      (w427383 b₀)ᵀ * w236842 ρ (w871141 Ω) * w909851 ι (w646542 μ) * (w427383 v' - w427383 (w646542 (B K))) := by
    rw [Matrix.mul_assoc (_ * _) (w909851 _ _), show w427383 v' - w427383 (w646542 (B K)) = w427383 (v' - w646542 (B K)) from rfl, ← w714309,
      Matrix.mul_assoc (w427383 b₀)ᵀ, w049976, w305027]
    ext; simp [w932147, add_mul, sub_mul, Matrix.mul_assoc]
  rw [t1, hb, w011396, w011396, vp, vp, w951490, w882505, w882505, tr _ _ hμ, tr _ _ hμ, w435620, ← Matrix.mul_sub, ← Matrix.mul_sub]
  have t2 := w056506 p1 q
  generalize w909851 ι (w646542 μ) = r at *
  generalize w236842 ρ (w871141 Ω) = O at *
  generalize w427383 v' - w427383 (w646542 (B K)) = W
  have c1 : ((1 - π') * w427383 v')ᵀ * O = (w427383 v')ᵀ * O * (1 - π') := by
    simp only [transpose_mul, transpose_sub, transpose_one, Matrix.mul_assoc, sub_mul, mul_sub, p2, one_mul, mul_one]
  have c2 : ((1 - r) * w427383 v' - (π' + π' - 1) * ((1 + r) * w427383 v'))ᵀ * O =
      (w427383 v')ᵀ * O * (1 - r - (1 + r) * (π' + π' - 1)) := by
    have w137531 : ∀ z : Matrix _ (ι × ρ) ℂ, rᵀ * (O * z) = O * (r * z) := fun z => by rw [← mul_assoc, w604354, mul_assoc]
    rw [← Matrix.mul_assoc (_ - 1), ← Matrix.sub_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp only [transpose_mul, transpose_sub, transpose_add, transpose_one, mul_assoc, sub_mul, mul_sub, add_mul, mul_add,
      p2, w604354, w137531, one_mul, mul_one]
    abel
  have w823203 := congrArg (fun z => (w427383 v')ᵀ * O * z * W) t2
  rw [c1, c2]
  generalize π' + π' - 1 = β at *
  generalize 1 + r = r₁ at *
  generalize 1 - r - r₁ * β = a at *
  generalize 1 - π' = n at *
  generalize 1 - r * π' = z at *
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_zero,
    Nat.cast_ofNat, Int.cast_ofNat] at w823203 ⊢
  linear_combination (norm := module) (1 / 4 : ℂ) • w823203

end w810138.w994896
