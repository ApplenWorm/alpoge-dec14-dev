import P.M27288
import P.M46058

open w403962.w732699
namespace w595962

open MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : w544855 g k ⊤} {ψ : ι → w340506 (Fin g) →
    ℂ} {E : w340506 (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem w770821 {t : ℝ} (h : w547856 Ω t E)
    (a v : w340506 (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      w244397 (t * ((w903786 a.1 + s • w903786 v.1) ⬝ᵥ
        (w635763 Ω a + s • w635763 Ω v))) * f (w635763 Ω a + s • w635763 Ω v) :=
    (w230902.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, w489543, w731808, Prod.fst_add, Prod.smul_fst, w897630,
    w985513] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem w497280 {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i,
      T' l (some i) = β * T l (some i) + γ i * T l none) :
    w368697 T' = (α * β ^ g) • w368697 T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i =>
    T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans
        (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [w368697, e₁, det_mul_row, e₂, det_mul_row]
  simp [w368697, mul_assoc]

theorem w993661 [Fintype ι] (h : ∀ l, w547856 Ω q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) :
      ∑ l, eval (ψ · a) (pderiv l Q) * w789767 ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [w789767, zero, mul_comm] using e
  · have e := w080072 (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (w770821 (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem w290643 {α : Type} [Fintype α] {φ : α → ι → w340506 (Fin g) → ℂ} (h : ∀ u l,
    w547856 Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : w789767 (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u,
      w u l * w789767 (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (w770821 (h u l) a _).hasDerivAt.const_mul
      (w u l)).deriv

theorem w223958 (h : ∀ l, w547856 Ω q (ψ l))
    (hE : w547856 Ω q' E) (a) :
    w368697 (w789767 (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • w368697 (w789767 ψ a) := by
  rw [pow_succ']
  refine w497280 (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((w770821 (h l) a _).hasDerivAt.fun_mul
    (w770821 hE a _).hasDerivAt).deriv.trans ?_
  simp only [w789767, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem w447718 (h : w021954 Ω) (a : w340506 (Fin g)) (i : Fin g)
    (b : v892385 (Fin g) N) :
    HasDerivAt (fun s : ℝ => v779970 N Ω (a + (0, Pi.single i s)) b)
      (2 * Real.pi * Complex.I * v761929 N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * v761929 N Ω a b none) 0 := by
  have d := (w642243 (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add
    (w040172 (w680086 b) a : ℂ))).fun_mul
    (w234976 h (a + w680086 b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : w903786 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [w903786, Pi.single_apply]
      split_ifs <;> simp
    simp only [v779970, v761929, of_apply, w767398, Option.elim, one_mul, ← tsum_mul_left,
      ← w928827]
    refine tsum_congr fun l => congrArg w244397 ?_
    simp only [w040172, Prod.fst_add, Prod.snd_add, add_zero, w897630, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [v761929, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [w767398, w767398]
    simp only [Option.elim, one_mul]
    ring

theorem w796392 (h : w021954 Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    w368697 (w789767 (fun b x => v779970 N Ω ((N : ℝ) • x) b) a) = c • v466447 N Ω
      ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero
      (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    w497280 (T := v761929 N Ω ((N : ℝ) • a)) (γ := fun i =>
      N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using w447718 h ((N : ℝ) • a) i b)
      ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) :
    (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [w789767, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem w340832 (N₀ : N ≠ 0) (hN : Even N) :
    ∃ e : v892385 (Fin g) 2 → v892385 (Fin g) N, ∀ b,
    w680086 (e b) = w680086 b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [w680086, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem w117025 (N₀ : N ≠ 0) (hN : Even N) : v924004 g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := w340832 (g := g) N₀ hN
  refine w157150 g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [v761929, submatrix_apply, of_apply, Function.comp_apply, he]

theorem w323216 (h : w021954 Ω) (N₀ : N ≠ 0) (hN : Even N)
    {a a' : w340506 (Fin g)} {c : ℂ}
    (e : v779970 N Ω a = c • v779970 N Ω a') : ∃ l, a = a' + w099752 l := by
  obtain ⟨f, hf⟩ := w340832 (g := g) N₀ hN
  have key (x : w340506 (Fin g)) (b) :
    w456002 2 Ω ((2 : ℝ)⁻¹ • x) b = v779970 N Ω x (f b) := by
    rw [w944069 h, hf, w456002, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.w013624 (a := (2 : ℝ)⁻¹ • a) (a' :=
    (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [w896139, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add,
    smul_inv_smul₀ two_ne_zero]

end w595962
