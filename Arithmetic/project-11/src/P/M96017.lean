import P.M29764
import P.M39600

noncomputable section
namespace w403962.w897473

variable {K : Type} [Field K]

theorem w147091 (p : ℕ) (u : w292256 K) :
    w388448 p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3),
        (1 : Fin 2)) u := by
  simp [w388448]

private theorem w224195 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : w292256 K}
    {n : ℤ} (hu : u.IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ)) n) :
    (w388448 p K u).IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ)) (n - a) := by
  have e0 : (w804696 a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [w804696, w814969]
  have e1 : (w804696 a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [w804696, w814969]
  have h0 := w814287 hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (w814287 hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [w147091]
  refine w069832 h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

private theorem w282451 {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : w292256 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ)) e) (j : ℕ) :
    (w267699 (w388448 p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (w804696 a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [w267699] using w224195 hp a hu
  | succ j ih =>
    have h1 := hg.mul (w224195 hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((w224195 hp a hg).mul ih)
    rw [map_natCast] at h2
    refine w069832 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem w453537 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g w579066 u : w292256 K}
    {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ)) eg)
    (hw : w579066.IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ)) e) :
    (w514587 p (w388448 p K) g w579066 u).IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ))
      (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (w706588 _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((w309998 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (w282451 hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end w403962.w897473
