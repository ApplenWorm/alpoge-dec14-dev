import P.M98518

noncomputable section
namespace w439130.D

section w206673
variable {R σ : Type} [CommRing R]

theorem w877881 (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem w069832 {M : Type} [AddCommMonoid M] {w : σ → M} {φ ψ : MvPolynomial σ R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  have hmem : φ - ψ ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.sub_mem _ ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m φ).2 hφ)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m ψ).2 hψ)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem w309998 {M : Type} [AddCommMonoid M] {w : σ → M} {φ : MvPolynomial σ R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) : (-φ).IsWeightedHomogeneous w m := by
  have hmem : -φ ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.neg_mem _ ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m φ).2 hφ)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem w706588 {M : Type} [AddCommMonoid M] {w : σ → M} {ι : Type} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) {m : M} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  have hmem : ∑ i ∈ s, φ i ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.sum_mem _ fun i hi => (MvPolynomial.mem_weightedHomogeneousSubmodule R w m (φ i)).2 (h i hi)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem w814287 {w : σ → ℤ} {φ : MvPolynomial σ R} {n : ℤ}
    (h : φ.IsWeightedHomogeneous w n) (i : σ) :
    (MvPolynomial.pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

end w206673

variable {K : Type} [Field K]

theorem w196061 (p : ℕ) (u : w101995 K) :
    w519127 p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) u := by
  simp [w519127]

theorem w674130 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : w101995 K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) n) :
    (w519127 p K u).IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) (n - a) := by
  have e0 : ((w231367 a p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = a := by simp [w231367, w850106]
  have e1 : ((w231367 a p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * a := by simp [w231367, w850106]
  have h0 := w814287 hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := w814287 hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (w231367 a p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [w196061]
  refine w069832 h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem w795574 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g u : w101995 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) e) (j : ℕ) :
    (v424999 (w519127 p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (a : ℤ)) := by
  induction j with
  | zero =>
    have h := w674130 (K := K) hp a hu
    show (w519127 p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := w674130 hp a hg
    have h1 := hg.mul (w674130 hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (w231367 a p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * w519127 p K (v424999 (w519127 p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : w101995 K) * (w519127 p K g * v424999 (w519127 p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine w069832 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem w115468 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g w579066 u : w101995 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) eg)
    (hw : w579066.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) e) :
    (proj p (w519127 p K) g w579066 u).IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine w706588 _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((w309998 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (w231367 a p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (w795574 hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

theorem w911351 : w620066 := by
  intro p _ K _ _ a eg e g w579066 u hg hw hu
  exact w115468 (Fact.out : p.Prime).one_lt.le a hg hw hu

end w439130.D
