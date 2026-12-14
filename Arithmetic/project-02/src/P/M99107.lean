import P.M84505

noncomputable section
namespace w439130.v240138.w692647
open w563048.V WithZero w285463 w285463.v861911 w285463.v296206 w478512
open scoped Classical

namespace w471630
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [w523590 K L] (x : v921748 K L)

theorem w442114 {f : L} (h : x.1 f ≤ 1) (n : ℕ) : x.ev (f ^ n) = x.ev f ^ n := by
  obtain ⟨φ, e⟩ := x.w465004
  exact (e (⟨f, h⟩ ^ n)).symm.trans ((map_pow φ _ n).trans (congrArg (· ^ n) (e ⟨f, h⟩)))

theorem w706310 {d : Derivation K L L} (d0 : d ≠ 0) {τ u : L} (hτ : x.v121985 τ = 1) (hu : x.v121985 u = 1) :
    x.1 (d τ / d u) ≤ 1 ∧ x.ev (d τ / d u) = x.ev (τ / u) := by
  obtain ⟨u0, w012213⟩ := w495545 x hu
  obtain ⟨du, w810002⟩ := w985506 d0 x hu
  have w247127 : x.1 (τ / u) ≤ 1 := by
    rw [map_div₀, (w495545 x hτ).2, w012213]
    exact div_self_le_one _
  have e : d τ / d u = τ / u + u * (d (τ / u) / d u) := by
    have : d τ = d (τ / u * u) := by rw [div_mul_cancel₀ _ u0]
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ du, mul_div_assoc]
  have s : x.1 (u * (d (τ / u) / d u)) < 1 := by
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ((x.v456744 u0).1 (by omega)) ?_
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 du)), w810002]
    exact w910817 d x w247127
  rw [e, x.w265443 w247127 s.le, (x.w406644 s.le).2 s, add_zero]
  exact ⟨x.1.map_add_le w247127 s.le, rfl⟩

theorem w442916 {n : ℕ} {A : Fin n → L} {a : Fin n → K} (h : w781595 x.1.valuationSubring A a) {i : Fin n}
    (hi : ∀ i', x.1.valuationSubring.valuation (A i') ≤ x.1.valuationSubring.valuation (A i)) :
    ∃ μ, x.1 (μ * A i) = 1 ∧ ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := by
  obtain ⟨a0, μ, hμ⟩ := h
  have q := x.1.isEquiv_valuation_valuationSubring
  have k : ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := fun i' =>
    have := q.lt_one_iff_lt_one.2 (hμ i')
    ⟨w308372 x this, x.w362701 this⟩
  obtain ⟨i', h'⟩ := Function.ne_iff.1 a0
  refine ⟨μ, le_antisymm (k i).1 ?_, k⟩
  have : 1 ≤ x.1 (μ * A i') := not_lt.1 fun c => h' ((k i').2.symm.trans ((x.w406644 c.le).2 c))
  refine this.trans ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl ((q _ _).2 (hi i'))

end w471630
open w471630

theorem w990938 (_h : w936603) : w692647.w521506 := by
  intro K L _ _ _ _ _ _ Φ d S x τ a b hτ ⟨t0, i₀, j₀, hi, hj, e⟩ w425014 w744003
  obtain ⟨μ, μ1, hμ⟩ := w442916 x w425014 hi
  obtain ⟨ν, w450665, hν⟩ := w442916 x w744003 hj
  have d0 : d ≠ 0 := fun c => t0 (by simp [c])
  have w095620 : ν ≠ 0 := fun c => by simp [c] at w450665
  rw [← map_pow, ← map_mul] at e
  have e' := x.1.isEquiv_valuation_valuationSubring.eq_iff.2 e
  have one : x.1 (d τ ^ Φ.k * μ / ν) = 1 := by
    have : x.1 (d τ ^ Φ.k * μ / ν) * x.1 (ν * S.B j₀) = 1 := by
      rw [← map_mul, ← mul_assoc, div_mul_cancel₀ _ w095620, mul_right_comm, map_mul, ← e', ← map_mul, mul_comm, μ1]
    rwa [w450665, mul_one] at this
  refine ⟨x.ev (d τ ^ Φ.k * μ / ν), fun c => ((x.w406644 one.le).1 c).ne one, ?_⟩
  rintro u β hu ⟨i, a0, w104601⟩
  refine ⟨i, fun j => ⟨_, (w104601 j).2, ?_⟩⟩
  obtain ⟨r, w485201⟩ := w706310 x d0 hτ hu
  have du := (w985506 d0 x hu).1
  have p1 : x.1 (d u ^ Φ.k * S.B j / S.A i * (μ * S.A i)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (w104601 j).1 (hμ i).1
  have p2 : x.1 ((d τ / d u) ^ Φ.k) ≤ 1 := by rw [map_pow]; exact pow_le_one' r _
  rw [← (hν j).2, ← (hμ i).2, ← w485201, ← w442114 x r, ← x.w254328 one.le (hν j).1, ← x.w254328 (w104601 j).1 (hμ i).1,
    ← x.w254328 p1 p2]
  congr 1
  rw [div_pow]
  field_simp

end w439130.v240138.w692647
