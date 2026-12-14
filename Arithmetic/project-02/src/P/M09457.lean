import P.M31453

noncomputable section
namespace w439130.v240138.w235297
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [Field L] [Algebra K L] {R : Subring K} {f z : L} {p q G : K[X][Y]}

def w238084 (R : Subring K) : Subring K[X][Y] := (mapRingHom (mapRingHom R.subtype)).range

theorem w398948 : p ∈ w238084 R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  refine (lifts_iff_coeff_lifts (f := mapRingHom R.subtype) p).trans (forall_congr' fun i => ?_)
  refine (lifts_iff_coeff_lifts (f := R.subtype) (p.coeff i)).trans (forall_congr' fun j => ?_)
  simp

theorem w991419 (n : ℕ) : (v608009 p).coeff n = derivative (p.coeff n) := by
  rw [v608009, coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro m _ h; simp [coeff_monomial, h]
  · intro h; simp [notMem_support_iff.1 h]

theorem w554586 : v608009 (p + q) = v608009 p + v608009 q := by ext1; simp [w991419]

theorem w240119 : v608009 (p - q) = v608009 p - v608009 q := by ext1; simp [w991419]

theorem w799744 : v608009 (p * q) = v608009 p * q + p * v608009 q := by
  ext1; simp [w991419, coeff_mul, Finset.sum_add_distrib]

theorem w317989 (a : K[X]) : v608009 (C a) = C (derivative a) := by
  ext1 n; rw [w991419, coeff_C, coeff_C]; split_ifs <;> simp

theorem w465203 : v608009 (Y : K[X][Y]) = 0 := by
  ext1 n; rw [w991419, coeff_X]; split_ifs <;> simp

theorem w954481 : derivative (v608009 p) = v608009 (derivative p) := by
  ext1 n; simp [w991419, coeff_derivative]

theorem w039688 (h : p ∈ w238084 R) : v608009 p ∈ w238084 R := w398948.2 fun i j => by
  rw [w991419, coeff_derivative]
  exact mul_mem (w398948.1 h _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem w928994 (h : p ∈ w238084 R) : derivative p ∈ w238084 R := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨derivative q, by simp⟩

theorem w758081 (h : p ∈ w238084 R) : w494919 p ∈ w238084 R :=
  sub_mem (mul_mem (w039688 (w039688 h)) (w928994 (w928994 h))) (pow_mem (w039688 (w928994 h)) _)

theorem w746136 {a : K} (h : a ∈ R) : (C (C a) : K[X][Y]) ∈ w238084 R := ⟨C (C ⟨a, h⟩), by simp⟩

theorem w598701 : (C X : K[X][Y]) ∈ w238084 R := ⟨C X, by simp⟩

theorem w715389 : (Y : K[X][Y]) ∈ w238084 R := ⟨Y, by simp⟩

theorem w008212 (hG : G ∈ w238084 R) (m : G.Monic) (h : G * q ∈ w238084 R) : q ∈ w238084 R := by
  obtain ⟨G', rfl⟩ := hG
  obtain ⟨p', e⟩ := h
  have m' : G'.Monic := (map_injective _ R.subtype_injective).monic_map_iff.2 m
  refine ⟨p' /ₘ G', ?_⟩
  simp only [coe_mapRingHom] at e m ⊢
  rw [map_divByMonic _ m', e, mul_divByMonic_cancel_left _ m]

theorem w510790 (h : p ∈ w238084 R) : aevalAeval f z p ∈ gen R {f, z} := by
  obtain ⟨q, rfl⟩ := h
  induction q using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C a => simpa using w394308 a.2
    | add a b ha hb => simpa using add_mem ha hb
    | monomial n a ih => simpa using mul_mem (w394308 a.2) (pow_mem (w551681 (by simp)) _)
  | add a b ha hb => simpa using add_mem ha hb
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    exact mul_mem ih (w551681 (by simp))

theorem w491206 {y : L} (h : y ∈ gen R {f, z}) : ∃ p ∈ w238084 R, aevalAeval f z p = y := by
  refine (w199476 (C := (w238084 R).map (aevalAeval f z : K[X][Y] →ₐ[K] L).toRingHom)).2 ⟨fun a ha => ?_, ?_⟩ h
  · exact ⟨_, w746136 ha, by simp⟩
  · rintro _ (rfl | rfl)
    · exact ⟨_, w598701, by simp⟩
    · exact ⟨_, w715389, by simp⟩

theorem v113546 (d : Derivation K L L) (p : K[X][Y]) :
    d (aevalAeval f z p) = aevalAeval f z (v608009 p) * d f + aevalAeval f z (derivative p) * d z := by
  induction p using Polynomial.induction_on with
  | C a => simp [w317989]
  | add a b ha hb => simp only [map_add, w554586, ha, hb]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, d.leibniz, ih, w799744 (q := Y), derivative_mul (g := Y), w465203]
    simp only [map_add, map_mul, aevalAeval_Y, smul_eq_mul, derivative_X, map_one, map_zero]
    ring

end w439130.v240138.w235297
