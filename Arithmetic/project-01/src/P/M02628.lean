import P.M17601

noncomputable section

namespace w439130.w611278.Dual

open AlgebraicGeometry NumberField w681870 w217432 v790910 w123946

namespace w503450

def w755290 : w340002 := Classical.choose (IsAlgClosed.exists_pow_nat_eq (28 : w340002) (by norm_num : 0 < 3))

theorem w187156 : w755290 ^ 3 = 28 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (28 : w340002) (by norm_num : 0 < 3))

abbrev w684520 : w870640 := IntermediateField.adjoin ℚ {w755290}

instance : NumberField w684520 where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic w755290).isIntegral

def v371670 : w684520 := ⟨w755290, IntermediateField.mem_adjoin_simple_self ℚ w755290⟩

theorem w358075 : v371670 ^ 3 = 28 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact w187156.trans (map_ofNat (algebraMap w684520 w340002) 28).symm

def w871079 : 𝓞 w684520 :=
  ⟨v371670, by
    refine IsIntegral.of_pow (by norm_num : 0 < 3) ?_
    rw [w358075]
    have w809874 := (28 : 𝓞 w684520).isIntegral_coe
    rwa [map_ofNat] at w809874⟩

theorem w863319 : w871079 ^ 3 = 28 := by
  apply RingOfIntegers.ext
  push_cast
  exact w358075

def w819115 : WeierstrassCurve.Projective (𝓞 w684520) := ⟨w871079, 0, 1, 0, 0⟩

theorem w411889 : w819115.Δ = 1 := by
  have h := w863319
  simp only [w819115, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination h

def w272781 : WeierstrassCurve.Projective w684520 :=
  w819115.map (algebraMap (𝓞 w684520) w684520)

instance : w272781.IsElliptic :=
  ⟨by rw [w272781, WeierstrassCurve.map_Δ, w411889, map_one]; exact isUnit_one⟩

end w503450

open w503450 in
theorem w712294 : w503450 := by
  intro hUp w598609 w080602 w128825 w655511 w627014 w849866 g
  obtain ⟨E, c, hdim, hc⟩ := w655511 w080602 w128825 w684520 w272781
  have hE : w531524 (⟨E.X, E.grp, E.proper, E.integral⟩ : w864268 w684520) :=
    w849866 w627014 w684520 w819115 E c (by rw [w411889]; exact isUnit_one)
      (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have key (n : ℕ) : ∃ B : w864268 w684520, B.dim = n ∧ w531524 B := by
    induction n with
    | zero => exact (w598609 w684520).1
    | succ n ih =>
      obtain ⟨B, hB, w536209⟩ := ih
      obtain ⟨C, hC, w906346⟩ := (w598609 w684520).2 B _ w536209 hE
      exact ⟨C, hC.trans (by rw [hB]; exact congrArg (n + ·) hdim), w906346⟩
  obtain ⟨A, hA, w106705⟩ := key g
  refine ⟨w684520, inferInstance, A, hA, fun L _ _ a => ?_⟩
  obtain ⟨A', ψ, hψ, 𝒩, w610743⟩ := hUp w684520 L a A w106705
  exact ⟨A', ψ, 𝒩, hψ, w610743⟩

end w439130.w611278.Dual
