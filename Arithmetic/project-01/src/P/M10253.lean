module
public import P.M09499

noncomputable section
namespace w439130.w611278.w681870.w217716.w039529.w406793
open Polynomial IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring K)

private theorem w280025 : ∃ (V k k' : Type) (_ : CommRing V) (_ : Field k) (_ : Field k') (_ : Algebra k k')
    (i : V →+* F) (r : V →+* k) (r' : O →+* k'), Function.Surjective r ∧
    (∀ a, O.valuation (algebraMap F K (i a)) ≤ 1 ∧ (r a = 0 → O.valuation (algebraMap F K (i a)) < 1)) ∧
    (∀ p : F[X], (∀ n, O.valuation (algebraMap F K (p.coeff n)) ≤ 1) → ∃ P : V[X], P.map i = p) ∧
    (∀ x : O, (O.valuation x < 1 ↔ r' x = 0) ∧ (O.valuation x = 1 ↔ r' x ≠ 0)) ∧
    ∀ (P : V[X]) (x : O), ∃ y : O, aeval (x : K) (P.map i) = y ∧ aeval (r' x) (P.map r) = r' y := by
  let V := O.comap (algebraMap F K)
  let j : V →+* O := ((algebraMap F K).comp V.subtype).codRestrict O fun a => a.2
  have val : ∀ x : O, (O.valuation x < 1 ↔ residue O x = 0) := fun x => by
    rw [residue_eq_zero_iff, O.valuation_lt_one_iff]
  have : IsLocalHom j := ⟨fun a ha => by
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have e : algebraMap F K a * b = 1 := congrArg Subtype.val hb
    have a₀ : (a : F) ≠ 0 := fun z => by simp [z] at e
    refine .of_mul_eq_one ⟨(a : F)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ a₀))
    rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_right e]
    exact b.2⟩
  let _ := (ResidueField.map j).toAlgebra
  refine ⟨V, ResidueField V, ResidueField O, inferInstance, inferInstance, inferInstance, inferInstance, V.subtype,
    residue V, residue O, residue_surjective, fun a => ⟨O.valuation_le_one (j a), fun h => (val (j a)).2 ?_⟩,
    fun p hp => ?_, fun x => ⟨val x, ?_⟩, fun P x => ⟨P.eval₂ j x, ?_, ?_⟩⟩
  · rw [← ResidueField.map_residue, h, map_zero]
  · exact (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, (O.valuation_le_one_iff _).1 (hp n)⟩, rfl⟩)
  · rw [Ne, ← val, not_lt]
    exact ⟨Eq.ge, (O.valuation_le_one x).antisymm⟩
  · rw [aeval_def, eval₂_map]
    exact (hom_eval₂ P j O.subtype x).symm
  · rw [aeval_def, eval₂_map, hom_eval₂]
    rfl

private theorem w414807 {θ : K} {g : F[X]} (hg : g.Monic) (hi : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1)
    (h : aeval θ g = 0) : θ ∈ O := by
  obtain ⟨q, hq, -, hm⟩ := lifts_and_degree_eq_and_monic (f := algebraMap O K) ((lifts_iff_coeff_lifts _).2 fun n =>
    ⟨⟨_, (O.valuation_le_one_iff _).1 (hi n)⟩, (coeff_map _ _).symm⟩) (hg.map (algebraMap F K))
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (x := θ)
    ⟨q, hm, by rw [← eval_map, hq, eval_map_algebraMap, h]⟩
  exact y.2

public theorem w321703 : w446477 := by
  intro F K _ _ _ O π θ g hπ w573381 hg hi h₀ h₁ h hh hl
  obtain ⟨V, k, k', _, _, _, _, i, r, r', w020667, le, lift, val, ev⟩ := w280025 (F := F) O
  lift θ to O using w414807 O hg hi h₀
  obtain ⟨⟨G, rfl⟩, H, rfl⟩ := And.intro (lift g hi) (lift h hh)
  obtain ⟨⟨y, e₁, e₂⟩, ⟨y', e₃, e₄⟩, z, e₅, e₆⟩ := And.intro (ev G θ) (And.intro (ev G.derivative θ) (ev H θ))
  obtain rfl : y = 0 := Subtype.ext (e₁.symm.trans h₀)
  obtain ⟨ψ, hψ⟩ := minpoly.dvd k _ (e₂.trans (map_zero _))
  obtain ⟨a, ha⟩ := minpoly.dvd k _ (e₆.trans ((val z).1.1 (e₅ ▸ hl)))
  obtain ⟨⟨Ψ, rfl⟩, A, rfl⟩ := And.intro (map_surjective r w020667 ψ) (map_surjective r w020667 a)
  obtain ⟨t, e₇, e₈⟩ := ev Ψ θ
  have π₀ : algebraMap F K π ≠ 0 := (_root_.map_ne_zero _).2 hπ
  refine ⟨Ψ.map i, C π⁻¹ * (Ψ * H - G * A).map i, fun n => coeff_map i n ▸ (le _).1, fun n => ?_, ?_, ?_⟩
  · rw [coeff_C_mul, coeff_map, map_mul, map_mul, map_inv₀, map_inv₀]
    refine inv_mul_le_one_of_le₀ (w573381 _ ((le _).2 ?_)) zero_le
    rw [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hψ, ha, mul_left_comm, ← mul_assoc,
      sub_self, coeff_zero]
  · rw [e₇, (val t).2, ← e₈]
    intro e
    rw [derivative_map, e₃, (val y').2, ← e₄, ← derivative_map, hψ] at h₁
    simp [e, -derivative_map] at h₁
  · simp only [Polynomial.map_sub, Polynomial.map_mul, map_mul, map_sub, h₀, aeval_C, map_inv₀, zero_mul, sub_zero,
      mul_inv_cancel_left₀ π₀]

public theorem w201708 : w828600 := by
  intro F K _ _ _ O θ g hg hi h₀ h₁ gen x hx
  obtain ⟨V, k, k', _, _, _, _, i, r, r', w020667, le, lift, val, ev⟩ := w280025 (F := F) O
  lift θ to O using w414807 O hg hi h₀
  obtain ⟨h, t, hh, ht, t₁, e⟩ := gen x hx
  lift x to O using hx
  obtain ⟨⟨G, rfl⟩, ⟨H, rfl⟩, T, rfl⟩ := And.intro (lift g hi) (And.intro (lift h hh) (lift t ht))
  obtain ⟨⟨y, e₁, e₂⟩, ⟨y', e₃, e₄⟩, ⟨z, e₅, e₆⟩, u, e₇, e₈⟩ :=
    And.intro (ev G θ) (And.intro (ev G.derivative θ) (And.intro (ev H θ) (ev T θ)))
  obtain rfl : y = 0 := Subtype.ext (e₁.symm.trans h₀)
  rw [derivative_map, e₃, (val y').2, ← e₄, ← derivative_map] at h₁
  rw [map_zero] at e₂
  have int : IsIntegral k (r' θ) := IsAlgebraic.isIntegral ⟨_, fun z => by simp [z] at h₁, e₂⟩
  have sep : IsSeparable k (r' θ) := (separable_iff_derivative_ne_zero (minpoly.irreducible int)).2 fun z => by
    obtain ⟨ψ, hψ⟩ := minpoly.dvd k _ e₂
    simp [hψ, z] at h₁
  have mem : ∀ P : k[X], aeval (r' θ) P ∈ separableClosure k k' := fun P =>
    Algebra.adjoin_le (S := (separableClosure k k').toSubalgebra) (Set.singleton_subset_iff.2 sep)
      (aeval_mem_adjoin_singleton k _)
  rw [e₇, (val u).2] at t₁
  rw [e₅, e₇] at e
  have w986635 : IsSeparable k (r' x) := by
    rw [(eq_div_iff t₁).2 ((map_mul r' x u).symm.trans (congrArg r' (Subtype.ext e : x * u = z))), ← e₆, ← e₈]
    exact div_mem (mem _) (mem _)
  obtain ⟨Q, hQ⟩ := map_surjective r w020667 (minpoly k (r' x))
  obtain ⟨⟨a, a₁, a₂⟩, b, b₁, b₂⟩ := And.intro (ev Q x) (ev Q.derivative x)
  refine ⟨Q.map i, fun n => coeff_map i n ▸ (le _).1, ?_, ?_⟩
  · rw [a₁, (val a).1, ← a₂, hQ, minpoly.aeval]
  · rw [derivative_map, b₁, (val b).2, ← b₂, ← derivative_map, hQ]
    exact Separable.aeval_derivative_ne_zero w986635 (minpoly.aeval k _)

end w439130.w611278.w681870.w217716.w039529.w406793
