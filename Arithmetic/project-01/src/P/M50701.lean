import P.M32477
import P.M36018
set_option autoImplicit false

namespace w675311.D
open MvPolynomial w341306.w092512
attribute [local irreducible] w141595 w547636 w770926

theorem w544503 : w591775 → w661593 → w627304 → w595090 := by
  intro o sf is s N n d a b K Ω _ _ _ _ _ T F₀ a0 w942729 f₀
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have w222759 := fun F => (o.w547636 s N Ω F).2.1
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have w136914 : ∀ g h : GL (Fin N) Ω, w547636 g.val E = w547636 h.val E → w547636 (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← w222759, e, w222759, Units.mul_inv, (o.w547636 s N Ω E).1]
  let A : Subgroup (GL (Fin N) Ω) := .ofDiv {g | w547636 g.val E = E} ⟨1, (o.w547636 s N Ω E).1⟩ fun g a h b => w136914 g h (Eq.trans a (Eq.symm b))
  have : Finite A := sf s N n d a b Ω E (by rw [hE]; exact ((o.w149801 s N n d a b K F₀).2 Ω _).2 f₀.1)
  obtain ⟨S, hS⟩ : ∃ S : Set (w572068 s N K), ∀ F, F ∈ S ↔ w932775 n d a b T F ∧ ∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = w547636 g.val (map (algebraMap K Ω) F₀) :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  choose! g hg using fun F m => ((hS F).1 m).2
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : w572068 s N K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ S, ∀ σ : Ω ≃ₐ[K] Ω, v182749 σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => w136914 _ _ (by
    have := ((o.w547636 s N Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := w942729 Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (T.finite_toSet.insert _)
  obtain ⟨t, l, f, q⟩ := w973823.fin S g c M fun F m i j i' j' => hM _ (w973823.v957260 (c F m) i j i' j') fun O p σ I => by
    have u := (O.valuation_le_one_iff _).2 (p _ (Set.mem_insert _ _))
    rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')))] at u
    obtain ⟨ζ, e⟩ := is s N n d a b K Ω T F₀ F (g F) O σ (Nat.card A) a0 f₀ ((hS F).1 m).1 (hg F m) (fun t v => p t (Set.mem_insert_of_mem _ v)) I
      (((O.valuation_le_one_iff _).2 (natCast_mem O _)).antisymm u) ((Units.val_pow_eq_pow_val (v182749 σ (g F) * (g F)⁻¹) _).symm.trans
        (congrArg Units.val (show (v182749 σ (g F) * (g F)⁻¹) ^ Nat.card A = 1 from congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, c F m σ⟩ : A))))))
    exact w973823.v343061 e i j i' j'
  refine ⟨f.toFinset, fun F f₁ h₁ => ?_⟩
  have m := (hS F).2 ⟨f₁, h₁⟩
  obtain ⟨F₁, m₁, γ, μ, e⟩ := q F m
  obtain ⟨w456038, -, -, -, w475049⟩ := (o.w547636 s N K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)
  have k : map (algebraMap K Ω) F = C (μ ^ ((s + 1) * d)) * map (algebraMap K Ω) (w547636 γ.val F₁) := by
    rw [w456038, ← ((o.w547636 s N Ω _).2.2.2.1 d (w475049 d ((hS F₁).1 (l m₁)).1.1.w248965)).2.1, hg F m, hg F₁ (l m₁), w222759, e]
  obtain ⟨α, α0⟩ := exists_coeff_ne_zero f₁.1.ne
  have w303567 := congrArg (fun P : w572068 s N Ω => P.coeff α) k
  simp only [coeff_C_mul, coeff_map] at w303567
  have n0 := right_ne_zero_of_mul (w303567.symm.trans_ne ((map_ne_zero _).2 α0))
  rw [← (div_eq_iff n0).2 w303567, ← map_div₀, ← map_C, ← map_mul] at k
  obtain ⟨u, w012213⟩ : ∃ u : Kˣ, F = C (u : K) * w547636 γ.val F₁ := ⟨.mk0 _ (div_ne_zero α0 ((map_ne_zero _).1 n0)), map_injective _ (algebraMap K Ω).injective k⟩
  refine ⟨u⁻¹, γ⁻¹, ?_⟩
  rw [w012213, (o.w547636 s N K _).2.2.1, (o.w547636 s N K F₁).2.1, Units.mul_inv, (o.w547636 s N K F₁).1, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact f.mem_toFinset.2 m₁

end w675311.D
