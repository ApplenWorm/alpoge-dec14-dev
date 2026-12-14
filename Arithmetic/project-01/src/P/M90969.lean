module
public import P.M87002
public import P.M61041

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w046419
open NumberField IsDedekindDomain
open scoped Nat

theorem w833919 : w618542 := by
  intro L K _ _ _ _ g l E w R u D ev hl w815067 hR w000881 w575570 hstab
  classical
  have hmem := w297423 R D hstab
  let w119486 : (Fin g →₀ ℕ) → R → R := fun α r => ⟨w811338 D α r, hmem α r r.2⟩
  have w750829 : ∀ α r, (w119486 α r : K) = w811338 D α r := fun _ _ => rfl
  let fac : (Fin g →₀ ℕ) → L := fun α => (l : L) ^ (2 * α.degree) / ∏ j, ((α j)! : L)
  have w737676 : ∀ α : Fin g →₀ ℕ, (∏ j, ((α j)! : L)) ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have w487809 : fac 0 = 1 := by simp [fac]
  have w103175 : ∀ (α : Fin g →₀ ℕ) (p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)), p ∈ Finset.antidiagonal α →
      ((∏ j, (α j).choose (p.1 j) : ℕ) : L) * fac α = fac p.1 * fac p.2 := by
    intro α p hp
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    have key : ∀ j, ((p.1 j + p.2 j).choose (p.1 j) : L) * (((p.1 j)! : L) * ((p.2 j)! : L)) =
        ((p.1 j + p.2 j)! : L) := by
      intro j
      rw [← mul_assoc]
      have := Nat.add_choose_mul_factorial_mul_factorial (p.1 j) (p.2 j)
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this
    have w728137 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) * ((∏ j, ((p.1 j)! : L)) * ∏ j, ((p.2 j)! : L)) =
        ∏ j, ((p.1 j + p.2 j)! : L) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => key j
    have hc0 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have h1 := w737676 p.1
    have h2 := w737676 p.2
    simp only [fac, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_prod]
    rw [← w728137, mul_add, pow_add]
    field_simp
  let w633036 : R → MvPowerSeries (Fin g) L := fun r => fun α => ev (w119486 α r) * fac α
  have w475834 : ∀ r α, MvPowerSeries.coeff α (w633036 r) = ev (w119486 α r) * fac α := fun _ _ => rfl
  let τ : R →+* MvPowerSeries (Fin g) L :=
    { toFun := w633036
      map_one' := by
        refine MvPowerSeries.ext fun α => ?_
        rw [MvPowerSeries.coeff_one, w475834]
        split_ifs with h0
        · subst h0
          have : w119486 0 1 = 1 := Subtype.ext (by simp [w750829, w860315])
          rw [this, map_one, w487809, mul_one]
        · have : w119486 α 1 = 0 :=
            Subtype.ext (by simpa [w750829] using w872556 D (fun j => (D j).map_one_eq_zero) h0)
          rw [this, map_zero, zero_mul]
      map_mul' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (w633036 (r * s)) = MvPowerSeries.coeff α (w633036 r * w633036 s)
        rw [MvPowerSeries.coeff_mul, w475834]
        simp only [w475834]
        have hL : w119486 α (r * s) = ∑ p ∈ Finset.antidiagonal α,
            ((∏ j, (α j).choose (p.1 j) : ℕ) : R) * (w119486 p.1 r * w119486 p.2 s) := by
          apply Subtype.ext
          push_cast
          simpa [w750829] using w453172 L K g D α (r : K) (s : K)
        rw [hL, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [map_mul, map_mul, map_natCast]
        linear_combination (ev (w119486 p.1 r) * ev (w119486 p.2 s)) * w103175 α p hp
      map_zero' := by
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (w633036 0) = _
        rw [w475834]
        have : w119486 α 0 = 0 := Subtype.ext (by simp [w750829])
        rw [this, map_zero, zero_mul, map_zero]
      map_add' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (w633036 (r + s)) = MvPowerSeries.coeff α (w633036 r + w633036 s)
        rw [map_add, w475834, w475834, w475834]
        have : w119486 α (r + s) = w119486 α r + w119486 α s := Subtype.ext (by simp [w750829])
        rw [this, map_add, add_mul] }
  have hcoeff : ∀ r α, MvPowerSeries.coeff α (τ r) = ev (w119486 α r) * fac α := fun _ _ => rfl
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro c h hc
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, MvPowerSeries.coeff_C]
    split_ifs with h0
    · subst h0
      have : w119486 0 ⟨_, h⟩ = ⟨_, h⟩ := Subtype.ext (by simp [w750829, w860315])
      obtain ⟨h', w597734⟩ := hR c hc
      rw [this, w487809, mul_one]
      exact w597734
    · have : w119486 α ⟨_, h⟩ = 0 := Subtype.ext (by
        simpa [w750829] using w872556 D (fun j => (D j).map_algebraMap c) h0)
      rw [this, map_zero, zero_mul]
  · intro i
    have hx : ∀ j k, D k (D j (u i : K)) = 0 := by
      intro j k
      rw [w575570]
      split_ifs <;> simp [Derivation.leibniz_pow, Derivation.map_natCast]
    have hsne : ∀ j : Fin g, (Finsupp.single j 1 : Fin g →₀ ℕ) ≠ 0 := fun j =>
      Finsupp.single_ne_zero.2 one_ne_zero
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    by_cases h0 : α = 0
    · subst h0
      have : w119486 0 (u i) = u i := Subtype.ext (by simp [w750829, w860315])
      rw [this, w487809, if_pos rfl, if_neg (hsne i).symm]
      ring
    by_cases h1 : α.degree = 1
    · obtain ⟨j, rfl⟩ := w610816 h1
      have w916038 : (∏ k, (((Finsupp.single j 1 : Fin g →₀ ℕ) k)! : L)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          rw [Finsupp.single_apply]
          split_ifs <;> simp
      have w596599 : fac (Finsupp.single j 1) = (l : L) ^ 2 := by
        simp only [fac, w916038, Finsupp.degree_single, div_one, mul_one]
      have w571671 : w119486 (Finsupp.single j 1) (u i) = if i = j then (l : R) ^ E else 0 := by
        apply Subtype.ext
        rw [w750829, w767926, w575570]
        split_ifs <;> simp
      rw [w571671, w596599, if_neg h0]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, map_pow, map_natCast]
        ring
      · rw [if_neg hij, if_neg (fun h => hij ((Finsupp.single_left_inj one_ne_zero).1 h).symm), map_zero]
        ring
    · have h2 : 2 ≤ α.degree := by
        have : α.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff _).1 h)
        omega
      have : w119486 α (u i) = 0 := Subtype.ext (by
        simpa [w750829] using w821419 D hx h2)
      have w713276 : α ≠ Finsupp.single i 1 := fun h => h1 (by rw [h, Finsupp.degree_single])
      rw [this, map_zero, zero_mul, if_neg h0, if_neg w713276]
      ring
  · intro r α
    rw [hcoeff, map_mul]
    have hpos : 0 < w.valuation L (∏ j, ((α j)! : L)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (w737676 α))
    calc w.valuation L (ev (w119486 α r)) * w.valuation L (fac α) ≤ 1 * w.valuation L (l : L) ^ α.degree := by
          refine mul_le_mul' (w000881 _) ?_
          simp only [fac, map_div₀]
          exact (div_le_iff₀ hpos).2 (w151017 L g l w hl w815067 α)
      _ = _ := one_mul _

end w439130.w611278.w681870.w046419
