module

public import P.M66101
public import P.M44702
public import P.M89714
public import P.M51188
public import P.M59365

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335.w978459

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w290026 (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem w726071 (τ : Type) [Fintype τ] {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _α : τ, a ^ 2) = a * Real.sqrt (Fintype.card τ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg a), Real.sqrt_sq ha, mul_comm]

theorem w302201 {w : w178017} {sc : w816080} (hT : w648824.w841544 sc) {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
    {P : τ → w189047} {e : ℕ} {D R o ε : ℝ} (N : ℕ) (s : v568754 w sc h η P (fun _ => 2 ^ e) D R o ε) (hε0 : 0 ≤ ε)
    (hq : Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.w514595 sc Q ((P α).w321324 h η)))
    (J : ∀ α, w.w514595 sc (2 ^ e) ((P α).w321324 h η)) (X : w131897 → ∀ _k : τ × Fin N, ZMod (2 ^ e)) (hX : w369767 X) :
    dist ((w695718.w545507 N s.y).Y X) (w.w300709 N J fun k ω => X ω k) ≤
      (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  have w404670 : 0 ≤ 2 / sc.T := div_nonneg (by norm_num) (by linarith [sc.w487912])
  have w365556 : w623087 (w889322.v361912 fun α => (J α).tow223076.tow889322) (w889322.v361912 fun α => (s.ζ α).tow889322)
      (2 / sc.T * Real.sqrt (Fintype.card τ)) := by
    have := w623087.v361912 fun α => (w046837.w298961 hT hq (hQ α) (s.ζ α) (J α)).2
    rwa [w726071 τ w404670] at this
  let V : w131897 → Fin N → ∀ α : τ, ZMod (2 ^ e) := fun o i α => X o (α, i)
  have hV : w369767 V :=
    w723595 (w018798 N (q := fun _ : τ => 2 ^ e)) _
      (w723595 (v477383.w546029 (w695718.w778611 N τ (2 ^ e))) X hX)
  have h1 : dist ((w889322.v361912 fun _ : Fin N => s.y).Y V)
      ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (s.ζ α).tow889322).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    w623087.v361912 (fun _ : Fin N => s.w305471) V hV
  have h2 : dist ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (J α).tow223076.tow889322).Y V)
      ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (s.ζ α).tow889322).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (2 / sc.T * Real.sqrt (Fintype.card τ)) ^ 2) :=
    w623087.v361912 (fun _ : Fin N => w365556) V hV
  have h3 := v468098.w167928.w265235.w063303 (q := fun _ : τ => 2 ^ e) N J X hX
  rw [w290026 N _ hε0] at h1
  rw [w290026 N _ w404670] at h2
  change dist ((w889322.v361912 fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((w889322.v361912 fun _ : Fin N => s.y).Y V)
    ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (s.ζ α).tow889322).Y V)
    ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (J α).tow223076.tow889322).Y V)
  rw [dist_comm ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (s.ζ α).tow889322).Y V)] at ht
  have e' : (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + 2 / sc.T * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e']
  exact ht.trans (add_le_add h1 h2)

end w920300.v599355.w134335.w978459
