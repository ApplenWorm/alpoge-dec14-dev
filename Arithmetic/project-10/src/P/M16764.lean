module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w473124 {p : ℕ} (hp : p.Prime) (k : ℕ) {y : ℤ}
    (hy : ¬ (p : ℤ) ∣ y) : IsUnit (y : ZMod (p ^ k)) := by
  have hcop : IsCoprime y ((p : ℤ) ^ k) :=
    (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hy).symm.pow_right
  obtain ⟨u, v, huv⟩ := hcop
  have h0 : (((p : ℤ) ^ k : ℤ) : ZMod (p ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact dvd_rfl
  refine IsUnit.of_mul_eq_one (u : ZMod (p ^ k)) ?_
  have := congrArg (fun t : ℤ => (t : ZMod (p ^ k))) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, h0, mul_zero, add_zero] at this
  rw [mul_comm]; exact this

theorem w701861 : w944073 := by
  intro N p k hp w237598 γ hγ
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set a : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with ha
  set b : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hb
  set c : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hc
  set d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hd
  have w557112 : a * d - b * c = 1 := by
    have := γ.2; rw [Matrix.det_fin_two] at this; exact this
  have w291209 : (N : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hpc : (p : ℤ) ∣ c := (Int.natCast_dvd_natCast.mpr w237598).trans w291209
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpa : ¬ (p : ℤ) ∣ a := fun h => w903077.not_dvd_one (by
    rw [← w557112]; exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right hpc _))
  have hpd : ¬ (p : ℤ) ∣ d := fun h => w903077.not_dvd_one (by
    rw [← w557112]; exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right hpc _))
  have hx : ∀ i : ℤ, IsUnit ((a + i * c : ℤ) : ZMod (p ^ k)) := fun i =>
    w473124 hp k fun h => hpa (by
      have := dvd_sub h (dvd_mul_of_dvd_right hpc i); simpa using this)
  let r : Fin (p ^ k) → Fin (p ^ k) := fun i =>
    ⟨(((a + (i : ℕ) * c : ℤ) : ZMod (p ^ k))⁻¹ * ((b + (i : ℕ) * d : ℤ) : ZMod (p ^ k))).val,
      ZMod.val_lt _⟩
  have hr : ∀ i : Fin (p ^ k), ((a + (i : ℕ) * c : ℤ) : ZMod (p ^ k)) * (((r i : ℕ) : ℤ) : ZMod (p ^ k)) =
      ((b + (i : ℕ) * d : ℤ) : ZMod (p ^ k)) := by
    intro i
    simp only [r, Int.cast_natCast, ZMod.natCast_zmod_val, ← mul_assoc]
    rw [ZMod.mul_inv_of_unit _ (by exact_mod_cast hx (i : ℕ)), one_mul]
  have w651455 : Function.Injective r := by
    intro i i' hii
    have h1 := hr i
    have h2 := hr i'
    rw [hii] at h1
    have hu : IsUnit ((d - ((r i' : ℕ) : ℤ) * c : ℤ) : ZMod (p ^ k)) :=
      w473124 hp k fun h => hpd (by
        have := dvd_add h (dvd_mul_of_dvd_right hpc ((r i' : ℕ) : ℤ)); simpa using this)
    have key : (((i : ℕ) : ℤ) : ZMod (p ^ k)) * ((d - ((r i' : ℕ) : ℤ) * c : ℤ) : ZMod (p ^ k)) =
        (((i' : ℕ) : ℤ) : ZMod (p ^ k)) * ((d - ((r i' : ℕ) : ℤ) * c : ℤ) : ZMod (p ^ k)) := by
      push_cast at h1 h2 ⊢
      linear_combination h2 - h1
    have := hu.mul_left_injective key
    push_cast at this
    apply Fin.ext
    have h3 := congrArg ZMod.val this
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i'.2] at h3
  have hdvd : ∀ i : Fin (p ^ k), (p : ℤ) ^ k ∣
      b + (i : ℕ) * d - (a + (i : ℕ) * c) * ((r i : ℕ) : ℤ) := by
    intro i
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (b + (i : ℕ) * d - (a + (i : ℕ) * c) * ((r i : ℕ) : ℤ)) (p ^ k)).mp (by
        have h := hr i; push_cast at h ⊢; linear_combination -h)
    simpa using this
  choose e he using hdvd
  let δ : Fin (p ^ k) → SL(2, ℤ) := fun i =>
    ⟨!![a + (i : ℕ) * c, e i; (p : ℤ) ^ k * c, d - ((r i : ℕ) : ℤ) * c], by
      rw [Matrix.det_fin_two_of]
      have := he i
      linear_combination w557112 + c * this⟩
  refine ⟨Equiv.ofBijective r w651455.bijective_of_finite, δ, fun i => ⟨?_, ?_⟩⟩
  · have hc0 : (c : ZMod N) = 0 := Gamma0_mem.mp hγ
    have w342205 : (a : ZMod N) * d - b * c = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod N) w557112
    have hm : ((δ i * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![a + (i : ℕ) * c, e i; (p : ℤ) ^ k * c, d - ((r i : ℕ) : ℤ) * c] * !![d, -b; -c, a] := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rw [Gamma1_mem, hm]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · linear_combination w342205 + (b + ((i : ℕ) : ZMod N) * d - (e i : ZMod N)) * hc0
    · linear_combination w342205 + (b - (p : ZMod N) ^ k * b - ((r i : ℕ) : ZMod N) * a) * hc0
    · linear_combination ((p : ZMod N) ^ k * d - d + ((r i : ℕ) : ZMod N) * c) * hc0
  · have := he i
    have w418518 : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] := Matrix.eta_fin_two _
    change !![1, ((i : ℕ) : ℤ); 0, (p : ℤ) ^ k] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      !![a + (i : ℕ) * c, e i; (p : ℤ) ^ k * c, d - ((r i : ℕ) : ℤ) * c] *
        !![1, ((r i : ℕ) : ℤ); 0, (p : ℤ) ^ k]
    rw [w418518, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;>
      first | ring1 | linear_combination this

end w387988
