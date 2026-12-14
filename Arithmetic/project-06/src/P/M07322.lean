module
public import P.M78551
public import P.M43155
public import P.M29212
public import P.M91905
public import P.M76427
public import P.M37124
public import P.M56969
public import P.M42481

@[expose] public section


namespace w387988.v752461

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def w551513 (k p : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℤ) else 0

private lemma w097636 (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = cexp (2 * π * Complex.I * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

private lemma w121043 {k : ℕ} (hk : 3 ≤ k) (w053627 : Even k) (c : ℤ)
    (hc : -(2 * k / bernoulli k : ℂ) = c) (p : ℕ) (hp : 0 < p) :
    w166815 p 0 (fun τ => ModularForm.E hk τ)
      (PowerSeries.map (Int.castRingHom ℂ) (w551513 k p c)) := by
  intro τ
  set T := Function.Periodic.qParam p τ
  set q := cexp (2 * π * Complex.I * τ)
  have hs := EisensteinSeries.summable_sigma_mul_cexp_pow (by omega : 1 ≤ k) τ
  have w107972 : ModularForm.E hk τ =
      1 + c * ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n := by
    rw [EisensteinSeries.q_expansion_bernoulli hk w053627 τ]
    simp_rw [zpow_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n),
      hs.tsum_eq_zero_add, ← hc]
    simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]
    ring
  have hsum : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) +
      c * ((ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n)) (ModularForm.E hk τ) := by
    rw [w107972]
    exact (hasSum_ite_eq 0 (1 : ℂ)).add (hs.hasSum.mul_left _)
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b h => by
    simpa [hp.ne'] using h
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) (w551513 k p c)) =
        if m = 0 then 1
        else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℂ) else 0 := by
    simp only [w551513, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  simp only [pow_zero, one_mul]
  rw [← (hinj).hasSum_iff]
  · convert hsum using 1
    funext n
    simp only [Function.comp_apply, hcoeff, pow_mul, T, w097636 p hp τ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : p * n ≠ 0 := by positivity
      have h2 : n ≠ 0 := hn.ne'
      simp [h1, h2, Nat.mul_div_cancel_left n hp, q, mul_assoc]
  · intro m hm
    rw [hcoeff]
    have h0 : m ≠ 0 := fun h => hm ⟨0, by simp [h]⟩
    have hd : ¬ p ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [h0, hd]

private lemma w788614 (k p : ℕ) (c : ℤ) :
    PowerSeries.constantCoeff (w551513 k p c) = 1 := by
  simp [w551513]

private lemma w717766 (p : ℕ) (hp : 0 < p) :
    ∃ A : PowerSeries ℂ, PowerSeries.constantCoeff A = 1 ∧
      w166815 p p (fun τ => (ModularForm.discriminant τ)⁻¹ * ModularForm.E₄ τ *
        ModularForm.E₆ τ) A := by
  have w207071 : bernoulli 4 = -1 / 30 := by decide +kernel
  have w788767 : bernoulli 6 = 1 / 42 := by decide +kernel
  have h₄ : w166815 p 0 (fun τ => ModularForm.E₄ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (w551513 4 p 240)) :=
    w121043 (by norm_num) ⟨2, rfl⟩ 240 (by rw [w207071]; norm_num) p hp
  have h₆ : w166815 p 0 (fun τ => ModularForm.E₆ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (w551513 6 p (-504))) :=
    w121043 (by norm_num) ⟨3, rfl⟩ (-504) (by rw [w788767]; norm_num) p hp
  obtain ⟨d, w579870, hd⟩ := w131095 p hp
  refine ⟨_, ?_, (hd.mul hp h₄).mul hp h₆⟩
  rw [map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, w579870,
    w788614, map_one, mul_one]

private lemma w359775 (p : ℕ) [Fact (1 < p)] : (-1 : ZMod p).val + 1 = p := by
  have : Fact (1 < p) := ⟨(w571196 p).one_lt⟩
  rw [ZMod.neg_val, ZMod.val_one]
  simp only [one_ne_zero, ↓reduceIte]
  have := (w571196 p).one_lt
  omega

private lemma w002437 (p : ℕ) [Fact (1 < p)] (s : ZMod p) :
    PowerSeries.coeff 0 (w265690 p ![s, -1]) = 1 / 12 := by
  have h := w359775 p
  have ha : (-1 : ZMod p).val ≠ 0 := by
    have := (w571196 p).two_le
    omega
  simp [w265690, w619015, ha]

private lemma w363620 (p : ℕ) [Fact (1 < p)] (hp : 3 ≤ p) (s : ZMod p) :
    PowerSeries.coeff 1 (w265690 p ![s, -1]) = w996617 p ^ s.val := by
  have h := w359775 p
  have h1 : ¬ (-1 : ZMod p).val ∣ 1 := fun hd => by
    have := Nat.le_of_dvd one_pos hd
    omega
  have h2 : p = 1 + (-1 : ZMod p).val := by omega
  have h3 : p + (-1 : ZMod p).val ≠ 1 := by omega
  have h4 : p ≠ 1 := by omega
  simp only [w265690, w619015, PowerSeries.coeff_mk]
  simpa [h1, h3, h4] using fun h' => absurd h2 h'

private lemma w947563 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (w573381 : v ≠ 0)
    (A : PowerSeries ℂ) (hA : w166815 p p (fun τ => (ModularForm.discriminant τ)⁻¹ *
      ModularForm.E₄ τ * ModularForm.E₆ τ) A) :
    w166815 p p (fun τ => (w258430 0 p : ℂ) * w709496 0 p v τ)
      (-(PowerSeries.C (12 * (p : ℂ)) * (A * w265690 p v))) := by
  have hp : 0 < p := (w571196 p).pos
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have w512847 := (w712802 p v w573381).v305283 (-(12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹))
  rw [← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel_right₀ hπ, map_neg, neg_mul] at w512847
  have h := hA.mul hp w512847
  rw [add_zero, mul_neg, mul_left_comm] at h
  intro τ
  convert h τ using 2
  have hΔ := ModularForm.discriminant_ne_zero τ
  simp only [w258430, w709496, w190058, w491752, w717956]
  push_cast
  norm_num
  field_simp
  ring

theorem w471627 : w323510 := by
  intro p _ hp3
  have hp : 0 < p := (w571196 p).pos
  obtain ⟨A, w671926, hA⟩ := w717766 p hp
  have w573381 : ∀ t : ZMod p, (![t, -1] : Fin 2 → ZMod p) ≠ 0 := fun t h => by
    have := congrFun h 1
    simp at this
  have key : ∀ (t : ZMod p) (β : ℕ → ℂ),
      w935909 p p (fun τ => w258430 0 p * w709496 0 p ![t, -1] τ) β →
      β 0 = -p ∧ β 1 = -(12 * p * w996617 p ^ t.val) - PowerSeries.coeff 1 A * p := by
    intro t β hβ
    have hq : w166815 p p (fun τ => (w258430 0 p : ℂ) * w709496 0 p ![t, -1] τ)
        (PowerSeries.mk β) := fun τ => by simpa only [PowerSeries.coeff_mk] using hβ.2 τ
    have e := w166815.v633342 hp hq (w947563 p _ (w573381 t) A hA)
    have c₀ := congrArg (PowerSeries.coeff 0) e
    have c₁ := congrArg (PowerSeries.coeff 1) e
    have w767234 : PowerSeries.coeff 0 A = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, w671926]
    simp only [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_C_mul] at c₀ c₁
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₀
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := 0),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₁
    constructor
    · rw [c₀, w767234, w002437]
      ring
    · rw [c₁]
      simp only [zero_add, w767234, w002437, w363620 p hp3]
      ring
  refine ⟨-12 * p, by have := (w571196 p).ne_zero; omega, ⟨-1, by ring⟩, ?_⟩
  intro s s' β β' hβ hβ'
  obtain ⟨h0, h1⟩ := key s β hβ
  obtain ⟨w918091, w860464⟩ := key s' β' hβ'
  refine ⟨h0.trans w918091.symm, ?_⟩
  rw [h1, w860464]
  push_cast
  ring

end w387988.v752461
