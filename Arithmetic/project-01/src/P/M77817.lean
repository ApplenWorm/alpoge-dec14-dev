import P.M18148
import P.M37412

set_option autoImplicit false
noncomputable section
namespace w675311
open MvPolynomial NumberField Module
open w341306 (v489348 v074912)
open w341306.w651187 (v505362 w133788)

namespace w649674
variable {K : Type} [Field K] {H H' : ℝ} {x : K}

theorem mono (h : v074912 H x) (l : H ≤ H') : v074912 H' x := ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩

theorem ex [NumberField K] (x : K) : ∃ m : ℕ, v074912 m x := by
  obtain ⟨y, w253539, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨B, hB⟩ := (Set.finite_range fun ι : K →+* ℂ => ‖ι x‖).bddAbove
  refine ⟨y.natAbs + ⌈B⌉₊, ⟨y.natAbs, Int.natAbs_pos.2 w253539, Nat.cast_le.2 (Nat.le_add_right _ _), ?_⟩,
    fun ι => (hB ⟨ι, rfl⟩).trans ((Nat.le_ceil B).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with e | e <;> rw [e] at hy
  · rwa [Int.cast_natCast] at hy
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul] at hy
    exact neg_neg ((y.natAbs : K) * x) ▸ hy.neg

theorem all [NumberField K] {σ : Type} (F : MvPolynomial σ K) : ∃ m : ℕ, ∀ α, v074912 (m + 1 : ℕ) (F.coeff α) := by
  choose f hf using ex (K := K)
  refine ⟨F.support.sup (fun α => f (F.coeff α)) + f 0, fun α => mono (hf _) (Nat.cast_le.2 ?_)⟩
  by_cases h : α ∈ F.support
  · have := Finset.le_sup (f := fun α => f (F.coeff α)) h
    omega
  · rw [notMem_support_iff.1 h]
    omega

end w649674

theorem w085992 : v119115 → w391719 → v900284 → ∀ a b, 0 < a → 0 < b → w249689 a b := by
  intro o ge re a b ha hb s N n d r
  have w841755 := o.w547636
  obtain ⟨q, q0, hq⟩ := o.w798208 s N d
  obtain ⟨c₁, h1⟩ := re s N n d a b r ha hb
  choose cf h1 using h1
  obtain ⟨c₂, h2⟩ := ge s N n d a b r (fun c => 2 * cf c + 1) ha hb
  obtain ⟨c₆, w911673⟩ := o.w949426.2 s N d
  obtain ⟨cm, hm⟩ : ∃ cm, ∀ c ≤ c₂, cf c ≤ cm :=
    ⟨(Finset.range (c₂ + 1)).sup cf, fun c h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have w864074 : v505362 fun X => ((c₂ + 1 : ℕ) : ℝ) * ((q : ℝ) * (((c₁ + 1 : ℕ) : ℝ) * X ^ c₁) * X) ^ c₂ :=
    (v505362.const _).mul ((((v505362.const q).mul ((v505362.const _).mul (v505362.v011996.pow c₁))).mul v505362.v011996).pow c₂)
  obtain ⟨c, hc⟩ := (v505362.const c₆).mul (((((v505362.const cm).mul ((v505362.v011996.mul w864074).pow cm)).add (v505362.const 1)).pow 2).pow c₆)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  replace h1 := fun c₀ => h1 c₀ K hr M F
  replace h2 := h2 K hr
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  generalize |(discr K : ℝ)| = Δ at h1 h2 a2 ⊢
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have a3 : (1 : ℝ) ≤ (c₁ + 1 : ℕ) * Δ ^ c₁ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast c₁.succ_pos) (one_le_pow₀ a2)
  obtain ⟨m, ⟨g, t, t0, t1, w583643, sz⟩, w544947⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ (c₁ + 1 : ℕ) * Δ ^ c₁ ∧ w956267 (M * t) 1 g ∧ ∀ α, v074912 (m + 1 : ℕ) ((w547636 g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := w649674.all (w547636 (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, by rwa [Nat.cast_one], fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : w371974 n d a b (w547636 g.val F) := (((o.w149801 s N n d a b K F).1 hF).1 g).1
  obtain ⟨c₀, w702372, h2⟩ := h2 (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) hF' fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := w133788 O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := w583643 O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.w043282 s N n d a b K O F hF.w248965).2.2 (hG O (w133788 O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq n a b K O _ ha v1 hF' f
  obtain ⟨H, H1, w239445⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * cf c₀ + 1) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow (by exact_mod_cast m.succ_pos) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 fun α => w239445 ▸ sz α
  have H0 : 0 ≤ H := by linarith
  have w109557 : 0 ≤ Δ := by linarith
  have w747348 : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ) := by
    have : (t : ℝ) ≤ (c₁ + 1 : ℕ) * (M * Δ) ^ c₁ := t1.trans (by gcongr; exact le_mul_of_one_le_left w109557 a1)
    calc ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) := by push_cast; ring
      _ ≤ _ := by gcongr
  have w583709 : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  replace hc := (hc _ hX).2
  beta_reduce at hc
  have w590009 : (1 : ℝ) ≤ (c₂ + 1 : ℕ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast c₂.succ_pos) (one_le_pow₀ (w583709.trans w747348))
  have w916073 : (c₂ : ℝ) * (((q * (M * t) : ℕ) : ℝ) * Δ) ^ c₂ ≤ (c₂ + 1 : ℕ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ :=
    mul_le_mul (Nat.cast_le.2 c₂.le_succ) (pow_le_pow_left₀ (by linarith) w747348 _) (by positivity) (by positivity)
  generalize ((c₂ + 1 : ℕ) : ℝ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ = Y at hc w590009 w916073
  obtain ⟨g', t', u0, u1, w595825, sz'⟩ := h1 c₀ (Y * H) hM (one_le_mul_of_one_le_of_one_le w590009 H1) hF hG
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((w841755 s N K F).2.2.2.2.2.1 L _).1, (w841755 s N L _).2.1] at this
      exact w649674.mono this (mul_le_mul_of_nonneg_right w916073 H0)⟩
  have w497214 : 1 ≤ M * Δ * Y := one_le_mul_of_one_le_of_one_le hX w590009
  have w352017 : (cf c₀ : ℝ) * (M * Δ * (Y * H)) ^ cf c₀ ≤ cm * (M * Δ * Y) ^ cm * H ^ cf c₀ := by
    rw [← mul_assoc, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (hm _ w702372)) (pow_le_pow_right₀ w497214 (hm _ w702372)) (by positivity) (by positivity)) (by positivity)
  have w752523 : (0 : ℝ) ≤ cm * (M * Δ * Y) ^ cm := by positivity
  generalize (cm : ℝ) * (M * Δ * Y) ^ cm = Z at hc w352017 w752523
  have w780697 : 1 ≤ H ^ cf c₀ := one_le_pow₀ H1
  have le : (m : ℝ) ≤ Z * H ^ cf c₀ := (Nat.le_floor_iff (by positivity)).1 (not_lt.1 (w544947 _ ⟨g', t', u0,
    u1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c₁.le_succ) (by positivity)), w595825, fun α =>
      w649674.mono (sz' α) (w352017.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ (Z + (1 : ℕ)) ^ 2 := by
    rw [pow_succ, mul_comm 2, pow_mul, Nat.cast_succ] at w239445
    rw [Nat.cast_succ, Nat.cast_one]
    generalize H ^ cf c₀ = u at w239445 w780697 le
    have e1 : u * H ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
    have e2 : u ≤ Z + 1 := (le_mul_of_one_le_right (by linarith) H1).trans e1
    have := mul_le_mul e2 e1 (by positivity) (by linarith)
    nlinarith
  obtain ⟨w, w579066, -, hT⟩ := (w911673 K (w547636 g.val F) _ hF'.w248965 (le_trans (by exact_mod_cast m.succ_pos) fin)).2 hF.pos fun α => w649674.mono (sz α) fin
  have w247127 : (w : K) ≠ 0 := Nat.cast_ne_zero.2 w579066.ne'
  rw [← ((w841755 s N K _).2.2.2.1 d hF.w248965).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ w247127, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ w247127, one_smul, Units.inv_mul]⟩, fun α => w102184.mono (hT α) hc⟩

end w675311
