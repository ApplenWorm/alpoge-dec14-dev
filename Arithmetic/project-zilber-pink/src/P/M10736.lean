import Mathlib
import P.M39599
import P.M86749

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix

section w274245
variable {V : Type} [AddCommGroup V] [Module ℚ V] (Λ : AddSubgroup V) (f : V →ₗ[ℚ] V)

theorem w636972 (hf : ∀ x ∈ Λ, f x ∈ Λ) (j : ℕ) : ∀ x ∈ Λ, (f ^ j) x ∈ Λ := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hf _ (ih x hx)

theorem w793175 (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) (j : ℕ) :
    ∀ x ∈ Λ, (3 : ℚ)⁻¹ • ((f ^ j) x - x) ∈ Λ := by
  induction j with
  | zero => intro x _; simpa using Λ.zero_mem
  | succ j ih =>
    intro x hx
    have e : (f ^ (j + 1)) x - x = f ((f ^ j) x - x) + (f x - x) := by
      rw [pow_succ', Module.End.mul_apply, map_sub]; abel
    rw [e, smul_add, ← map_smul]
    exact add_mem (hf _ (ih x hx)) (h1 x hx)

theorem w294452 (c : ℚ) (y : V) : f (c • y) - c • y = c • (f y - y) := by rw [map_smul, smul_sub]

theorem w982860 (a : ℤ) {w : V} (h : w ∈ Λ) : (a : ℚ) • w ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul]; exact Λ.zsmul_mem h a

theorem w151997 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (k : ℕ) (hk : ¬ 3 ∣ k) (w715245 : ∀ x ∈ Λ, (f ^ k) x = x) : ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, b, hab⟩ : IsCoprime (k : ℤ) 3 :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk).symm
  have hab' : (a : ℚ) * k + b * 3 = 1 := by exact_mod_cast hab
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using sub_mem (hf x hx) hx
    | succ r ih =>
      intro x hx
      have w274198 : ∑ j ∈ Finset.range k, (f ((f ^ j) x) - (f ^ j) x) = 0 := by
        have := Finset.sum_range_sub (fun j => (f ^ j) x) k
        simp only [pow_succ', Module.End.mul_apply, pow_zero, Module.End.one_apply] at this
        rw [this, w715245 x hx, sub_self]
      have w883369 : ∀ j, f ((f ^ j) x) - (f ^ j) x = (f x - x) + (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        intro j; rw [map_sub]; abel
      have w501625 : ∀ j, ((f ^ j) x - x) = (3 : ℚ) • ((3 : ℚ)⁻¹ • ((f ^ j) x - x)) := by
        intro j; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
      have w210497 : ∀ j, ((3 : ℚ) ^ (r + 1))⁻¹ • (f ((f ^ j) x - x) - ((f ^ j) x - x)) ∈ Λ := by
        intro j
        rw [w501625 j, w294452, smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
        exact ih _ (w793175 Λ f hf h1 j x hx)
      have w523968 : (k : ℚ) • (f x - x) = -∑ j ∈ Finset.range k, (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        rw [Finset.sum_congr rfl (fun j _ => w883369 j), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at w274198
        rw [Nat.cast_smul_eq_nsmul]
        exact eq_neg_of_add_eq_zero_left w274198
      have m1 : ((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x)) ∈ Λ := by
        rw [w523968, smul_neg, Finset.smul_sum]
        exact neg_mem (sum_mem fun j _ => w210497 j)
      have w066881 : ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := ih x hx
      have e : ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) =
          (a : ℚ) • (((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x))) + (b : ℚ) • (((3 : ℚ) ^ r)⁻¹ • (f x - x)) := by
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [pow_succ]
        have q : ((3 : ℚ) ^ r)⁻¹ = ((3 : ℚ) ^ r * 3)⁻¹ * 3 := by field_simp
        rw [q]
        linear_combination (-((3 : ℚ) ^ r * 3)⁻¹) * hab'
      rw [e]
      exact add_mem (w982860 Λ a m1) (w982860 Λ b w066881)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => key r x hx)

theorem w588987 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (h3 : ∀ x ∈ Λ, (f ^ 3) x = x) : ∀ x ∈ Λ, f x = x := by
  have w805876 : ∀ x, (f ^ 3) x - x = 3 • (f x - x) + 3 • (f (f x - x) - (f x - x)) +
      (f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x))) := by
    intro x; simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, map_sub]; abel
  have w823203 : ∀ y : V, y = (3 : ℚ) • ((3 : ℚ)⁻¹ • y) := by
    intro y; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using h1 x hx
    | succ r ih =>
      intro x hx
      have w965897 : (3 : ℚ)⁻¹ • (f x - x) ∈ Λ := h1 x hx
      have w436627 : (3 : ℚ)⁻¹ • (f ((3 : ℚ)⁻¹ • (f x - x)) - (3 : ℚ)⁻¹ • (f x - x)) ∈ Λ := h1 _ w965897
      generalize hw : (3 : ℚ)⁻¹ • (f x - x) = w at w965897 w436627
      generalize hw' : (3 : ℚ)⁻¹ • (f w - w) = w' at w436627
      have a1 : f x - x = (3 : ℚ) • w := by rw [← hw]; exact w823203 _
      have a2 : f w - w = (3 : ℚ) • w' := by rw [← hw']; exact w823203 _
      have E2 : f (f x - x) - (f x - x) = (3 : ℚ) • (f w - w) := by rw [a1, w294452]
      have w209888 : f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x)) = (3 : ℚ) • (3 : ℚ) • (f w' - w') := by
        rw [E2, w294452, a2, w294452]
      have z := w805876 x
      rw [w209888, E2, a1, h3 x hx, sub_self] at z
      have w784294 : w = -(f w - w) - (f w' - w') := by
        simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at z
        norm_num at z
        linear_combination (norm := module) (-(1 / 9 : ℚ)) • z
      have c : ((3 : ℚ) ^ (r + 1 + 1))⁻¹ • (f x - x) = ((3 : ℚ) ^ (r + 1))⁻¹ • w := by
        rw [a1, smul_smul]
        congr 1
        rw [pow_succ _ (r + 1), mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
      rw [c, w784294, smul_sub, smul_neg]
      exact sub_mem (neg_mem (ih w w965897)) (ih w' w436627)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => by
    cases r with
    | zero => simpa using sub_mem (hf x hx) hx
    | succ r => exact key r x hx)

theorem w075356 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0) (m : ℕ) (hm : m ≠ 0) :
    ∀ f : V →ₗ[ℚ] V, (∀ x ∈ Λ, f x ∈ Λ) → (∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) →
      (∀ x ∈ Λ, (f ^ m) x = x) → ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by norm_num)
  induction a with
  | zero => intro f hf h1 hfm; exact w151997 Λ f sep hf h1 k hk (by simpa using hfm)
  | succ a ih =>
    intro f hf h1 hfm
    have w731638 := ih (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rintro rfl; exact hk (dvd_zero 3))) (f ^ 3) (w636972 Λ f hf 3) (w793175 Λ f hf h1 3)
      (by intro x hx; rw [← pow_mul, ← mul_assoc, ← pow_succ']; exact hfm x hx)
    exact w588987 Λ f sep hf h1 w731638
end w274245

section Mat
variable {n : ℕ}

def w172138 (A A' : w427199 n ℚ) : w427199 n ℚ →ₗ[ℚ] w427199 n ℚ := (LinearMap.mulLeft ℚ A).comp (LinearMap.mulRight ℚ A')

theorem w901348 (A A' Y : w427199 n ℚ) : w172138 A A' Y = A * (Y * A') := rfl

theorem w964290 (A A' Y : w427199 n ℚ) (j : ℕ) : (w172138 A A' ^ j) Y = A ^ j * (Y * A' ^ j) := by
  induction j generalizing Y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (w172138 A A') j, Module.End.mul_apply, ih, w901348, pow_succ A j, pow_succ' A' j]
    simp only [Matrix.mul_assoc]

def w402180 (H : w427199 n ℚ) : AddSubgroup (w427199 n ℚ) where
  carrier := {Y | (∃ Z : w427199 n ℤ, Y = (Int.castRingHom ℚ).mapMatrix Z) ∧ Y * H = H * Y}
  add_mem' := by
    rintro Y Y' ⟨⟨Z, rfl⟩, h⟩ ⟨⟨Z', rfl⟩, h'⟩
    exact ⟨⟨Z + Z', (map_add _ _ _).symm⟩, by rw [add_mul, mul_add, h, h']⟩
  zero_mem' := ⟨⟨0, (map_zero _).symm⟩, by rw [zero_mul, mul_zero]⟩
  neg_mem' := by
    rintro Y ⟨⟨Z, rfl⟩, h⟩
    exact ⟨⟨-Z, (map_neg _ _).symm⟩, by rw [neg_mul, mul_neg, h]⟩

theorem w564229 (H Y : w427199 n ℚ) (h : ∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • Y ∈ w402180 H) : Y = 0 := by
  ext i j
  obtain ⟨⟨w752523, w019127⟩, -⟩ := h 0
  have e0 : Y i j = (w752523 i j : ℚ) := by simpa using congrFun₂ w019127 i j
  obtain ⟨⟨Z, w512847⟩, -⟩ := h (w752523 i j).natAbs
  have e1 : ((3 : ℚ) ^ (w752523 i j).natAbs)⁻¹ * Y i j = (Z i j : ℚ) := by simpa using congrFun₂ w512847 i j
  have h3 : ((3 : ℚ) ^ (w752523 i j).natAbs) ≠ 0 := by positivity
  have e2 : ((w752523 i j : ℤ) : ℚ) = (3 : ℚ) ^ (w752523 i j).natAbs * (Z i j : ℚ) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ h3, one_mul, e0]
  have d : ((3 : ℤ) ^ (w752523 i j).natAbs) ∣ w752523 i j := ⟨Z i j, by exact_mod_cast e2⟩
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num))
  rw [e0, z, Matrix.zero_apply]; simp

theorem w089099 (g g' b : w427199 n ℤ) (h1 : g * g' = 1) (h2 : g' * g = 1) (hb : ∀ i j, (g - 1) i j = 3 * b i j)
    (m : ℕ) (hm : m ≠ 0) (X : w427199 n ℚ)
    (hX : X * (g.map (Int.cast : ℤ → ℚ)) ^ m = (g.map (Int.cast : ℤ → ℚ)) ^ m * X) :
    X * g.map (Int.cast : ℤ → ℚ) = g.map (Int.cast : ℤ → ℚ) * X := by
  let ρ : w427199 n ℤ →+* w427199 n ℚ := (Int.castRingHom ℚ).mapMatrix
  change X * (ρ g) ^ m = (ρ g) ^ m * X at hX
  change X * ρ g = ρ g * X
  have w188998 : ρ g * ρ g' = 1 := by rw [← map_mul, h1, map_one]
  have w292845 : ρ g' * ρ g = 1 := by rw [← map_mul, h2, map_one]
  have w427030 : ρ g = 1 + (3 : ℚ) • ρ b := by
    have : g = 1 + (3 : ℤ) • b := by
      ext i j; have := hb i j; rw [Matrix.sub_apply] at this
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
    rw [this, map_add, map_one, map_zsmul]
    congr 1
  have w900903 : Commute (ρ g) (ρ g') := w188998.trans w292845.symm
  have w184933 : Commute (ρ g) (ρ g ^ m) := Commute.self_pow _ m
  have w233802 : Commute (ρ g') (ρ g ^ m) := w900903.symm.pow_right m
  have hf : ∀ Y ∈ w402180 (ρ g ^ m), w172138 (ρ g) (ρ g') Y ∈ w402180 (ρ g ^ m) := by
    rintro Y ⟨⟨Z, rfl⟩, hY⟩
    exact ⟨⟨g * (Z * g'), by rw [w901348, map_mul, map_mul]⟩, w184933.mul_left ((show Commute (ρ Z) _ from hY).mul_left w233802)⟩
  have hrel : ∀ Y ∈ w402180 (ρ g ^ m), (3 : ℚ)⁻¹ • (w172138 (ρ g) (ρ g') Y - Y) ∈ w402180 (ρ g ^ m) := by
    intro Y w597482
    obtain ⟨⟨Z, rfl⟩, hY⟩ := w597482
    have e1 : ρ g * (ρ Z * ρ g') - ρ Z = (ρ g * ρ Z - ρ Z * ρ g) * ρ g' := by
      rw [sub_mul, Matrix.mul_assoc (ρ Z) (ρ g) (ρ g'), w188998, Matrix.mul_one, Matrix.mul_assoc]
    have e2 : ρ g * ρ Z - ρ Z * ρ g = (3 : ℚ) • (ρ b * ρ Z - ρ Z * ρ b) := by
      rw [w427030]; simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    have w694113 : (3 : ℚ)⁻¹ • (w172138 (ρ g) (ρ g') (ρ Z) - ρ Z) = ρ ((b * Z - Z * b) * g') := by
      rw [w901348, e1, e2, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul,
        map_mul, map_sub, map_mul, map_mul]
    refine ⟨⟨_, w694113⟩, ?_⟩
    have c1 : Commute (w172138 (ρ g) (ρ g') (ρ Z)) (ρ g ^ m) := (hf _ ⟨⟨Z, rfl⟩, hY⟩).2
    exact (c1.sub_left hY).smul_left _
  have hfm : ∀ Y ∈ w402180 (ρ g ^ m), (w172138 (ρ g) (ρ g') ^ m) Y = Y := by
    rintro Y ⟨-, hY⟩
    have c2 : ρ g ^ m * ρ g' ^ m = 1 := by rw [← w900903.mul_pow, w188998, one_pow]
    rw [w964290, ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, c2, Matrix.mul_one]
  have fix := w075356 (w402180 (ρ g ^ m)) (w564229 _) m hm (w172138 (ρ g) (ρ g')) hf hrel hfm
  set d : ℕ := ∏ p : Fin n × Fin n, (X p.1 p.2).den with hd
  have w579870 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => (X p.1 p.2).den_nz)
  have hW : (d : ℚ) • X ∈ w402180 (ρ g ^ m) := by
    refine ⟨⟨Matrix.of fun i j => ((d / (X i j).den : ℕ) : ℤ) * (X i j).num, ?_⟩, (show Commute X _ from hX).smul_left _⟩
    ext i j
    have w672845 : (X i j).den ∣ d := Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (X p.1 p.2).den) (Finset.mem_univ (i, j))
    simp only [ρ, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (X i j), mul_comm (X i j), ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel w672845]
  have fx := fix _ hW
  rw [w901348] at fx
  have w915672 : ρ g * ((d : ℚ) • X) = ((d : ℚ) • X) * ρ g := by
    calc ρ g * ((d : ℚ) • X) = ρ g * (((d : ℚ) • X) * ρ g') * ρ g := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, w292845, Matrix.mul_one]
      _ = ((d : ℚ) • X) * ρ g := by rw [fx]
  rw [Matrix.mul_smul, Matrix.smul_mul] at w915672
  exact (smul_right_injective _ w579870 w915672).symm

theorem w143940 (φ : Module.Dual ℚ ℂ) (q : ℚ) (z : ℂ) : φ ((q : ℂ) * z) = q * φ z := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

theorem w495765 (φ : Module.Dual ℚ ℂ) (P : w427199 n ℚ) (e : w427199 n ℂ) : (w926680.w871141 P * e).map φ = P * e.map φ := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, w926680.w871141, map_sum, w143940]

theorem w773291 (φ : Module.Dual ℚ ℂ) (P : w427199 n ℚ) (e : w427199 n ℂ) : (e * w926680.w871141 P).map φ = e.map φ * P := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, w926680.w871141, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, w143940, mul_comm]

theorem w616230 (M : w427199 n ℂ) (h : ∀ φ : Module.Dual ℚ ℂ, M.map φ = 0) : M = 0 := by
  ext i j; exact (Module.forall_dual_apply_eq_zero_iff ℚ (M i j)).1 fun φ => congrFun₂ (h φ) i j

theorem w364454 (A : w427199 n ℚ) (m : ℕ) (hA : ∀ X : w427199 n ℚ, X * A ^ m = A ^ m * X → X * A = A * X)
    (e : w427199 n ℂ) (he : e * w926680.w871141 (A ^ m) = w926680.w871141 (A ^ m) * e) : e * w926680.w871141 A = w926680.w871141 A * e := by
  refine sub_eq_zero.1 (w616230 _ fun φ => ?_)
  have h := congrArg (fun M : w427199 n ℂ => M.map φ) he
  simp only [w495765, w773291] at h
  have : (e * w926680.w871141 A - w926680.w871141 A * e).map φ = (e * w926680.w871141 A).map φ - (w926680.w871141 A * e).map φ := by
    ext i j; simp [Matrix.map_apply]
  rw [this, w495765, w773291, hA _ h, sub_self]
end Mat

section Conj
variable {n : ℕ} {L : w148367 n} {S : Submodule ℂ (w295602 n ℂ)} {e G G' : w427199 n ℂ}

theorem w684619 (hH : w581521.L.w954675 L G) (h : G * G' = 1) (x y : w295602 n ℂ) :
    w581521.w209888.R.v027078 L (G *ᵥ x) (G *ᵥ y) = w581521.w209888.R.v027078 L x y := by
  have k := hH.w825663 h
  calc w581521.w209888.R.v027078 L (G *ᵥ x) (G *ᵥ y) = x ⬝ᵥ (Gᵀ * w825663 L ℂ * G) *ᵥ y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    _ = w581521.w209888.R.v027078 L x y := by rw [k]

theorem w120575 (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (h' : G' * G = 1) : ∀ a ∈ S, G' *ᵥ a ∈ S := by
  let φ : S →ₗ[ℂ] S := G.mulVecLin.restrict fun x hx => hS x hx
  have inj : Function.Injective φ := fun x y hxy => Subtype.ext (by
    have h1 : G *ᵥ (x : w295602 n ℂ) = G *ᵥ (y : w295602 n ℂ) := congrArg Subtype.val hxy
    have := congrArg (G' *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, h'] using this)
  intro a ha
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨a, ha⟩
  have : G *ᵥ (b : w295602 n ℂ) = a := congrArg Subtype.val hb
  rw [← this, Matrix.mulVec_mulVec, h', Matrix.one_mulVec]; exact b.2

theorem w179593 (hf : w581521.w209888.R.w609625 L S e) (hH : w581521.L.w954675 L G) (h : G * G' = 1) (h' : G' * G = 1)
    (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (hS' : ∀ a ∈ S, G' *ᵥ a ∈ S) : w581521.w209888.R.w609625 L S (G * e * G') := by
  have w837062 : w581521.L.w954675 L G' := hH.v308409 h
  have gg : ∀ v, G *ᵥ G' *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have w307474 : ∀ v, G' *ᵥ G *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  have ev : ∀ v, (G * e * G') *ᵥ v = G *ᵥ e *ᵥ G' *ᵥ v := fun v => by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb : ∀ a b, G *ᵥ w581521.w209888.R.w059037 L a b = w581521.w209888.R.w059037 L (G *ᵥ a) (G *ᵥ b) := fun a b => hH.w059037 a b
  have hb' : ∀ a b, G' *ᵥ w581521.w209888.R.w059037 L a b = w581521.w209888.R.w059037 L (G' *ᵥ a) (G' *ᵥ b) := fun a b => w837062.w059037 a b
  have fix : ∀ v, (G * e * G') *ᵥ v = v → e *ᵥ G' *ᵥ v = G' *ᵥ v := fun v w573381 => by
    have := congrArg (G' *ᵥ ·) w573381; simp only [ev, w307474] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : G * e * G' * (G * e * G') = G * (e * (G' * G) * e) * G' := by simp only [Matrix.mul_assoc]
    rw [this, h', Matrix.mul_one, hf.id]
  · intro a b
    calc w581521.w209888.R.v027078 L ((G * e * G') *ᵥ a) b = w581521.w209888.R.v027078 L (G *ᵥ (e *ᵥ G' *ᵥ a)) (G *ᵥ (G' *ᵥ b)) := by rw [ev, gg]
      _ = w581521.w209888.R.v027078 L (e *ᵥ G' *ᵥ a) (G' *ᵥ b) := w684619 hH h _ _
      _ = w581521.w209888.R.v027078 L (G' *ᵥ a) (e *ᵥ G' *ᵥ b) := hf.w537118 _ _
      _ = w581521.w209888.R.v027078 L (G *ᵥ G' *ᵥ a) (G *ᵥ (e *ᵥ G' *ᵥ b)) := (w684619 hH h _ _).symm
      _ = w581521.w209888.R.v027078 L a ((G * e * G') *ᵥ b) := by rw [gg, ev]
  · intro z
    apply hf.ne
    calc e = (G' * G) * e * (G' * G) := by rw [h', Matrix.one_mul, Matrix.mul_one]
      _ = G' * (G * e * G') * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]
  · intro a; rw [ev]; exact hS _ (hf.le _)
  · intro a ha b w055743
    have fb := fix b w055743
    rw [ev, hb', hf.w001567 _ (hS' a ha) _ fb, hb, gg, gg]
  · intro W hW x hx hex hx0 b
    have := hf.min (W.comap G.mulVecLin) (fun a ha c hc w682459 => by
        show G *ᵥ w581521.w209888.R.w059037 L a c ∈ W
        rw [hb]
        exact hW _ (hS a ha) _ hc (by rw [ev, w307474, w682459]))
      (G' *ᵥ x) (by show G *ᵥ G' *ᵥ x ∈ W; rw [gg]; exact hx) (fix x hex)
      (fun z => hx0 (by rw [← gg x, z, Matrix.mulVec_zero])) (G' *ᵥ b)
    rw [ev]; exact this
end Conj

def w367904 (D : w063846) : Subgroup (w473129 D.n) where
  carrier := {γ | w581521.L.w954675 D.L (w581521.L.w656176 ℂ γ) ∧ w217210 3 γ.1 1}
  mul_mem' := by
    rintro γ δ ⟨h1, c1⟩ ⟨h2, c2⟩
    refine ⟨by rw [w581521.L.w283727]; exact h1.mul h2, fun i j => ?_⟩
    have : (γ * δ).1 - 1 = γ.1 * (δ.1 - 1) + (γ.1 - 1) := by rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [this, Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c2 k j) _) (c1 i j)
  one_mem' := ⟨by rw [w581521.L.w533388]; intro x; simp, fun i j => by simp⟩
  inv_mem' := by
    rintro γ ⟨h1, c1⟩
    refine ⟨h1.v308409 (w581521.L.w619373 γ).1, fun i j => ?_⟩
    have : γ⁻¹.1 - 1 = -(γ⁻¹.1 * (γ.1 - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c1 k j) _).neg_right

theorem w291894 (D : w063846) : D.w499190 3 ≤ w367904 D := by
  unfold w063846.w499190
  exact (Subgroup.closure_le _).2 fun γ hγ => ⟨fun x => w581521.L.w787498 hγ.1 x, hγ.2⟩

section Main
open w581521.L w581521.LT w581521.E.w344946

theorem w431272 (w485162 : F.w814132) : w775030 := by
  intro D U y h
  have s := w581521.w209888.R.w569572 w485162 h
  obtain ⟨T, -, a1, -⟩ := s.v989340
  refine ⟨w581521.w209888.R.w232856 h, ?_, fun e he => ?_⟩
  · apply le_antisymm
    · intro b hb
      simp only [w063846.w481399, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      exact fun x hx => hb x (w581521.w209888.R.w510716 hx)
    · intro b hb
      simp only [w063846.w481399, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      have hk : w581521.w209888.v657442 D U ≤ LinearMap.ker (ad D.L ℚ b).mulVecLin := w581521.w209888.R.w225901.2 fun ω hω a ha => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← w327887.1 hω,
          ← Matrix.mulVec_mulVec, w605519, hb a ha, neg_zero, Matrix.mulVec_zero]
      intro x hx
      have hx' := hk hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx'
      rw [w605519, hx', neg_zero]
  have f := w581521.w209888.R.w887058.1 he
  have w381701 : ∀ a, e *ᵥ a = a → a ∈ v015092 (w581521.w209888.v657442 D U) := fun a ha => ha ▸ f.le a
  refine ⟨⟨f.id, w581521.w209888.R.w486892.2 f.w537118, fun a ha => ?_, ?_, fun V hV hinv => ?_⟩, fun i j => ?_, fun a ha => ?_,
    fun ω hω => ?_, ?_, fun γ hγ w217862 => ?_⟩
  · exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.v473848 s (s.sub a (w381701 a ha)) x).symm
  · by_contra w713276
    push Not at w713276
    obtain ⟨x, hx, hx0⟩ := f.ex
    exact hx0 (f.w382957 s hx fun b hb => by
      have := congrArg (· *ᵥ x) (w713276 b)
      rw [← Matrix.mulVec_mulVec, hx, hb, Matrix.zero_mulVec] at this
      exact this)
  · by_cases hb : V = ⊥
    · exact Or.inl hb
    · refine Or.inr (le_antisymm hV ?_)
      rintro _ ⟨b, rfl⟩
      obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hb
      have hex : e *ᵥ x = x := by
        obtain ⟨c, hc⟩ := hV hxV
        rw [← hc]; exact f.w221971 c
      exact f.min V (fun a ha c hc w682459 => by rw [f.v089970 s (s.sub a ha) w682459]; exact hinv a c hc) x hxV hex hx0 b
  · exact (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((w810138.F.w774639 w810138.F.w094303 (⊥ : IntermediateField ℚ ℂ).toSubfield
        (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        (((T.finite_toSet.image fun e : w427199 D.n ℂ => e i j).countable).mono (by
          rintro _ ⟨σ, -, rfl⟩
          exact ⟨e.map σ, (a1 _).2 (f.map σ fun τ _ => w581521.w209888.R.w400170 τ), rfl⟩))))).isAlgebraic
  · have N : ∀ b ∈ v015092 (w581521.w209888.v657442 D U), w581521.w209888.R.w059037 D.L a b ∈ v015092 (w581521.w209888.v657442 D U) := fun b hb => by
      have ha' := ha
      simp only [w581521.w209888.w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at ha'
      show ad D.L ℂ a *ᵥ b ∈ _
      rw [w605519]; exact neg_mem (ha' b hb)
    exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.v473848 s N x).symm
  · obtain ⟨z, -, hz⟩ := f.w481399 s (ω := w926680.w871141 ω) (w413334 (w327887.2 hω)) (w581521.w209888.R.w302763 (w327887.2 hω))
    exact ⟨z, hz⟩
  · refine le_antisymm LinearMap.map_le_range ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := f.w069986 s b
    exact ⟨a, ha, hab⟩
  · obtain ⟨w403411, hcg⟩ := w291894 D hγ
    have hG : w926680.w871141 (w692049.w277309 γ.1) = w656176 ℂ γ := by ext i j; simp [w926680.w871141, w692049.w277309]
    have gi := w619373 (R := ℂ) γ
    have hS : ∀ a ∈ v015092 (w581521.w209888.v657442 D U), w656176 ℂ γ *ᵥ a ∈ v015092 (w581521.w209888.v657442 D U) :=
      w581521.w209888.R.w210872 fun a ha => by rw [← hG, w581521.w209888.R.w342161]; exact w581521.w209888.R.w451526 (w217862 a ha)
    have hS' := w120575 hS gi.2
    have it : ∀ j : ℕ, w581521.w209888.R.w609625 D.L (v015092 (w581521.w209888.v657442 D U)) (w656176 ℂ γ ^ j * e * w656176 ℂ γ⁻¹ ^ j) := by
      intro j
      induction j with
      | zero => simpa using f
      | succ j ih =>
        have := w179593 ih w403411 gi.1 gi.2 hS hS'
        rwa [show w656176 ℂ γ * (w656176 ℂ γ ^ j * e * w656176 ℂ γ⁻¹ ^ j) * w656176 ℂ γ⁻¹ =
          w656176 ℂ γ ^ (j + 1) * e * w656176 ℂ γ⁻¹ ^ (j + 1) by
            rw [pow_succ' (w656176 ℂ γ), pow_succ (w656176 ℂ γ⁻¹)]; simp only [Matrix.mul_assoc]] at this
    set G := w656176 ℂ γ with w281082
    set G' := w656176 ℂ γ⁻¹ with w415821
    have hc : Commute G' G := gi.2.trans gi.1.symm
    have key : ∀ i m, G ^ i * e * G' ^ i = G ^ (i + m) * e * G' ^ (i + m) → e * G ^ m = G ^ m * e := by
      intro i m hm
      have c1 : G' ^ i * G ^ i = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have c2 : G' ^ m * G ^ m = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have e1 : e = G ^ m * e * G' ^ m := by
        have := congrArg (fun X => G' ^ i * X * G ^ i) hm
        rw [show G' ^ i * (G ^ i * e * G' ^ i) * G ^ i = (G' ^ i * G ^ i) * e * (G' ^ i * G ^ i) by
              simp only [Matrix.mul_assoc],
            show G' ^ i * (G ^ (i + m) * e * G' ^ (i + m)) * G ^ i =
              (G' ^ i * G ^ i) * G ^ m * e * G' ^ m * (G' ^ i * G ^ i) by
              rw [pow_add, add_comm i m, pow_add]; simp only [Matrix.mul_assoc],
            c1, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this
        exact this
      calc e * G ^ m = (G ^ m * e * G' ^ m) * G ^ m := by rw [← e1]
        _ = G ^ m * e * (G' ^ m * G ^ m) := by simp only [Matrix.mul_assoc]
        _ = G ^ m * e := by rw [c2, Matrix.mul_one]
    let u : ℕ → T := fun j => ⟨G ^ j * e * G' ^ j, (a1 _).2 (it j)⟩
    obtain ⟨i, j, hij, w753504⟩ := Finite.exists_ne_map_eq_of_infinite u
    have w573381 : G ^ i * e * G' ^ i = G ^ j * e * G' ^ j := congrArg Subtype.val w753504
    obtain ⟨m, hm0, w049095⟩ : ∃ m, m ≠ 0 ∧ e * G ^ m = G ^ m * e := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key i (m + 1) (by rw [← add_assoc]; exact w573381)⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key j (m + 1) (by rw [← add_assoc]; exact w573381.symm)⟩
    have w915467 : ∀ i j, ∃ c, (γ.1 - 1) i j = 3 * c := fun i j => by
      obtain ⟨c, hc⟩ := hcg i j; exact ⟨c, by rw [hc]; norm_num⟩
    choose b hb using w915467
    have w462571 : w926680.w871141 (w692049.w277309 γ.1 ^ m) = w926680.w871141 (w692049.w277309 γ.1) ^ m := map_pow (Rat.castHom ℂ).mapMatrix _ m
    have := w364454 (w692049.w277309 γ.1) m (fun X hX => w089099 γ.1 γ⁻¹.1 b
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        (fun i j => hb i j) m hm0 X hX) e (by rw [w462571, hG]; exact w049095)
    rw [hG] at this ⊢
    exact this.symm
end Main

end w581521.w248003
