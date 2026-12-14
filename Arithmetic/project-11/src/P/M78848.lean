module

public import P.M45441
import P.M88990
import P.M00188
import P.M88122
import P.M77897
import P.M39212
import P.M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open w903466 v746865

theorem w988747 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R - j)]
  refine (Finset.sum_nbij (fun j : ℕ => (R : ℤ) - j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R - i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl

def w473136 (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem w222257 {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ w473136 u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)

theorem w138855 {u v : ℕ} (hu : u ≠ 0) (w573381 : v ≠ 0) (h : u.Coprime v) : Disjoint (w473136 u) (w473136 v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((w222257 hu).1 h₁) ((w222257 w573381).1 h₂))

theorem w956688 {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ w473136 u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  have h := w000981 u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((w222257 hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]

variable {A : v746865}

theorem w706765 {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) : A.w464261 u y z = ∑ ℓ ∈ w473136 u, A.w087282 ℓ u y z :=
  w119051 (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (w222257 hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem w847700 (hz : w904492.w327685 z R) : w225675 z ≤ R :=
  (w438137.2 hz).w694196.w847700 R.cast_nonneg A.mass.le

theorem w257955 (hz : w904492.w327685 z R) : w225675 z.w219048 ≤ R :=
  (w560912.w257955 (L := A.M.Sub Unit) A.mass z).trans (w847700 hz)

theorem w491130 (hz : w904492.w327685 z R) : |z.v463997| ≤ R :=
  (w560912.w446041 (L := A.M.Sub Unit) A.mass z).trans (w847700 hz)

def w224881 (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - w322504.w553964 (z.step (R - j))

theorem w490988 (j : Fin (2 * R)) : w224881 z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((w322504.w168669 le_top).trans_eq A.mass), sub_le_self _ (w322504.w847496 _)⟩

theorem w691524 (hz : w904492.w327685 z R) : ∑ j, w224881 z R j = R - z.v463997 := by
  have h := hz.w499633
  rw [← Fin.sum_univ_eq_sum_range fun i => w322504.w553964 (z.step (R - i)), A.mass] at h
  simp only [w224881, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def w664351 (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), w224881 z R j * j

theorem w398794 : 0 ≤ w664351 z R := Finset.sum_nonneg fun j _ => mul_nonneg (w490988 j).1 (Nat.cast_nonneg _)

theorem w270598 : w664351 z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (w490988 j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j : ℝ), ← Nat.cast_sum]
  have h : (∑ i ∈ Finset.range (2 * R), i) * 2 ≤ 2 * R ^ 2 * 2 := (Finset.sum_range_id_mul_two (2 * R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos

theorem w610662 (hz : w904492.w327685 z R) {f : Fin (2 * R) → ℝ} (α β : ℝ) (hf : ∀ j, f j = α - β * j) :
    ∑ j, w224881 z R j * f j = α * (R - z.v463997) - β * w664351 z R := by
  rw [← w691524 hz, w664351, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem w549371 {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) : w894435 m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (w818903 h).trans ?_
  have : Real.log (2 * (8 * n ^ 2)) ≤ 4 * Real.log (2 * n) :=
    calc Real.log (2 * (8 * n ^ 2)) ≤ Real.log ((2 * n) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4 * Real.log (2 * n) := by rw [Real.log_pow]; norm_num
  rw [w894435]
  push_cast
  nlinarith [sq_nonneg (n : ℝ)]

end w339620
end w357961
