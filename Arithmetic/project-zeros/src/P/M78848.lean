module

public import P.M45441
import P.M88990
import P.M00188
import P.M88122
import P.M77897
import P.M39212
import P.M38654

@[expose] public section

noncomputable section
namespace w357961
namespace w339620
open w903466 v746865

theorem w988747 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (R - j))]
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => R - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
  all_goals try omega
  rw [← Int.cast_natCast (R := ℝ) ((R : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)]
  push_cast; ring_nf

def w473136 (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem w222257 {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ w473136 u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by simp [ℓ.2, hu])

theorem w138855 {u v : ℕ} (hu : u ≠ 0) (w573381 : v ≠ 0) (h : u.Coprime v) :
    Disjoint (w473136 u) (w473136 v) :=
  Finset.disjoint_left.2 fun ℓ hu' hv' => ℓ.2.ne_one
    (Nat.eq_one_of_dvd_coprimes h ((w222257 hu).1 hu') ((w222257 w573381).1 hv'))

theorem w956688 {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ w473136 u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  refine ((hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (w000981 u)).trans
    (by simp)
  rw [padicValInt.eq_zero_of_not_dvd fun d => hℓ ((w222257 hu).2 (Int.natCast_dvd_natCast.1 d))]
  simp

variable {A : v746865}

theorem w706765 {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) :
    A.w464261 u y z = ∑ ℓ ∈ w473136 u, A.w087282 ℓ u y z :=
  w119051 (by exact_mod_cast hu) y z _ fun _ h =>
    (w222257 hu).2 (Int.natCast_dvd_natCast.1 h)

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
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have W := (w438137.2 hz).w694196
  have hc : (Finset.Ioc (-(R : ℤ)) R).filter (· ≤ 0) = Finset.Ioc (-(R : ℤ)) 0 := by
    ext; simp; omega
  rw [w560912.w083603, w095602 one_pos (r := R) (fun a => ?_) (fun a ha => ?_)
    (fun a ha => ?_)]
  · simp [w224881, ← w988747 R fun a => w322504.w553964 (z.step a), hc, hm, w322504.w230914,
      Finset.sum_sub_distrib]; ring
  · simp only [one_mul, div_one, ← hz.1 a, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  · simp [W.low a (by simpa using ha), (ha.trans (by simp) : a ≤ 0), v296260]
  · simp [W.high a (by simpa using ha), w694147.val_bot, (by simpa using ha : (R : ℝ) < a).trans_le']

def w664351 (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), w224881 z R j * j

theorem w398794 : 0 ≤ w664351 z R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (w490988 j).1 (Nat.cast_nonneg _)

theorem w270598 : w664351 z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (Nat.cast_nonneg _) (w490988 j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)), ← Nat.cast_sum]
  exact_mod_cast (by nlinarith [Finset.sum_range_id_mul_two (2 * R),
    Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)] : ∑ i ∈ Finset.range (2 * R), i ≤ 2 * R ^ 2)

theorem w610662 (hz : w904492.w327685 z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, w224881 z R j * f j = α * (R - z.v463997) - β * w664351 z R := by
  rw [← w691524 hz, w664351, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem w549371 {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    w894435 m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 8 * n ^ 2 := by exact_mod_cast h
  have hL := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp [w894435]; nlinarith [sq_nonneg (n : ℝ)]
  have := Real.log_le_log (by positivity)
    (by nlinarith [pow_le_pow_right₀ hn' (by norm_num : 2 ≤ 4)] : 2 * (m : ℝ) ≤ (2 * n) ^ 4)
  push_cast [Real.log_pow] at this
  unfold w894435; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)]

end w339620
end w357961
