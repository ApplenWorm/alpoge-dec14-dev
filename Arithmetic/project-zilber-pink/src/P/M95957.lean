module

public import P.M98863
public import P.M33961
import P.M49038

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace w357961.w560388.w307823
open w903466 w357961.w080701
variable {K : Type} [Field K]

theorem w978511 (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) {g : ℤ → K}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    ∃ co : ℕ → K, ∀ H, g H = ∑ i ∈ Finset.range (p ^ k), co i * w615494 K (-1) (-1) i H := by
  have hq : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos k
  refine ⟨fun i => (fwdDiff 1)^[i] (fun r : ℕ => g (-(r : ℤ) - 1)) 0, fun H => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = (-H - 1) % (p ^ k : ℕ) :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')⟩
  have e := Int.emod_add_mul_ediv (-H - 1) (p ^ k : ℕ)
  have hrk : r < p ^ k := by have := Int.emod_lt_of_pos (-H - 1) hq; rw [← hr] at this; omega
  have h1 := hg.int_mul (-((-H - 1) / (p ^ k : ℕ))) (-(r : ℤ) - 1)
  rw [Int.cast_id, show -(r : ℤ) - 1 + _ = H by rw [hr]; linear_combination -e] at h1
  have h2 := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun r : ℕ => g (-(r : ℤ) - 1)) r 0
  simp only [zero_add, smul_eq_mul, mul_one] at h2
  rw [h1, h2, Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ p ^ k))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Function.Periodic.int_mul (f := fun m : ℤ => ((Ring.choose m i : ℤ) : K))
      (fun m => w072085.w744038 K p m (Finset.mem_range.1 hi))
      ((-H - 1) / (p ^ k : ℕ)) r
    simp only [w615494, nsmul_eq_mul, zero_add, smul_eq_mul, mul_one, Int.cast_id] at this ⊢
    rw [show -1 * H + -1 = r + (-H - 1) / (p ^ k : ℕ) * (p ^ k : ℕ) by
      rw [hr]; linear_combination -e, this, Ring.choose_natCast, Int.cast_natCast, mul_comm]
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega), zero_smul]

variable {p : ℕ}

theorem w728945 (hp : p ≠ 0) (j l : ℕ) (a : ℝ) : w037675 p j a = w037675 p (j + l) a / (p ^ l : ℕ) := by
  rw [w037675, w037675, ← Int.floor_div_natCast]
  congr 1
  field_simp
  push_cast
  ring

def w265994 (K : Type) (p D : ℕ) : Set (ℝ → K) :=
  {f | ∃ (k : ℕ) (g : ℤ → K), Function.Periodic g (p ^ k : ℕ) ∧ f = g ∘ w037675 p (D + k)}

theorem w384171 {β : Type} (hp : p ≠ 0) {k : ℕ} (l : ℕ) {g : ℤ → β}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    Function.Periodic (fun n : ℤ => g (n / (p ^ l : ℕ))) (p ^ (k + l) : ℕ) := fun n => by
  dsimp only
  rw [pow_add, Nat.cast_mul, Int.add_mul_ediv_right _ _ (by exact_mod_cast pow_ne_zero l hp), hg]

theorem w533974 (hp : p ≠ 0) (D : ℕ) :
    ∀ f ∈ w265994 K p D, ∀ f' ∈ w265994 K p D, f * f' ∈ w265994 K p D := by
  rintro _ ⟨k, g, hg, rfl⟩ _ ⟨l, g', hg', rfl⟩
  refine ⟨k + l, _, (w384171 hp l hg).mul (add_comm l k ▸ w384171 hp k hg'), ?_⟩
  ext a
  simp only [Pi.mul_apply, Function.comp, w728945 hp (D + k) l, w728945 hp (D + l) k]
  ring_nf

theorem w601304 (hp : p ≠ 0) (D k : ℕ) (a : ℝ) :
    w037675 p (D + k) (v040221 p D a) = w037675 p (D + k) a % (p ^ k : ℕ) := by
  rw [Int.emod_def, ← w728945 hp D k, v040221, w037675, w037675, w037675, ← Int.floor_sub_intCast]
  congr 1
  field_simp [pow_add]
  push_cast
  ring

theorem w416971 (hp : 1 < p) (D : ℕ) (a : ℝ) :
    Tendsto (fun k => (w037675 p (D + k) a : ℝ) / (p : ℝ) ^ (D + k)) atTop (𝓝 a) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => a - ((p : ℝ) ^ n)⁻¹)
    (f := fun n => (w037675 p n a : ℝ) / (p : ℝ) ^ n)
    (by simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt h1)).const_sub a) tendsto_const_nhds
    (fun n => ?_) fun n => ?_).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k D) tendsto_id)
  all_goals
    dsimp only [w037675]
    have := pow_pos (by positivity : (0 : ℝ) < p) n
  · rw [le_div_iff₀ this, sub_mul, inv_mul_cancel₀ this.ne']
    linarith [Int.sub_one_lt_floor (a * (p : ℝ) ^ n)]
  · exact (div_le_iff₀ this).2 (Int.floor_le _)

theorem w780361 (hp : 1 < p) (D : ℕ) :
    Measurable[.generateFrom (w593591 (w265994 K p D))] (v040221 p D) := by
  refine @measurable_of_tendsto_metrizable _ _ (.generateFrom _) _ _ _ _
    (fun k a => (w037675 p (D + k) (v040221 p D a) : ℝ) / (p : ℝ) ^ (D + k)) _ (fun k => ?_)
    (tendsto_pi_nhds.2 fun a => w416971 hp D _)
  refine w049869 fun T _ => ⟨k, fun n => T.indicator 1
    (((n % (p ^ k : ℕ) : ℤ) : ℝ) / (p : ℝ) ^ (D + k)), fun n => by simp, ?_⟩
  ext a
  simp only [Set.indicator, Function.comp, Pi.one_apply]
  rw [← w601304 (by omega : p ≠ 0)]
  rfl

end w357961.w560388.w307823
