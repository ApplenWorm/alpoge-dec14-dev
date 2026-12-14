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
  have hq : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  let G : ℤ → K := fun r => g (-r - 1)
  refine ⟨fun i => (fwdDiff 1)^[i] G 0, fun H => ?_⟩
  have hq' : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast hq
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-H - 1) hq'.ne')
  have hrq : r < p ^ k := by exact_mod_cast hr ▸ Int.emod_lt_of_pos (-H - 1) hq'
  have hH : -H - 1 = r + (-H - 1) / (p ^ k : ℕ) * (p ^ k : ℕ) := by rw [← hr, Int.emod_add_ediv_mul]
  have h₁ : g H = G r := by
    rw [← hg.int_mul ((-H - 1) / (p ^ k : ℕ)) H]
    congr 1
    simp only [Int.cast_id]
    omega
  have h₂ : ∀ i ∈ Finset.range (p ^ k), w615494 K (-1) (-1) i H = r.choose i := by
    intro i hi
    have w443008 : Function.Periodic (fun m : ℤ => ((Ring.choose m i : ℤ) : K)) (p ^ k : ℕ) :=
      fun m => w072085.w744038 K p m (Finset.mem_range.1 hi)
    have := w443008.int_mul ((-H - 1) / (p ^ k : ℕ)) r
    simp only [Int.cast_id] at this
    rw [w615494, show -1 * H + -1 = -H - 1 by ring, hH, this, Ring.choose_natCast, Int.cast_natCast]
  have h₃ := shift_eq_sum_fwdDiff_iter 1 G r 0
  rw [zero_add, nsmul_one] at h₃
  rw [h₁, h₃, Finset.sum_subset (Finset.range_subset_range.2 hrq) fun i _ hi => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi), zero_smul]]
  exact Finset.sum_congr rfl fun i hi => by rw [h₂ i hi, nsmul_eq_mul, mul_comm]

variable {p : ℕ}

theorem w728945 (hp : p ≠ 0) (j l : ℕ) (a : ℝ) : w037675 p j a = w037675 p (j + l) a / (p ^ l : ℕ) := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [w037675, w037675, ← Int.floor_div_natCast]
  congr 1
  push_cast
  field_simp
  ring

def w265994 (K : Type) (p D : ℕ) : Set (ℝ → K) :=
  {f | ∃ (k : ℕ) (g : ℤ → K), Function.Periodic g (p ^ k : ℕ) ∧ f = g ∘ w037675 p (D + k)}

theorem w384171 {β : Type} (hp : p ≠ 0) {k : ℕ} (l : ℕ) {g : ℤ → β} (hg : Function.Periodic g (p ^ k : ℕ)) :
    Function.Periodic (fun n : ℤ => g (n / (p ^ l : ℕ))) (p ^ (k + l) : ℕ) := by
  intro n
  have h : ((p ^ l : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero l hp
  show g _ = g _
  rw [pow_add, Nat.cast_mul, Int.add_mul_ediv_right _ _ h, hg]

theorem w533974 (hp : p ≠ 0) (D : ℕ) : ∀ f ∈ w265994 K p D, ∀ f' ∈ w265994 K p D, f * f' ∈ w265994 K p D := by
  rintro _ ⟨k, g, hg, rfl⟩ _ ⟨l, g', hg', rfl⟩
  refine ⟨k + l, (fun n => g (n / (p ^ l : ℕ))) * fun n => g' (n / (p ^ k : ℕ)),
    (w384171 hp l hg).mul (add_comm l k ▸ w384171 hp k hg'), funext fun a => ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [w728945 hp (D + k) l a, w728945 hp (D + l) k a, add_assoc, add_assoc, add_comm l k]

theorem w601304 (hp : p ≠ 0) (D k : ℕ) (a : ℝ) : w037675 p (D + k) (v040221 p D a) = w037675 p (D + k) a % (p ^ k : ℕ) := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [Int.emod_def, ← w728945 hp, w037675, w037675, ← Int.floor_sub_intCast, v040221]
  congr 1
  push_cast
  field_simp
  ring

theorem w416971 (hp : 1 < p) (D : ℕ) (a : ℝ) :
    Tendsto (fun k => (w037675 p (D + k) a : ℝ) / (p : ℝ) ^ (D + k)) atTop (𝓝 a) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hpos : ∀ k, (0 : ℝ) < (p : ℝ) ^ (D + k) := fun k => by positivity
  have h0 : Tendsto (fun k => a - 1 / (p : ℝ) ^ (D + k)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hp').comp (tendsto_add_atTop_nat D |>.congr fun k => add_comm k D)))
  rw [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k => ?_) fun k => ?_
  · simp only
    rw [le_div_iff₀ (hpos k), sub_mul, one_div_mul_cancel (hpos k).ne']
    exact (Int.sub_one_lt_floor _).le
  · simp only
    rw [div_le_iff₀ (hpos k)]
    exact Int.floor_le _

theorem w780361 (hp : 1 < p) (D : ℕ) :
    Measurable[.generateFrom (w593591 (w265994 K p D))] (v040221 p D) := by
  refine @measurable_of_tendsto_metrizable ℝ ℝ (.generateFrom (w593591 (w265994 K p D))) _ _ _ _
    (fun k a => (w037675 p (D + k) (v040221 p D a) : ℝ) / (p : ℝ) ^ (D + k)) _ (fun k => ?_)
    (tendsto_pi_nhds.2 fun a => w416971 hp D _)
  refine w049869 fun T _ => ⟨k, fun n => T.indicator 1 (((n % (p ^ k : ℕ) : ℤ) : ℝ) / (p : ℝ) ^ (D + k)),
    fun n => by simp only [Int.add_emod_right], funext fun a => ?_⟩
  rw [Function.comp_apply, ← w601304 (by omega)]
  rfl

end w357961.w560388.w307823
