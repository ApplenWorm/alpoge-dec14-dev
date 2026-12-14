module

public import P.M26065
import P.M01645
import P.M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w883580 w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

private theorem w750216 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {F : w131897 → σ → ZMod (p ^ n)}
    (hF : w369767 F) (α : σ) : w369767 fun ω => F ω α :=
  ((w834876 (E := fun α ω => F ω α)).1 hF).1 α

theorem w491507 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) : w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem w447364 (n : ℕ) : w883580.w849085 n (w883580.Cone.w398937 n 1) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w883580.Cone.w398937; split_ifs <;> exact measurable_const
  · unfold w883580.Cone.w398937; split_ifs <;> simp
  · unfold w883580.Cone.w398937; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold w883580.Cone.w398937; rw [if_neg (by omega)]

theorem w673976 (n : ℕ) (c : ℝ≥0) :
    (fun j (_ : ℝ) => if j < n then c else 0) = c • w883580.Cone.w398937 n 1 := by
  funext j μ
  simp only [w883580.Cone.w398937, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w172477 (g : w566519) {m n : ℕ} (hmn : m ≤ n) (i₀ kl w202795 : ℕ) (α : w536022 1 m) :
    w883580.w849085 n (v193216.w715442 g (κ := 1) i₀ kl w202795 α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold v193216.w715442
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold v193216.w715442
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.w158275 i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold v193216.w715442
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold v193216.w715442
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem w089542 {w : w883580.w178017} (r m k n : ℕ) (g : w566519) (i₀ kl w202795 : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : w369767 fun o (i : Fin (m + 1)) => E o ((), i)) :
    w221593 (w := w) r m k n g i₀ kl w202795 P E =
      w381257 Finset.univ (fun i : Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • w851296 (w.core P).W' fun o => E o ((), i)) ⊞₂
      w883580.Cone.v896483 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  have hA : ∀ i : Fin (m + 1), w883580.w849085 n (((5 * r - k : ℕ) : ℝ≥0) • w883580.Cone.w398937 n 1) := fun _ =>
    w491507 (w447364 n) _
  have hB : ∀ i : Fin (m + 1), w883580.w849085 n ((5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i)) := fun i =>
    w491507 (w172477 g hmn i₀ kl w202795 _) _
  have hsplit : w601501 r m k n g i₀ kl w202795 = (fun _ => ((5 * r - k : ℕ) : ℝ≥0) • w883580.Cone.w398937 n 1) +
      fun i => (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i) := by
    funext i j μ
    simp only [w601501, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w883580.Cone.w398937]
    split_ifs <;> simp
  unfold w221593
  rw [dif_pos hP, hsplit, w883580.Cone.w422331 _ hA hB hE]
  congr 1
  unfold w883580.Cone.v896483
  refine w660159 fun i _ => ?_
  beta_reduce
  rw [w883580.Cone.w524991 _ (w447364 n) _ (w750216 hE i), w883580.Cone.w206136 _ w.w012600 le_rfl (w750216 hE i)]
  congr 2
  funext o
  exact ZMod.natCast_zmod_val _

theorem w339013 {w : w883580.w178017} (r m k n : ℕ) (g : w566519) (i₀ kl w202795 : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : w369767 fun o (i : Fin (m + 1)) => E o ((), i)) :
    w221593 (w := w) r m k n g i₀ kl w202795 P E =
      w381257 Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • w851296 (w.core P).W' fun o => E o α) ⊞₂
      w883580.Cone.v896483 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  rw [w089542 r m k n g i₀ kl w202795 P hP hmn E hE]
  congr 1
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := (w.sys P hP).w500293 (E := fun (i : Fin (m + 1)) ω => E ω ((), i)) hE
  let f : Fin (m + 1) ↪ Unit × Fin (m + 1) := ⟨fun i => ((), i), fun a b h => (Prod.mk.inj h).2⟩
  have huniv : Finset.map f Finset.univ = Finset.univ := by
    ext ⟨u, i⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩
  rw [← huniv, w900957.w200271 f]
  · rfl
  · intro i _
    have h1 := w883580.Cone.w206136 (w.sys P hP) w.w012600 (le_refl n) (w750216 hE i)
    have h2 := w883580.Cone.w524991 (w.sys P hP) (w447364 n) ((5 * r - k : ℕ) : ℝ≥0) (w750216 hE i)
    have hx : ((5 * r - k : ℕ) : ℝ≥0) • w851296 (w.core P).W' (fun o => E o (f i)) =
        w255659 (w.sys P hP) n (((5 * r - k : ℕ) : ℝ≥0) • w883580.Cone.w398937 n 1) (fun ω => E ω ((), i)) := by
      rw [h2, h1]
      congr 2
      funext o
      exact (ZMod.natCast_zmod_val _).symm
    rw [hx]
    exact hmem i _ (w883580.Cone.w616143 _ (w491507 (w447364 n) _))

end w920300.v359527.w664613
