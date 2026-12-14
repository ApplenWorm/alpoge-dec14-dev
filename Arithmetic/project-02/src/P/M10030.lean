import P.M60893

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

abbrev w135607 (g : ℕ) (G : Finset ℕ) : Type := {j : Fin (2 * g) // j.1 ∉ G}

variable {R : Type} [CommRing R] {g k : ℕ} {C : w569116 R g} {φ : R⸨X⸩}

theorem w291280 (hC : C.v225906) : Fintype.card (w135607 g C.w658876) = g := by
  have : (Finset.univ.filter fun j : Fin (2 * g) => j.1 ∈ C.w658876).card = C.w658876.card :=
    Finset.card_bij (fun j _ => j.1) (fun _ hj => (Finset.mem_filter.1 hj).2) (fun _ _ _ _ => Fin.ext)
      fun i hi => ⟨⟨i, (hC.range i hi).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, this, hC.card]
  omega

theorem w084280 (C : w569116 R g) (j : ℕ) : C.f j ∈ C.ring := by
  exact Algebra.subset_adjoin ⟨j, rfl⟩

theorem w887295 (hL : w325526) (hC : C.v225906) {j : ℕ} (hj : 2 * g ≤ j) : w371391 j (C.f j) := by
  have hj' : j ∉ C.w658876 := fun h => by have := (hC.range j h).2; omega
  refine ⟨(hC.w730648 j hj' j hj').trans (ite_eq_left rfl), fun n hn => (hL g R C hC).2.2.1 j n hn (by omega)⟩

theorem w988151 (hL : w325526) (hC : C.v225906) (hk : 0 < k) (hφ : φ ∈ C.ring) (hm : w371391 k φ)
    {y : R⸨X⸩} (hy : y ∈ C.ring) : ∃ (r : w135607 g C.w658876 → R) (q : Fin k → R[X]),
      y = ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) := by
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, w523920 ((2 * g + m : ℕ) - 1) y :=
    let ⟨m, h⟩ := w529827 y
    ⟨m + 1, h.mono (by omega)⟩
  induction m generalizing y with
  | zero =>
    refine ⟨fun j => y.coeff (-(j.1 : ℤ)), 0, ?_⟩
    have h := (hL g R C hC).2.1 y hy (2 * g) (hm'.mono (by omega))
    rw [Finset.sum_range_succ, hm' _ (by omega), zero_smul, add_zero, Finset.sum_range,
      ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin (2 * g) => j.1 ∈ C.w658876),
      Finset.sum_eq_zero (fun j _ => by rw [hC.zero _ j.2, smul_zero]), zero_add] at h
    simpa using h
  | succ m ih =>
    let a₀ : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hz : w371391 (2 * g + m) (φ ^ (m / k) * C.f (2 * g + a₀)) := by
      have := (hm.pow (m / k)).mul (w887295 hL hC (Nat.le_add_right (2 * g) a₀))
      rwa [add_left_comm, Nat.div_add_mod'] at this
    have hz' : φ ^ (m / k) * C.f (2 * g + a₀) ∈ C.ring := mul_mem (pow_mem hφ _) (w084280 C _)
    obtain ⟨r, q, h⟩ := ih (sub_mem hy (v944768 _ hz')) (hz.w283871 (hm'.mono (by omega)))
    refine ⟨r, q + Pi.single a₀ (monomial (m / k) (y.coeff (-(2 * g + m : ℕ)))), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [← add_assoc, ← h, Fintype.sum_eq_single a₀ fun a ha => by rw [Pi.single_eq_of_ne ha, map_zero, zero_mul],
      Pi.single_eq_same, aeval_monomial, mul_assoc, w509540, sub_add_cancel]

theorem w411512 (hL : w325526) (hC : C.v225906) (hm : w371391 k φ) {r : w135607 g C.w658876 → R}
    {q : Fin k → R[X]} (h : ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) = 0) : r = 0 ∧ q = 0 := by
  have w800715 : w523920 ((2 * g : ℕ) - 1) (∑ j, r j • C.f j.1) := w523920.v078602 fun j _ => w523920.smul _ fun n hn =>
    (hL g R C hC).2.2.1 _ n (by have := j.1.2; omega) (by omega)
  have hq : q = 0 := by
    ext a e
    refine (w817797 fun a => w887295 hL hC (Nat.le_add_right _ _)).v821012
      (m := (2 * g : ℕ) - 1) hm ?_ (by omega)
    rw [eq_neg_of_add_eq_zero_right h, ← zero_sub]
    exact w523920.v665726.v121055 w800715
  refine ⟨funext fun i => ?_, hq⟩
  have := congrArg (·.coeff (-(i.1 : ℤ))) h
  simp only [hq, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul, HahnSeries.coeff_zero] at this
  rwa [Fintype.sum_eq_single i fun j hj => ?_, hC.w730648 _ i.2 _ i.2, ite_eq_left rfl, smul_eq_mul, mul_one] at this
  rw [hC.w730648 _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext (Fin.ext e)).symm, smul_zero]

end w439130.w705092.w742786
