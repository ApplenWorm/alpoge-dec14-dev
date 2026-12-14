import P.M36082
import P.M92436
import P.M55588
import P.M82099

noncomputable section

open Height

namespace w439130.w733592.w446083

theorem w901216 {r : ℕ} (a b H : MvPolynomial (Fin r) ℚ) (hab : IsRelPrime a b)
    (hb : b ≠ 0) (hH : H ≠ 0) (w657158 : b ∣ H) (C : ℝ)
    (hyp : ∀ t₀ : Fin r → ℤ, MvPolynomial.eval (fun j => (t₀ j : ℚ)) H ≠ 0 →
      logHeight₁ (MvPolynomial.eval (fun j => (t₀ j : ℚ)) a / MvPolynomial.eval (fun j => (t₀ j : ℚ)) b) ≤
        C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))) (j : Fin r) :
    (MvPolynomial.degreeOf j a : ℝ) ≤ C ∧ (MvPolynomial.degreeOf j b : ℝ) ≤ C := by
  classical
  obtain ⟨t', f, g, N₁, hfg, hda, hdb, hspec⟩ := w865257 a b H hab hb hH j
  obtain ⟨C', N₀, w313712⟩ := w124339 f g hfg
  obtain ⟨k, rfl⟩ := w657158
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k ∈ Finset.univ \ {j}, logHeight₁ ((t' k : ℤ) : ℚ) := ⟨_, rfl⟩
  have key : ∀ n : ℕ, max (max N₀ N₁) 1 ≤ n →
      ((max f.natDegree g.natDegree : ℕ) : ℝ) * Real.log n ≤ C * (1 + S + Real.log n) + C' := by
    intro n hn
    have hn₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨w837062, w107972⟩ := hspec n hn₁
    have hb' : MvPolynomial.eval (fun k => ((Function.update t' j (n : ℤ) k : ℤ) : ℚ)) b ≠ 0 := by
      intro h0
      apply w837062
      rw [map_mul, h0, zero_mul]
    obtain ⟨hg, heq⟩ := w107972 hb'
    have h1 := w313712 n hn₀ hg
    have h2 := hyp (Function.update t' j (n : ℤ)) w837062
    have hsum : ∑ k, logHeight₁ ((Function.update t' j (n : ℤ) k : ℤ) : ℚ) = S + Real.log n := by
      have hk : ∀ k, logHeight₁ ((Function.update t' j (n : ℤ) k : ℤ) : ℚ) =
          Function.update (fun k => logHeight₁ ((t' k : ℤ) : ℚ)) j (Real.log n) k := by
        intro k
        rcases eq_or_ne k j with rfl | hkj
        · have : NeZero n := ⟨by omega⟩
          simp [Rat.logHeight₁_natCast]
        · simp [Function.update_of_ne hkj]
      rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_update_of_mem (Finset.mem_univ j), hS, add_comm]
    rw [← heq, hsum] at h2
    have e : C * (1 + (S + Real.log n)) = C * (1 + S + Real.log n) := by ring
    linarith
  have w385885 : ((max f.natDegree g.natDegree : ℕ) : ℝ) ≤ C := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    obtain ⟨n, hn, w463900⟩ : ∃ n : ℕ, max (max N₀ N₁) 1 ≤ n ∧
        C * (1 + S) + C' < (((max f.natDegree g.natDegree : ℕ) : ℝ) - C) * Real.log n := by
      have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have w000881 := ((ht.const_mul_atTop (sub_pos.2 hlt)).eventually
        (Filter.eventually_gt_atTop (C * (1 + S) + C')))
      obtain ⟨n, hn⟩ := (w000881.and (Filter.eventually_ge_atTop (max (max N₀ N₁) 1))).exists
      exact ⟨n, hn.2, hn.1⟩
    have h3 := key n hn
    have e1 : (((max f.natDegree g.natDegree : ℕ) : ℝ) - C) * Real.log n =
        ((max f.natDegree g.natDegree : ℕ) : ℝ) * Real.log n - C * Real.log n := by ring
    have e2 : C * (1 + S + Real.log n) = C * (1 + S) + C * Real.log n := by ring
    linarith
  constructor
  · exact le_trans (by exact_mod_cast le_trans hda (le_max_left _ _)) w385885
  · exact le_trans (by exact_mod_cast le_trans hdb (le_max_right _ _)) w385885

end w439130.w733592.w446083

namespace w439130.w733592

theorem w182990 : w112945 := by
  intro r ι _ h C hh
  classical
  have := Fintype.ofFinite ι
  obtain ⟨num, hnum⟩ : ∃ num : (ι → FractionRing (MvPolynomial (Fin r) ℚ)) → ι → MvPolynomial (Fin r) ℚ,
      ∀ c i, num c i = IsFractionRing.num (MvPolynomial (Fin r) ℚ) (c i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨den, hden⟩ : ∃ den : (ι → FractionRing (MvPolynomial (Fin r) ℚ)) → ι → MvPolynomial (Fin r) ℚ,
      ∀ c i, den c i = (IsFractionRing.den (MvPolynomial (Fin r) ℚ) (c i) : MvPolynomial (Fin r) ℚ) :=
    ⟨_, fun _ _ => rfl⟩
  refine (w446083.w416987 ι h hh C (Fintype.card ι * ⌈C⌉₊)).subset ?_
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc ⊢
  have w567160 : ∀ i, den c i ≠ 0 := fun i => by
    rw [hden]
    exact nonZeroDivisors.ne_zero (IsFractionRing.den (MvPolynomial (Fin r) ℚ) (c i)).2
  have hrep : ∀ i, c i * algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (den c i) =
      algebraMap _ _ (num c i) := by
    intro i
    rw [hnum, hden]
    have hs := IsLocalization.mk'_spec (M := nonZeroDivisors (MvPolynomial (Fin r) ℚ))
      (FractionRing (MvPolynomial (Fin r) ℚ)) (IsFractionRing.num (MvPolynomial (Fin r) ℚ) (c i))
      (IsFractionRing.den (MvPolynomial (Fin r) ℚ) (c i))
    rwa [IsFractionRing.mk'_num_den] at hs
  obtain ⟨b, w749989⟩ : ∃ b : MvPolynomial (Fin r) ℚ, b = ∏ i, den c i := ⟨_, rfl⟩
  obtain ⟨a, w112074⟩ : ∃ a : ι → MvPolynomial (Fin r) ℚ,
      ∀ i, a i = num c i * ∏ k ∈ Finset.univ.erase i, den c k := ⟨_, fun _ => rfl⟩
  have hb : b ≠ 0 := by
    rw [w749989]
    exact Finset.prod_ne_zero_iff.2 fun i _ => w567160 i
  have w574487 : ∀ i, b = den c i * ∏ k ∈ Finset.univ.erase i, den c k := fun i => by
    rw [w749989, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have w236831 : ∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i) := by
    intro i
    rw [w574487 i, map_mul, ← mul_assoc, hrep i, w112074, map_mul]
  have w244452 := fun t₀ => hc a b t₀ w236831
  have w795580 : ∀ i j, (MvPolynomial.degreeOf j (num c i) : ℝ) ≤ C ∧
      (MvPolynomial.degreeOf j (den c i) : ℝ) ≤ C := by
    intro i j
    refine w446083.w901216 (num c i) (den c i) (h * b)
      (by rw [hnum, hden]; exact IsFractionRing.num_den_reduced _ (c i)) (w567160 i) (mul_ne_zero hh hb)
      (Dvd.dvd.mul_left (w574487 i ▸ dvd_mul_right _ _) h) C ?_ j
    intro t₀ ht₀
    have hbt : MvPolynomial.eval (fun j => (t₀ j : ℚ)) b ≠ 0 := by
      intro h0
      apply ht₀
      rw [map_mul, h0, mul_zero]
    have hsplit := congrArg (MvPolynomial.eval (fun j => (t₀ j : ℚ))) (w574487 i)
    rw [map_mul] at hsplit
    have hE : MvPolynomial.eval (fun j => (t₀ j : ℚ)) (∏ k ∈ Finset.univ.erase i, den c k) ≠ 0 := by
      intro h0
      apply hbt
      rw [hsplit, h0, mul_zero]
    have hq : MvPolynomial.eval (fun j => (t₀ j : ℚ)) (a i) / MvPolynomial.eval (fun j => (t₀ j : ℚ)) b =
        MvPolynomial.eval (fun j => (t₀ j : ℚ)) (num c i) /
          MvPolynomial.eval (fun j => (t₀ j : ℚ)) (den c i) := by
      rw [hsplit, w112074, map_mul]
      exact mul_div_mul_right _ _ hE
    have key := w244452 t₀ ht₀ i
    rwa [hq] at key
  have w083233 : ∀ i j, MvPolynomial.degreeOf j (num c i) ≤ ⌈C⌉₊ ∧
      MvPolynomial.degreeOf j (den c i) ≤ ⌈C⌉₊ := by
    intro i j
    obtain ⟨h1, h2⟩ := w795580 i j
    constructor
    · exact_mod_cast h1.trans (Nat.le_ceil C)
    · exact_mod_cast h2.trans (Nat.le_ceil C)
  have hsum : ∀ j (s : Finset ι), MvPolynomial.degreeOf j (∏ k ∈ s, den c k) ≤ s.card * ⌈C⌉₊ := by
    intro j s
    calc MvPolynomial.degreeOf j (∏ k ∈ s, den c k) ≤ ∑ k ∈ s, MvPolynomial.degreeOf j (den c k) :=
          MvPolynomial.degreeOf_prod_le _ _ _
      _ ≤ ∑ _k ∈ s, ⌈C⌉₊ := Finset.sum_le_sum fun k _ => (w083233 k j).2
      _ = s.card * ⌈C⌉₊ := by simp
  refine ⟨a, b, hb, w236831, fun j => ?_, fun i j => ?_, w244452⟩
  · rw [w749989]
    simpa using hsum j Finset.univ
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨i⟩).ne'
    calc MvPolynomial.degreeOf j (a i) ≤ MvPolynomial.degreeOf j (num c i) +
          MvPolynomial.degreeOf j (∏ k ∈ Finset.univ.erase i, den c k) := by
          rw [w112074]
          exact MvPolynomial.degreeOf_mul_le _ _ _
      _ ≤ ⌈C⌉₊ + (Finset.univ.erase i).card * ⌈C⌉₊ := add_le_add (w083233 i j).1 (hsum j _)
      _ = Fintype.card ι * ⌈C⌉₊ := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hm, Nat.succ_sub_one,
            Nat.succ_mul, add_comm]

end w439130.w733592
