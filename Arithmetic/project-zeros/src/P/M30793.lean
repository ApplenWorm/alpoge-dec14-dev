module

public import P.M82504

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.Filter.w578975

open w883580 w357961

namespace w429065

theorem w990853 {n : ℕ} (a : ZMod (2 ^ n)) (t : ℤ) (h0 : 0 ≤ (a.val : ℤ) + t)
    (h1 : (a.val : ℤ) + t < 2 ^ n) : ((a + (t : ZMod (2 ^ n))).val : ℤ) = a.val + t := by
  have ha : a + (t : ZMod (2 ^ n)) = (((a.val : ℤ) + t : ℤ) : ZMod (2 ^ n)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ha, ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

theorem w131399 {n j : ℕ} (a : ZMod (2 ^ n)) (h : ZMod (2 ^ (j - n))) (t : ℤ)
    (h0 : 0 ≤ (a.val : ℤ) + t) (h1 : (a.val : ℤ) + t < 2 ^ n) :
    v769418 n j (a + (t : ZMod (2 ^ n)), h) = v769418 n j (a, h) + ((1 * t : ℤ) : ZMod (2 ^ j)) := by
  have w573381 := w990853 a t h0 h1
  have e : ((((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ℤ)) =
      (a.val : ℤ) + t + 2 ^ n * h.val := by
    rw [Nat.cast_add, Nat.cast_mul, w573381]
    push_cast
    ring
  unfold v769418
  calc (((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ZMod (2 ^ j))
      = ((((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ℤ) : ZMod (2 ^ j)) :=
        (Int.cast_natCast _).symm
    _ = (((a.val : ℤ) + t + 2 ^ n * h.val : ℤ) : ZMod (2 ^ j)) := by rw [e]
    _ = ((a.val + 2 ^ n * h.val : ℕ) : ZMod (2 ^ j)) + ((1 * t : ℤ) : ZMod (2 ^ j)) := by
        push_cast
        ring

theorem w932314 {κ m N n : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, n ≤ k i)
    {𝓔 : Finset (w536022 κ m → ℤ)} (p : w135607 κ m n × Top κ m k n) (x : w799124 𝓔 N)
    (h : ∀ α, 0 ≤ ((p.1 α).val : ℤ) + w877402 𝓔 N x α ∧ ((p.1 α).val : ℤ) + w877402 𝓔 N x α < 2 ^ n) :
    w893619 𝓔 N p x = (w771594 hk).symm (w345773 1 (w771594 hk p) x) := by
  rw [Equiv.eq_symm_apply]
  funext α
  show w771594 hk (w893619 𝓔 N p x) α = w771594 hk p α + ((1 * w877402 𝓔 N x α : ℤ) : ZMod (2 ^ k α.2))
  rw [w476884, w476884]
  exact w131399 (p.1 α) (p.2 α) _ (h α).1 (h α).2

theorem w308131 {n : ℕ} (t : ℤ) :
    ((Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card : ℤ) ≤ |t| := by
  rcases le_or_gt 0 t with ht | ht
  · have hsub : (Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card ≤
        (Finset.Ico ((2 : ℤ) ^ n - t) (2 ^ n)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a.val : ℤ))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at ha ⊢
        have h1 : (a.val : ℤ) < 2 ^ n := by exact_mod_cast ZMod.val_lt a
        generalize (2 : ℤ) ^ n = P at *
        omega
      · intro a _ b _ hab
        exact ZMod.val_injective _ (by simp only at hab; exact_mod_cast hab)
    calc _ ≤ ((Finset.Ico ((2 : ℤ) ^ n - t) (2 ^ n)).card : ℤ) := by exact_mod_cast hsub
      _ = |t| := by rw [Int.card_Ico, sub_sub_cancel, Int.toNat_of_nonneg ht, abs_of_nonneg ht]
  · have hsub : (Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card ≤
        (Finset.Ico (0 : ℤ) (-t)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a.val : ℤ))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at ha ⊢
        have h1 : (a.val : ℤ) < 2 ^ n := by exact_mod_cast ZMod.val_lt a
        generalize (2 : ℤ) ^ n = P at *
        omega
      · intro a _ b _ hab
        exact ZMod.val_injective _ (by simp only at hab; exact_mod_cast hab)
    calc _ ≤ ((Finset.Ico (0 : ℤ) (-t)).card : ℤ) := by exact_mod_cast hsub
      _ = |t| := by rw [Int.card_Ico, sub_zero, Int.toNat_of_nonneg (by omega), abs_of_neg ht]

theorem w999614 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] {M : ℕ} [NeZero M]
    (i : ι) (Q : ZMod M → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : (ι → ZMod M) × T => Q (p.1 i)).card * M =
      (Finset.univ.filter Q).card * Fintype.card ((ι → ZMod M) × T) := by
  let e : (ι → ZMod M) × T ≃ ZMod M × (({ j // j ≠ i } → ZMod M) × T) :=
    (Equiv.prodCongr (Equiv.piSplitAt i _) (Equiv.refl T)).trans (Equiv.prodAssoc _ _ _)
  have h1 := Fintype.card_congr ((e.subtypeEquiv (p := fun p => Q (p.1 i)) (q := fun s => Q s.1)
    (fun _ => Iff.rfl)).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := Q)))
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype] at h1
  have h2 : Fintype.card ((ι → ZMod M) × T) = M * Fintype.card (({ j // j ≠ i } → ZMod M) × T) := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

end w429065

open Classical in
theorem w372724 {κ m N n : ℕ} [NeZero N] {k : Fin (m + 1) → ℕ} (hk : ∀ i, n ≤ k i)
    {𝓔 : Finset (w536022 κ m → ℤ)} {w223642 : ℝ} (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) :
    ((Finset.univ.filter fun p : (w135607 κ m n × Top κ m k n) × w799124 𝓔 N =>
        w893619 𝓔 N p.1 p.2 ≠ (w771594 hk).symm (w345773 1 (w771594 hk p.1) p.2)).card : ℝ) ≤
      Fintype.card (w536022 κ m) * max w223642 0 / 2 ^ n *
        (Fintype.card (w135607 κ m n × Top κ m k n) * Fintype.card (w799124 𝓔 N)) := by
  let S : w799124 𝓔 N × w536022 κ m → Finset ((w135607 κ m n × Top κ m k n) × w799124 𝓔 N) := fun xa =>
    (Finset.univ.filter fun p : w135607 κ m n × Top κ m k n =>
      ¬ (0 ≤ ((p.1 xa.2).val : ℤ) + w877402 𝓔 N xa.1 xa.2 ∧
        ((p.1 xa.2).val : ℤ) + w877402 𝓔 N xa.1 xa.2 < 2 ^ n)) ×ˢ {xa.1}
  have hsub : (Finset.univ.filter fun p : (w135607 κ m n × Top κ m k n) × w799124 𝓔 N =>
      w893619 𝓔 N p.1 p.2 ≠ (w771594 hk).symm (w345773 1 (w771594 hk p.1) p.2)) ⊆
      Finset.univ.biUnion S := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hex : ∃ α, ¬ (0 ≤ ((q.1.1 α).val : ℤ) + w877402 𝓔 N q.2 α ∧
        ((q.1.1 α).val : ℤ) + w877402 𝓔 N q.2 α < 2 ^ n) := by
      by_contra hno
      exact hq.2 (w429065.w932314 hk q.1 q.2 fun α => by
        by_contra hα
        exact hno ⟨α, hα⟩)
    obtain ⟨α, hα⟩ := hex
    rw [Finset.mem_biUnion]
    exact ⟨(q.2, α), Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, Finset.mem_singleton_self _⟩⟩
  have w220495 : ∀ xa : w799124 𝓔 N × w536022 κ m, ((S xa).card : ℝ) ≤
      max w223642 0 / 2 ^ n * (Fintype.card (w135607 κ m n × Top κ m k n) : ℝ) := by
    intro xa
    have hc : (S xa).card = (Finset.univ.filter fun p : w135607 κ m n × Top κ m k n =>
        ¬ (0 ≤ ((p.1 xa.2).val : ℤ) + w877402 𝓔 N xa.1 xa.2 ∧
          ((p.1 xa.2).val : ℤ) + w877402 𝓔 N xa.1 xa.2 < 2 ^ n)).card := by
      simp only [S, Finset.card_product, Finset.card_singleton, mul_one]
    have hf := w429065.w999614 (T := Top κ m k n) (M := 2 ^ n) xa.2
      (fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + w877402 𝓔 N xa.1 xa.2 ∧
        (a.val : ℤ) + w877402 𝓔 N xa.1 xa.2 < 2 ^ n))
    beta_reduce at hf
    have hb := w429065.w308131 (n := n) (w877402 𝓔 N xa.1 xa.2)
    have hA : ((Finset.univ.filter fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + w877402 𝓔 N xa.1 xa.2 ∧
        (a.val : ℤ) + w877402 𝓔 N xa.1 xa.2 < 2 ^ n)).card : ℝ) ≤ max w223642 0 := by
      have h1 : ((Finset.univ.filter fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + w877402 𝓔 N xa.1 xa.2 ∧
          (a.val : ℤ) + w877402 𝓔 N xa.1 xa.2 < 2 ^ n)).card : ℝ) ≤
          ((|w877402 𝓔 N xa.1 xa.2| : ℤ) : ℝ) := by exact_mod_cast hb
      rw [Int.cast_abs] at h1
      exact h1.trans ((hR xa.1 xa.2).trans (le_max_left _ _))
    have hf' := congrArg (Nat.cast : ℕ → ℝ) hf
    push_cast at hf'
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity), hf']
    exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  calc _ ≤ ((Finset.univ.biUnion S).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ xa, ((S xa).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ w233844 : w799124 𝓔 N × w536022 κ m, max w223642 0 / 2 ^ n * (Fintype.card (w135607 κ m n × Top κ m k n) : ℝ) :=
        Finset.sum_le_sum fun xa _ => w220495 xa
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod (w799124 𝓔 N) (w536022 κ m), nsmul_eq_mul]
        push_cast
        ring

end w920300.Filter.w578975
