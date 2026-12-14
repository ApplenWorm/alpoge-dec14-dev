module
public import P.M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w056180

open w883580 w357961 w357961.w080701 w903466 w920300.Filter w920300.v193216

private theorem w043525 {n : ℕ} [NeZero n] (a : ZMod n) (w : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card ≤ w := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · intro c hc
      simpa using hc
    · intro b hb
      simpa using hb
    · intro c _
      simp
    · intro b _
      simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card
      ≤ (Finset.Ico (n - w) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ w := by
        rw [Nat.card_Ico]
        omega

private theorem w710974 {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (w573381 : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      simp
    · intro x _
      simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, w573381]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (w043525 (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem w117845 {κ m k N w990750 N₁ : ℕ} [NeZero w990750] (𝓔 : Finset (w536022 κ m → ℤ))
    (w563352 : Finset (w536022 κ k → ℤ)) (x : w799124 𝓔 N) (γ : w799124 w563352 w990750) (D : w536022 κ k → ZMod N₁)
    (h : ∀ β, (γ.2 β).val + (D β).val < w990750) :
    w897904 𝓔 N w563352 w990750 (w275601 (k := k) 𝓔 N x D) γ =
      w897904 𝓔 N w563352 w990750 x (w137588 (𝓔 := w563352) (N₁ := N₁) γ D) := by
  refine Prod.ext rfl (funext fun α => ?_)
  simp only [w897904, w275601, w137588, w961946, w269484, w877402]
  split_ifs with hα
  · have hβ := h (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)
    have w573381 : (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩) +
        ((D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val : ZMod w990750)).val =
        (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val + (D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hβ),
        Nat.mod_eq_of_lt hβ]
    rw [w573381]
    push_cast
    ring
  · simp

open Classical in
theorem w250805 {κ m k N w990750 N₁ : ℕ} [NeZero N] [NeZero w990750] [NeZero N₁] (𝓔 : Finset (w536022 κ m → ℤ))
    (w563352 : Finset (w536022 κ k → ℤ)) {τ : ℝ} (hτ : ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * w990750) :
    ((Finset.univ.filter fun p : w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁) =>
        w897904 𝓔 N w563352 w990750 (w275601 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          w897904 𝓔 N w563352 w990750 p.1 (w137588 (𝓔 := w563352) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (w799124 𝓔 N) * Fintype.card (w799124 w563352 w990750) * Fintype.card (w536022 κ k → ZMod N₁)) := by
  have w624311 : (0 : ℝ) < w990750 := Nat.cast_pos.mpr (NeZero.pos w990750)
  let S : w536022 κ k → Finset (w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => w990750 ≤ (p.2.1.2 β).val + (p.2.2 β).val
  have hS : ∀ β, w990750 * (S β).card ≤ N₁ * Fintype.card (w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁)) :=
    fun β => w710974
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Pi.single β c : w536022 κ k → ZMod w990750)))
        (Equiv.refl _)))
      (fun p : w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁) => p.2.1.2 β)
      (fun p : w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁) => (p.2.2 β).val) N₁ (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have w946336 : Fintype.card (w536022 κ k) = κ * (k + 1) := by
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (w799124 𝓔 N) : ℝ) * Fintype.card (w799124 w563352 w990750) * Fintype.card (w536022 κ k → ZMod N₁) =
      (Fintype.card (w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁)) : ℝ) := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hP]
  have hsum : w990750 * ∑ β, (S β).card ≤
      κ * (k + 1) * N₁ * Fintype.card (w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, w990750 * (S β).card
        ≤ ∑ _β : w536022 κ k, N₁ * Fintype.card (w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, w946336, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁) =>
        w897904 𝓔 N w563352 w990750 (w275601 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          w897904 𝓔 N w563352 w990750 p.1 (w137588 (𝓔 := w563352) (N₁ := N₁) p.2.1 p.2.2)).card ≤ ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra w713276
    simp only [not_exists, not_le] at w713276
    exact hp (w117845 𝓔 w563352 p.1 p.2.1 p.2.2 w713276)
  have w137697 : (w990750 : ℝ) * ((Finset.univ.filter fun p : w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁) =>
        w897904 𝓔 N w563352 w990750 (w275601 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          w897904 𝓔 N w563352 w990750 p.1 (w137588 (𝓔 := w563352) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      ((κ * (k + 1) * N₁ : ℕ) : ℝ) * Fintype.card (w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left w990750 hcard).trans hsum
  have w493388 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (w799124 𝓔 N × w799124 w563352 w990750 × (w536022 κ k → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ w624311
  calc _ ≤ _ := w137697
    _ ≤ _ := w493388
    _ = _ := by ring

end w920300.v193216.w056180
