module

public import P.M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w935144

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

theorem w644575 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] (i : σ) (s : Finset (ZMod n)) :
    (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card * n = s.card * Fintype.card (σ → ZMod n) := by
  have h1 : (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card =
      s.card * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.funSplitAt i (ZMod n)).subtypeEquiv (p := fun a => a i ∈ s)
        (q := fun p => p.1 ∈ s) (fun a => Iff.rfl)),
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => x ∈ s)), Fintype.card_prod]
    simp
  have h2 : Fintype.card (σ → ZMod n) = n * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i (ZMod n)), Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

theorem w339844 {n : ℕ} [NeZero n] (v : ℕ) :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_coe] at hx
          have := ZMod.val_lt x
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_Ico, Finset.mem_coe]
          omega
        · intro x _ y _ h
          exact ZMod.val_injective n h
    _ = n - (n - v) := Nat.card_Ico _ _
    _ ≤ v := by omega

theorem w770931 {σ : Type} {Q w397086 q₂ : ℕ} [NeZero Q] [NeZero w397086] [NeZero q₂]
    (x : σ → ZMod Q) (a : σ → ZMod w397086) (b : σ → ZMod q₂) (h : ∀ i, (a i).val + (b i).val < w397086) :
    w961946 (w961946 x a) b = w961946 x (w961946 a b) := by
  funext i
  have hi := h i
  have hbv : (((b i).val : ℕ) : ZMod w397086).val = (b i).val := ZMod.val_cast_of_lt (by omega)
  simp only [w961946]
  rw [ZMod.val_add, hbv, Nat.mod_eq_of_lt hi]
  push_cast
  ring

theorem w747504 {σ : Type} [Fintype σ] [DecidableEq σ] {Q w397086 q₂ : ℕ} [NeZero Q] [NeZero w397086] [NeZero q₂] {t : ℝ}
    (ht : (q₂ : ℝ) ≤ t * w397086) :
    ((Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) × (w502244.Box fun _ : σ => w397086) ×
        (w502244.Box fun _ : σ => q₂) => w961946 (w961946 p.1 p.2.1) p.2.2 ≠ w961946 p.1 (w961946 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * t) * (Fintype.card (w502244.Box fun _ : σ => Q) * Fintype.card (w502244.Box fun _ : σ => w397086) *
        Fintype.card (w502244.Box fun _ : σ => q₂)) := by
  set w825476 := Fintype.card (w502244.Box fun _ : σ => Q)
  set w839784 := Fintype.card (w502244.Box fun _ : σ => w397086)
  set N2 := Fintype.card (w502244.Box fun _ : σ => q₂)
  have w603770 : ∀ i : σ, (Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) × (w502244.Box fun _ : σ => w397086) ×
      (w502244.Box fun _ : σ => q₂) => w397086 ≤ (p.2.1 i).val + (p.2.2 i).val).card * w397086 ≤ q₂ * (w825476 * w839784 * N2) := by
    intro i
    have hinner : ∀ b : w502244.Box fun _ : σ => q₂,
        (Finset.univ.filter fun a : w502244.Box (fun _ : σ => w397086) => w397086 ≤ (a i).val + (b i).val).card * w397086 ≤
          q₂ * w839784 := by
      intro b
      have hs := w339844 (n := w397086) (b i).val
      have hb : (b i).val < q₂ := ZMod.val_lt _
      have h1 := w644575 (σ := σ) (n := w397086) i (Finset.univ.filter fun x : ZMod w397086 => w397086 ≤ x.val + (b i).val)
      have heq : (Finset.univ.filter fun a : w502244.Box (fun _ : σ => w397086) => w397086 ≤ (a i).val + (b i).val) =
          Finset.univ.filter fun a : σ → ZMod w397086 =>
            a i ∈ Finset.univ.filter fun x : ZMod w397086 => w397086 ≤ x.val + (b i).val := by
        ext a
        simp
      rw [heq, h1]
      exact Nat.mul_le_mul_right _ (hs.trans hb.le)
    have w728137 : (Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) × (w502244.Box fun _ : σ => w397086) ×
        (w502244.Box fun _ : σ => q₂) => w397086 ≤ (p.2.1 i).val + (p.2.2 i).val) =
        (Finset.univ : Finset (w502244.Box fun _ : σ => Q)) ×ˢ
          (Finset.univ.filter fun r : (w502244.Box fun _ : σ => w397086) × (w502244.Box fun _ : σ => q₂) =>
            w397086 ≤ (r.1 i).val + (r.2 i).val) := by
      ext p
      simp
    have hsum : (Finset.univ.filter fun r : (w502244.Box fun _ : σ => w397086) × (w502244.Box fun _ : σ => q₂) =>
        w397086 ≤ (r.1 i).val + (r.2 i).val).card =
        ∑ b : w502244.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : w502244.Box (fun _ : σ => w397086) => w397086 ≤ (a i).val + (b i).val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    rw [w728137, Finset.card_product, Finset.card_univ, hsum, mul_assoc, Finset.sum_mul]
    calc w825476 * ∑ b : w502244.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : w502244.Box (fun _ : σ => w397086) => w397086 ≤ (a i).val + (b i).val).card * w397086 ≤
        w825476 * ∑ _b : w502244.Box (fun _ : σ => q₂), q₂ * w839784 :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hinner b)
      _ = q₂ * (w825476 * w839784 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
  have hsub : (Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) × (w502244.Box fun _ : σ => w397086) ×
      (w502244.Box fun _ : σ => q₂) => w961946 (w961946 p.1 p.2.1) p.2.2 ≠ w961946 p.1 (w961946 p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun i : σ => Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) ×
        (w502244.Box fun _ : σ => w397086) × (w502244.Box fun _ : σ => q₂) => w397086 ≤ (p.2.1 i).val + (p.2.2 i).val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra w713276
    push_neg at w713276
    exact hp (w770931 p.1 p.2.1 p.2.2 w713276)
  have w884245 : (0 : ℝ) < w397086 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w397086)
  have hN : (0 : ℝ) ≤ (w825476 * w839784 * N2 : ℕ) := Nat.cast_nonneg _
  have hWr : ∀ i : σ, ((Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) × (w502244.Box fun _ : σ => w397086) ×
      (w502244.Box fun _ : σ => q₂) => w397086 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℝ) ≤
        t * (w825476 * w839784 * N2 : ℕ) := by
    intro i
    have h := w603770 i
    have hr : (((Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) × (w502244.Box fun _ : σ => w397086) ×
        (w502244.Box fun _ : σ => q₂) => w397086 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) * w397086 ≤
          (q₂ : ℝ) * (w825476 * w839784 * N2 : ℕ) := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ w884245
    calc _ ≤ (q₂ : ℝ) * (w825476 * w839784 * N2 : ℕ) := hr
      _ ≤ (t * w397086) * (w825476 * w839784 * N2 : ℕ) := mul_le_mul_of_nonneg_right ht hN
      _ = t * (w825476 * w839784 * N2 : ℕ) * w397086 := by ring
  calc ((Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) × (w502244.Box fun _ : σ => w397086) ×
        (w502244.Box fun _ : σ => q₂) => w961946 (w961946 p.1 p.2.1) p.2.2 ≠ w961946 p.1 (w961946 p.2.1 p.2.2)).card : ℝ)
      ≤ ((∑ i : σ, (Finset.univ.filter fun p : (w502244.Box fun _ : σ => Q) × (w502244.Box fun _ : σ => w397086) ×
          (w502244.Box fun _ : σ => q₂) => w397086 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : σ, t * (w825476 * w839784 * N2 : ℕ) := by
        push_cast
        exact Finset.sum_le_sum fun i _ => by exact_mod_cast hWr i
    _ = (Fintype.card σ * t) * (w825476 * w839784 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

end w920300.v468098.w935144
