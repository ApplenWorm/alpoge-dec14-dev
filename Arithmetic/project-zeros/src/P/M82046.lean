module

public import P.M67794
public import P.M51423
import P.M65160
import P.M50049
import P.M68406
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w925054
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w649094 (w : w178017 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 (fun o i => E i o))
    {a : ℝ≥0} (ha : 0 < a) (b c : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ β, w849085 n (b β)) (hc : ∀ β, w849085 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ w357961.w560388.v383305 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (w637941 P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P)) =
      w855193 w P n (fun β i => (a • w631223 r (b β) (c β)) i)
        (fun _ => (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n))) E)
    (u : ZMod ((P : ℕ) ^ n)) :
    w926984 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P))) z
        (((u.val : ℕ) : w637941 P) : OnePoint (w637941 P)) =
      w855193 w P n (fun β i => ((3 * a) • w604572 r a (b β) (c β)) i) (fun _ => u) E := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have w836543 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      w920300.w047857.w786356 (-s) (w920300.w047857.w786356 s V) = V := by
    intro s V
    simp only [w920300.w047857.w786356]
    rw [Matrix.mulVec_mulVec, w920300.w047857.w700195, neg_add_cancel, w920300.w047857.w582252, Matrix.one_mulVec]
  have w610127 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      w920300.w047857.w786356 s (w920300.w047857.w786356 (-s) V) = V := by
    intro s V
    have := w836543 (-s) V
    rwa [neg_neg] at this
  let eT : ZMod ((P : ℕ) ^ n) → (((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) → ZMod ((P : ℕ) ^ n))) := fun s =>
    { toFun := fun f x => w920300.w047857.w786356 s (fun i => f ((x.1.1, i), x.1.2)) x.2
      invFun := fun g ν => w920300.w047857.w786356 (-s) (fun i => g ((ν.1.1, ν.2), i)) ν.1.2
      left_inv := fun f => funext fun ν => congrFun (w836543 s (fun i => f ((ν.1.1, i), ν.2))) ν.1.2
      right_inv := fun g => funext fun x => congrFun (w610127 s (fun i => g ((x.1.1, x.1.2), i))) x.2 }
  let eZ : ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (κ × (L ≃ₐ[ℚ] L) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f β i => f ((β.1, i), β.2)
      invFun := fun g ν => g (ν.1.1, ν.2) ν.1.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let w475920 : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) ≃ (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) :=
    { toFun := fun ν => ((ν.1.1, ν.2), ν.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w512847 : w369767 (fun ω (β : κ × (L ≃ₐ[ℚ] L)) (i : Fin (r + 1)) => E ((β.1, i), β.2) ω) :=
    w357961.w080701.w063112.w523873 hE eZ
  have w795422 : ∀ (T : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (_ : ∀ β i, w849085 n (T β i)) (s : ZMod ((P : ℕ) ^ n)),
      w855193 w P n T (fun _ => s) E =
        w.v886128.v896483 P n (fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
          (fun x ω => w920300.w047857.w786356 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) := by
    intro T hT s
    have hU : w369767 fun ω (x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1)) =>
        w920300.w047857.w786356 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2 := w357961.w080701.w063112.w523873 hE (eT s)
    rw [← w883580.w178017.w186621 w.v886128 P n w475920 (a := fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
      (fun x => hT _ _) (E := fun x ω => w920300.w047857.w786356 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) hU]
    rfl
  have hK1 : ∀ β i, w849085 n ((a • w631223 r (b β) (c β)) i) := fun β i =>
    w920300.v493898.w141530.w827942 a (hb β) (hc β) i
  have hK2 : ∀ β i, w849085 n (((3 * a) • w604572 r a (b β) (c β)) i) := fun β i =>
    w920300.v493898.w141530.w763489 ha (hb β) (hc β) (hb01 β) (fun j μ h => (hbs β j μ h).2) i
  have key := w805757 w.v886128 P h7 hn hrp w512847 ha (fun β => b β.1) (fun β => c β.1) (fun β => hb β.1)
    (fun β => hc β.1) (fun β => hb01 β.1) (fun β => hbs β.1) (fun β => hcb β.1) z
    (fun v => (hz v).trans (w795422 _ hK1 _)) ((u.val : ℕ) : ℤ)
  have e1 : ((((u.val : ℕ) : ℤ) : w637941 P)) = ((u.val : ℕ) : w637941 P) := Int.cast_natCast _
  have e2 : ((((u.val : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n)) = u := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e1, e2] at key
  rw [w795422 _ hK2 u]
  exact key

end w920300.v493898.w925054
