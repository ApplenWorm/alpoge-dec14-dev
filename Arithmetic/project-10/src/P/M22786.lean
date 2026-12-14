module

public import P.M58773
public import P.M06569

@[expose] public section

namespace w357961.v810778.v155653
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

lemma w231716 {w779882 Λ A w536022 : Type} [Fintype w779882] [Fintype A] [Fintype w536022] {sd : Λ → Bool} (G : (Λ → F) → A → w654877)
    (nm : (Λ → F) → A → w536022 → F) (b : (w536022 → F) → ℝ)
    (hb : ∀ ν, v468098 sd (b ν) fun z => ∑ a, v777704 (nm z a = ν) * G z a) (P : (w779882 → Λ → F) → (w779882 → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    v468098 (fun p : w779882 × Λ => sd p.2) (B + (card w779882 * card w536022 : ℕ)) fun z =>
      ∑ a : w779882 → A, v777704 (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let w754132 : (w779882 → w536022 → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, v468098 (fun p : w779882 × Λ => sd p.2) B fun z => v777704 (w754132 ν) *
      ∏ t, ∑ a, v777704 (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : w754132 ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((v468098.v227210 fun t => (hb (ν t)).w876644 (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [w147641 hν, one_mul]
      simpa only [e] using hB z a p g
    · exact v468098.v665726.congr fun _ => by rw [w689352 hν, zero_mul]
  refine (v468098.w982453 (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← w763400, mul_sum, prod_mul_distrib, w781523, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (v777704 (w754132 _)), w963056]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (w279204 ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def v602423 (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def v704056 (x : v188849 T → Q × Λ ⊕ Bool × Q × S → F) (t : v188849 T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (v602423 t.2 v)

lemma w164727 [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((v188849 T × Q) × (Λ ⊕ Bool × S) → F) → w654877} (c : Bool)
    (H : v468098 (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    w459961 (card (v188849 T → Q × S → F) / 2 ^ Δ) (fun (q : (v188849 T → Q × Λ → F) × (v188849 T → Q × S → F)) b =>
      Φ fun p => v704056 (v769418 q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((w459961.comp H (fun q p => v704056 (v769418 q.1 q.2 q.2) p.1 p.2) fun b p => v704056 (v769418 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, w873192, w873192]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma w408337 [Fintype Q] [Fintype Λ] [Fintype S] {A w536022 : Type} [Fintype A] [Fintype w536022] {w196953 : Frame}
    {h i c m m' : ℕ} (hF : w196953.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → w654877)
    (nm : (Λ ⊕ Bool × S → F) → A → w536022 → F) (b : (w536022 → F) → Bool → ℝ)
    (hG : ∀ z a, w988864 0 i (G z a) ∧ w225675 w196953.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (v188849 T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, v468098 (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, v777704 (nm z a = ν) * G z a)
    (w488775 w161820 : (v188849 T × Q → Λ ⊕ Bool × S → F) → (v188849 T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (w488775 z a → w488775 z' a') ∧ (w161820 z' a' → w161820 z a))
    (hB : ∀ z a, w488775 z a → ¬ w161820 z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - w196953.Δ - (card (v188849 T × Q) * card w536022 : ℕ))) :
    w379601 w196953 h i 1 c
      (fun z a a' => ∑ y, v777704 (w488775 (v704056 (v769418 z a a')) y) * ∏ t, G (v704056 (v769418 z a a') t) (y t))
      fun z a a' => ∑ y, v777704 (w488775 (v704056 (v769418 z a a')) y ∧ w161820 (v704056 (v769418 z a a')) y) *
        ∏ t, G (v704056 (v769418 z a a') t) (y t) := by
  let sd : (v188849 T × Q → Λ ⊕ Bool × S → F) → (v188849 T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => w488775 z a ∧ ¬ w161820 z a ∧ sd z a = c
  have cut := fun c => w164727 (Δ := w196953.Δ) c (w231716 G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - w196953.Δ - (card (v188849 T × Q) * card w536022 : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have f670928 : ∀ (R : (v188849 T × Q → A) → Prop) (z : v188849 T × Q → _), w988864 0 i (∑ y, v777704 (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => w988864.v078602 fun _ _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun _ _ => (hG _ _).1)
  have w962180 : ∀ (R : (v188849 T × Q → A) → Prop) (z : v188849 T × Q → _),
      w225675 w196953.D (∑ y, v777704 (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (v188849 T × Q) * (m' + m)) := fun R z => by
    refine (w645316 _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (v188849 T × Q)) fun y _ => ?_).trans ?_)
    · refine w162205.trans ((mul_le_of_le_one_left (w603083 _ _) (w345654 _)).trans ?_)
      refine (w493967 _ _).trans ((prod_le_prod₀ (fun _ _ => w603083 _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, w873192, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine w379601.drop (w407988 := fun z a a' => ∑ y, v777704 (P false (v704056 (v769418 z a a')) y) * ∏ t, G (v704056 (v769418 z a a') t) (y t))
    (w927134 := fun z a a' => ∑ y, v777704 (P true (v704056 (v769418 z a a')) y) * ∏ t, G (v704056 (v769418 z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨f670928 _ _, f670928 _ _, f670928 _ _⟩) (fun _ _ _ => ⟨w962180 _ _, w962180 _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize v704056 (v769418 z a a') = x
  by_cases h1 : w488775 x y <;> by_cases h2 : w161820 x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end w357961.v810778.v155653
