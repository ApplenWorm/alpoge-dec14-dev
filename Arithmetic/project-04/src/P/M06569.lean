module

public import P.M55284

@[expose] public section

namespace w357961.v810778.v155653
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

lemma w195922 {D i u m : ℕ} {p : w049791} {X X' A : Type} [Fintype A] {f : X → w654877} {f' : X → A → w654877}
    {n : X → A → Bool → ℕ} (h : v860484 D i p u m f f' n) (r : X' → X) :
    v860484 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma w289564 {p : w049791} {h u u' σ : ℕ} (H : p.w077896 h u σ) (e : u' ≤ u) : p.w077896 h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma w873192 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def w279984 {w779882 A : Type} [Fintype w779882] (n : A → Bool → ℕ) (σ : ℕ) (a : w779882 → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma w987370 {w196953 : Frame} {h i c u m m' σ : ℕ} {p : w049791} {Z w292459 w779882 X A₁ A₂ : Type} [Fintype Z] [Fintype w292459]
    [Fintype w779882] [Fintype A₁] [Fintype A₂] {f : X → w654877} {F₁ : X → A₁ → w654877} {G : X × A₁ → A₂ → w654877}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : v860484 w196953.D i p u m f F₁ fun _ => n₁)
    (E₂ : v860484 w196953.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : w196953.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card w779882 * (m' + m + u * (p.m + 2)) + w196953.s ≤ h)
    (hp : p.w077896 h (card w779882 * u) σ) (ρ : Z × w292459 × w292459 → w779882 → X) :
    w379601 w196953 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : w779882 → A₁, ∑ y₂ : w779882 → A₂,
      v777704 (w279984 n₁ σ y₁ ∧ w279984 n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card w779882 * m' + card w779882 * m) + card w779882 * u * (p.m + 2) + w196953.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have w459039 : w196953.Flat i (i + 1) h := hF.v121055 le_rfl (by omega) (by omega)
  have w367924 : w196953.Flat (i + 1) (i + 1 + 1) h := hF.v121055 (by omega) (by omega) le_rfl
  have R₁ := (v860484.v227210 fun t : w779882 => w195922 E₁ fun x => ρ x t).rw (h := h) (c := c) w459039 (by omega) hp
  have hn : ∀ _ : Z × w292459 × w292459, ∑ y₁ : w779882 → A₁, w225675 w196953.D (v777704 (w279984 n₁ σ y₁)) ≤ 2 ^ (card w779882 * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => w345654 _).trans ?_
    rw [card_univ, w873192, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((v860484.v227210 fun t : w779882 => w195922 E₂ fun x : w779882 → X × A₁ => x t).v586620
    (fun _ y₁ => v777704 (w279984 n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (w849728.v777704 _).f670928) hn).rw
    (h := h) (c := c) w367924 hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, w123454, and_comm]
  rfl

end
end w357961.v810778.v155653
