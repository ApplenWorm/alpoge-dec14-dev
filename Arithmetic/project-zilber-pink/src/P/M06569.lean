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
    v860484 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) :=
  fun x => h (r x)

lemma w289564 {p : w049791} {h u u' σ : ℕ} (H : p.w077896 h u σ) (e : u' ≤ u) : p.w077896 h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma w873192 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

def w279984 {w779882 A : Type} [Fintype w779882] (n : A → Bool → ℕ) (σ : ℕ) (a : w779882 → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma w987370 {w196953 : Frame} {h i c u m m' σ : ℕ} {p : w049791} {Z w292459 w779882 X A₁ A₂ : Type} [Fintype Z] [Fintype w292459]
    [Fintype w779882] [Fintype A₁] [Fintype A₂] {f : X → w654877} {F₁ : X → A₁ → w654877} {G : X × A₁ → A₂ → w654877}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : v860484 w196953.D i p u m f F₁ fun _ => n₁)
    (E₂ : v860484 w196953.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : w196953.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card w779882 * (m' + m + u * (p.m + 2)) + w196953.s ≤ h)
    (hp : p.w077896 h (card w779882 * u) σ) (ρ : Z × w292459 × w292459 → w779882 → X) :
    w379601 w196953 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : w779882 → A₁, ∑ y₂ : w779882 → A₂,
      v777704 (w279984 n₁ σ y₁ ∧ w279984 n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.v121055 le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.v121055 (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (v860484.v227210 fun t => w195922 E₁ fun q : Z × w292459 × w292459 => ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card w779882 * m')]) hp
  have hn : ∀ q : Z × w292459 × w292459, ∑ y₁ : w779882 → A₁, w225675 w196953.D (v777704 (w279984 n₁ σ y₁) : w654877) ≤ 2 ^ (card w779882 * m') := by
    intro q
    calc ∑ y₁ : w779882 → A₁, w225675 w196953.D (v777704 (w279984 n₁ σ y₁) : w654877) ≤ ∑ w951839 : w779882 → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ => w345654 _
      _ = card (w779882 → A₁) := by simp
      _ ≤ 2 ^ (card w779882 * m') := by
          rw [w873192, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (v860484.v227210 fun t => w195922 E₂ fun x : (Z × w292459 × w292459) × (w779882 → A₁) => (ρ x.1 t, x.2 t)).v586620
    (fun _ y₁ => v777704 (w279984 n₁ σ y₁)) (fun q y₁ => (q, y₁))
    (fun _ y₁ => by unfold v777704; split_ifs; exacts [by exact_mod_cast w988864.v456241 (1 : ℤ), w988864.v665726]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  simp only [w279984, ← mul_assoc, w123454, and_comm]

end
end w357961.v810778.v155653
