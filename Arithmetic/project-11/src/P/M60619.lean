import P.M88220

section

noncomputable section
namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697
open MvPolynomial w439130.V.w618655

namespace w680307

def w609506 (g : ℕ) : ℕ := (4 * g + 1) ^ 2

theorem w689715 : Monotone w609506 := fun _ _ h => Nat.pow_le_pow_left (by omega) 2

theorem w310166 (g : ℕ) : g ≤ w609506 g := by
  unfold w609506
  nlinarith

theorem w239824 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : w609506 b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w609506
  rcases Nat.lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · calc (4 * b + 1) ^ 2 ≤ ((b + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = (b + 2) ^ 4 := by ring
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w726296 {G : ℕ → ℕ} (hG : w767388 G) {k g : ℕ} (hk : k ≤ g) :
    w609506^[k] g ≤ w126701 G g := by
  have w759487 : id ≤ G := fun b => le_trans (w310166 b) (w239824 hG b)
  have w832365 : k ≤ G^[99] g := le_trans hk (Function.id_le_iterate_of_id_le w759487 99 g)
  calc w609506^[k] g ≤ G^[k] g := Monotone.iterate_le_of_le w689715 (w239824 hG) k g
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le w759487 w832365 g
    _ = w126701 G g := rfl

theorem w911381 {M : Type} [CommMonoid M] {d k : ℕ} (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm]

theorem w372432 (w727006 : w450958) (roots : w018697.w428606) (k : ℕ) :
    ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ),
        d + k ≤ g → v992012 g H →
      ∃ R : MvPolynomial τ ℤ, v992012 (w609506^[k] g) R ∧ ∀ (A : Type) [CommRing A]
          (z : Fin d → A) (y : τ → A),
        y ∘ u = w018697.v716576 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H := by
  induction k with
  | zero =>
    intro g d τ u H _ hH
    refine ⟨rename (Sum.elim Fin.elim0 id) H,
        (w727006 (Fin 0 ⊕ τ) τ g g H H).2.2.2.2.2.2.2.2.2.1 hH _, ?_⟩
    intro A _ z y _
    rw [Fintype.prod_unique, aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    intro g d τ u H hdk hH
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    obtain ⟨R₁, hR₁, hv₁⟩ := roots g d (Fin k ⊕ τ) (Sum.inr ∘ u) (rename ρ H)
      ((w727006 (Fin (k + 1) ⊕ τ) (Option (Fin k ⊕ τ)) g g H H).2.2.2.2.2.2.2.2.2.1 hH ρ)
    have hR₁' : v992012 (w609506 g) R₁ :=
      (w727006 (Fin k ⊕ τ) (Fin k ⊕ τ) _ _ R₁ R₁).1 (Nat.pow_le_pow_left (by omega) 2) hR₁
    obtain ⟨R, hR, w573381⟩ := ih (w609506 g) d τ u R₁ (by have := w310166 g; omega) hR₁'
    refine ⟨R, hR, ?_⟩
    intro A _ z y hy
    rw [w573381 A z y hy, w911381]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hv₁ A z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

end w680307

theorem w299494 : w018697.w680307 := by
  intro w727006 roots G G' w513829 g d k τ u H hdk hH
  obtain ⟨R, hR, w573381⟩ := w680307.w372432 w727006 roots k g d τ u H hdk hH
  refine ⟨R, (w727006 τ τ _ _ R R).1 ?_ hR, w573381⟩
  calc w680307.w609506^[k] g ≤ w126701 G g :=
        w680307.w726296 w513829.1 (by omega)
    _ ≤ G' g := w513829.2 g

end w403962.w179356.w018697
