import P.M32608

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [Algebra Ω L] [Algebra w687479 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] (W : w696482 w687479)
def w820043 (t : τ → Ω) (y : κ → R) (m N : ℕ) (P : ∀ p [w878349 (W Ω p) (W R p)], (w452652 (W R p) →+ w452652 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] C j J, w033648 p (w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → J + N = (m - 1) * j + 1 → P p C J
def v379560 (V : Submodule Ω R) (p : ℕ) (F : Set (w452652 (W R p))) : Set R := {g | g ∈ V ∧ g ∈ W R p ∧ w398963 _ g ∈ F}
def w591806 (ι : I → R →ₐ[Ω] L) (p : ℕ) (F : Set R) (M : Set L) : Prop := ∀ [w878349 (W Ω p) (W L p)] (T : Submodule (w452652 (W Ω p)) (w452652 (W L p))),
  T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F) ∧ a = w398963 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ w398963 (W L p) '' M}
def w366016 (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) : Prop :=
  w820043 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ g ∈ w199037 (W Ω p) (W R p) V ^ (J - i) * w199037 _ _ (K i), C g ∈ w199037 (W Ω p) (W R p) V
def w449706 (t : τ → Ω) (y : κ → R) (m N : ℕ) (E K : Submodule Ω R) : Prop :=
  w820043 W t y m N fun p _ C J => w813283 p (w398963 _ ∘ y) C (w199037 (W Ω p) (W R p) E ^ J * w199037 _ _ K) (w199037 _ _ E)
end
def w197272 : Prop := w671555 w687479 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, v035323 W → ∀ M (x : Fin M → R) θ e N l (K : Submodule Ω R), w558391 Ω y (D ·) x θ e N →
  ∀ m, m = e * (Fintype.card κ + 2) + 1 → ∀ d ∈ v657442 Ω x ^ (m * l), d ≠ 0 → θ ^ (m * l) * d ∈ K → w449706 W t y m (e * l) (w467740 Ω (D ·) x θ (Fintype.card κ + 2) 1) K
def w056011 : Prop := w671555 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, v035323 W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ w161820 D m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, w161820 D (m * (N + i)) (fun _ => 1) g) → w366016 W t y m N ρ V K
def w397929 : Prop := w671555 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, v035323 W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → v887503 (D' <| .inl ·) V K ρ → w366016 W t y m N ρ V K → w449706 W t y m N E (K 0) →
  w820043 W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (w452652 (W Ω p)) (w452652 (W R p))) (n : ℕ → ℕ), F 0 = w199037 _ _ E ∧ ∀ a, n a ≤ ρ ∧ w199037 _ _ E ≤ F a ∧ F a ≤ w199037 _ _ V ∧
    w446596 p (w398963 _ ∘ y) C (F a ^ (J - n a) * w199037 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def w885326 : Prop := w671555 w687479 fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, v035323 W → ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 w687479 Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule w687479 L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)], w591806 W ι p (v379560 W V p (w199037 (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule w687479 L), range t ⊆ range b → w366016 W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, w767388 w687479 t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, w767388 w687479 t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule w687479 L, M'.FG ∧
      (∀ g ∈ M', w767388 w687479 t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      w820043 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ w199037 (W Ω p) (W R p) V, ∀ F' ≤ w199037 (W Ω p) (W R p) V, w446596 p (w398963 _ ∘ y) C (F ^ (J - i) * w199037 _ _ (K i)) F' →
        w591806 W ι p (v379560 W V p F) M → w591806 W ι p (v379560 W V p F') M'
def w796709 : Prop := w846000 → w931621 → w896348 → w811516 → w870198 → w230445 → w383877 → w108477 → w197272 → w056011 → w397929 → w885326 → w350496
end w803620
