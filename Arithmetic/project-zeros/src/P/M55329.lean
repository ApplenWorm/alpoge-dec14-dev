module
public import P.M28661

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w920300.v477383.w103652
open w357961 w357961.w080701

abbrev w172546 (I : Finset v642603) : Type := (n : I) → Fin (w855532.size (n : v642603))

theorem w741378 {S : Finset v642603} {ω ω' : w131897} : (v187697 S) ω ω' ↔ ∀ n ∉ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m
    funext m
    exact h m.1 m.2

theorem w947243 {S : Finset v642603} {ω ω' : w131897} : (w253013 S) ω ω' ↔ ∀ n ∈ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : S => ω m) = fun m : S => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : S => ω m) = fun m : S => ω' m
    funext m
    exact h m.1 m.2

theorem w185627 {g : Equiv.Perm w131897} {S : Finset v642603} (h₁ : ∀ ω, ∀ n ∉ S, g ω n = ω n)
    (h₂ : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → ∀ n ∈ S, g ω n = g ω' n) : Renaming g S :=
  ⟨fun ω => w741378.2 (h₁ ω), fun ω ω' h => w947243.2 (h₂ ω ω' (w947243.1 h))⟩

def v569708 (I : Finset v642603) (ω : w131897) (x : w172546 I) : w131897 := fun n => if h : n ∈ I then x ⟨n, h⟩ else ω n

theorem w599090 (I : Finset v642603) (ω : w131897) : v569708 I ω (w886509 I ω) = ω := by
  funext n
  unfold v569708 w886509
  split_ifs <;> rfl

theorem w874578 (I : Finset v642603) (ω : w131897) (x : w172546 I) : w886509 I (v569708 I ω x) = x := by
  funext n
  simp [v569708, w886509, n.2]

theorem w475804 {I : Finset v642603} (ω : w131897) (x : w172546 I) {n : v642603} (h : n ∉ I) : v569708 I ω x n = ω n := by
  simp [v569708, h]

theorem w288698 {I : Finset v642603} (ω : w131897) (x : w172546 I) {n : v642603} (h : n ∈ I) : v569708 I ω x n = x ⟨n, h⟩ := by
  simp [v569708, h]

theorem w687853 (I : Finset v642603) (ω : w131897) (x y : w172546 I) : v569708 I (v569708 I ω x) y = v569708 I ω y := by
  funext n
  unfold v569708
  split_ifs <;> rfl

def v224228 (I : Finset v642603) (Φ : w131897 → Equiv.Perm (w172546 I))
    (hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω') : Equiv.Perm w131897 where
  toFun ω := v569708 I ω (Φ ω (w886509 I ω))
  invFun ω := v569708 I ω ((Φ ω).symm (w886509 I ω))
  left_inv ω := by
    have h : Φ (v569708 I ω (Φ ω (w886509 I ω))) = Φ ω := hΦ _ _ fun n hn => w475804 _ _ hn
    simp only [h, w874578, Equiv.symm_apply_apply, w687853, w599090]
  right_inv ω := by
    have h : Φ (v569708 I ω ((Φ ω).symm (w886509 I ω))) = Φ ω := hΦ _ _ fun n hn => w475804 _ _ hn
    simp only [h, w874578, Equiv.apply_symm_apply, w687853, w599090]

section Twist

variable {I : Finset v642603} {Φ : w131897 → Equiv.Perm (w172546 I)} {hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω'}

theorem w241703 (ω : w131897) : v224228 I Φ hΦ ω = v569708 I ω (Φ ω (w886509 I ω)) := rfl

theorem w355595 (ω : w131897) : (v224228 I Φ hΦ).symm ω = v569708 I ω ((Φ ω).symm (w886509 I ω)) := rfl

theorem w555458 {S : Finset v642603} (hIS : I ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → Φ ω = Φ ω') :
    Renaming (v224228 I Φ hΦ) S := by
  refine w185627 (fun ω n hn => w475804 _ _ fun h => hn (hIS h)) fun ω ω' h n hn => ?_
  rw [w241703, w241703, hS ω ω' h]
  have hx : w886509 I ω = w886509 I ω' := funext fun m => h m.1 (hIS m.2)
  rw [hx]
  by_cases hn' : n ∈ I
  · rw [w288698 _ _ hn', w288698 _ _ hn']
  · rw [w475804 _ _ hn', w475804 _ _ hn', h n hn]

end Twist

def w364621 (D : Finset v642603) (σ : w131897 → (n : v642603) → Equiv.Perm (Fin (w855532.size n)))
    (hD : ∀ ω n, n ∉ D → σ ω n = 1) (hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω') : Equiv.Perm w131897 where
  toFun ω n := σ ω n (ω n)
  invFun ω n := (σ ω n).symm (ω n)
  left_inv ω := by
    have h : σ (fun n => σ ω n (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.symm_apply_apply]
  right_inv ω := by
    have h : σ (fun n => (σ ω n).symm (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.apply_symm_apply]

section w351293

variable {D : Finset v642603} {σ : w131897 → (n : v642603) → Equiv.Perm (Fin (w855532.size n))}
  {hD : ∀ ω n, n ∉ D → σ ω n = 1} {hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω'}

theorem w850968 (ω : w131897) (n : v642603) : w364621 D σ hD hσ ω n = σ ω n (ω n) := rfl

theorem w324538 (ω : w131897) (n : v642603) : (w364621 D σ hD hσ).symm ω n = (σ ω n).symm (ω n) := rfl

theorem w393079 (ω : w131897) {n : v642603} (hn : n ∉ D) : w364621 D σ hD hσ ω n = ω n := by
  rw [w850968, hD ω n hn]
  rfl

theorem w168419 (ω : w131897) {n : v642603} (hn : n ∉ D) : (w364621 D σ hD hσ).symm ω n = ω n := by
  rw [w324538, hD ω n hn]
  rfl

theorem w405035 {S : Finset v642603} (w868476 : D ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → σ ω = σ ω') :
    Renaming (w364621 D σ hD hσ) S := by
  refine w185627 (fun ω n hn => w393079 ω fun h => hn (w868476 h)) fun ω ω' h n hn => ?_
  rw [w850968, w850968, hS ω ω' h, h n hn]

end w351293

end w920300.v477383.w103652
