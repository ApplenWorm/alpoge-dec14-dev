module
public import P.M19487
public import P.M34132
public import P.M05742
public import P.M62551
public import P.M74183
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w837589

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662
open w883580 w883580.Cone w357961.w080701.w063112 v767560 w920300.w651662.w283786

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w758415 {κ : Type} {Γ : Type} {V : w131897 → Γ} (x : κ → W.M.F) (hx : ∀ k, v050344 V (x k))
    (l : List κ) : v050344 V ((l.map x).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (w140289 V).1.zero
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact w783751 (hx k) ih

theorem w431973 (hW : w883580.w356041) (hn : 1 ≤ n) {Z₁ : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w890806 : w369767 fun ω => (Z ω, Z₁ ω)) {κ : Type} (s : Finset κ) (I : κ → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I) (t m : κ → w228079 r)
    (ht : ∀ k, w192414 n (t k)) (hm : ∀ k, w192414 n (m k)) (w299284 : ∀ k, w038208 (I k) (t k))
    (w438260 : ∀ k, w038208 (I k) (m k)) (u : κ → v617641) :
    w381257 s (fun k => w497057 S n (t k) Z (u k)) ⊞₂ w381257 s (fun k => w497057 S n (m k) Z₁ (u k)) =
      w381257 s fun k => w497057 S n (t k) Z (u k) ⊞₂ w497057 S n (m k) Z₁ (u k) := by
  classical
  obtain ⟨w512847, w641926, hind⟩ := w250976.1 w890806
  have hoff : ∀ (l : List κ) (k : κ), k ∉ l → k ∈ s → (∀ j ∈ l, j ∈ s) → ∀ j ∈ l, w038208 (I k)ᶜ (t j) := by
    intro l k w794563 w099518 hs j hj i a μ hμ
    have hjk : j ≠ k := fun h => w794563 (h ▸ hj)
    have hd : Disjoint (I j) (I k) := hdis (Finset.mem_coe.2 (hs j hj)) (Finset.mem_coe.2 w099518) hjk
    exact w299284 j i a μ fun w257032 => Set.disjoint_left.1 hd w257032 (by simpa using hμ)
  have hN : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      w521195 ((l.map fun k => w497057 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ _ q _; simp
    | cons k l ih =>
      intro hnd hs
      have w005494 := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      simp only [List.map_cons, List.foldr_cons]
      exact w146707 S hW w512847 (hI k) ⟨t k, u k, ht k, w299284 k, rfl⟩
        (w546263 S t ht u (I k)ᶜ l (hoff l k w005494.1 (hs k (by simp)) hs')) (ih w005494.2 hs')
  have w137697 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      (l.map fun k => w497057 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 ⊞₂
          (l.map fun k => w497057 S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 =
        (l.map fun k => w497057 S n (t k) Z (u k) ⊞₂ w497057 S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons k l ih =>
      intro hnd hs
      have w005494 := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      have w624311 : w521195 (((k :: l).map fun k => w497057 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := hN _ hnd hs
      simp only [List.map_cons, List.foldr_cons] at w624311 ⊢
      rw [← ih w005494.2 hs']
      exact (w986775 hind (w328026 S (ht k) w512847 (u k)) (hN l w005494.2 hs') w624311 (w119199 S (ht k) w512847 (u k))
        (w758415 _ (fun j => w119199 S (ht j) w512847 (u j)) l) (w119199 S (hm k) w641926 (u k))
        (w758415 _ (fun j => w119199 S (hm j) w641926 (u j)) l)).2.2.symm
  simp only [w381257]
  exact w137697 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk

end w920300.w651662.w837589
