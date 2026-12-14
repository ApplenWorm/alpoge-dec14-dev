import P.M40018
import P.M36641

set_option autoImplicit false
noncomputable section
namespace w341306.w618655
open w419881.w688233 w419881.w351627 w935852
namespace w904834
variable (K : w032377) (V : w348858) {Γ : w632472} {J κ : Γ.α → Type} [∀ a, w707904 (J a)] [∀ a, Fintype (J a)] [∀ a, w707904 (κ a)]
  {b c N : Γ.α → ℕ} {Y : ∀ a, J a → ℂ} {z Q : ∀ a, Fin (c a) → ℂ}
include K

theorem w996693 {h : ∀ a, Fin (c a) → κ a → ℂ} {k : ∀ a, Fin (c a) → κ a}
    (hh : w295602 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) (hk : w063846 Γ k) : w295602 Γ fun a j => h a j (k a j) :=
  w909490 K fun _ _ m _ hj => (w191004 K m hh (w237790 K hj (v696560 K (w184345 K m hk :) hj :) :) :)

include V
theorem w903260 (t : w568236 Γ J) (hb : w417231 Γ b) (hc : w417231 Γ c) (hN : w417231 Γ N) (hY : w295602 Γ Y) (hz : w295602 Γ z) (hQ : w295602 Γ Q) :
    w418122 Γ fun a => (∀ j, Val (b a) (Y a) (Q a j)) ∧ (N a : ℂ) = ∑ j, z a j * Q a j := by
  have s1 := w465623 K (w616670 K hc) (Φ := fun a j => Val (b a) (Y a) (Q a j)) fun Δ σ m j hj =>
    (V Δ (fun e => J (σ e)) (w864074 K m t) (fun e => b (σ e)) (fun e => Y (σ e)) (fun e => Q (σ e) (j e)) (w408590 K m hb)
      (w119351 K m hY :) (w191004 K m hQ hj :)).1
  have s2 := eq K (w482155 K hN) (w942729 K (w616670 K hc) (v665522 K hz hQ))
  exact w464246 K s1 s2

theorem w853616 (t : w568236 Γ J) (hb : w417231 Γ b) (hc : w417231 Γ c) (hY : w295602 Γ Y) (hz : w295602 Γ z) :
    w418122 Γ fun a => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j :=
  w106960 K hb (Φ := fun a N => 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j)
    fun _ σ m N hN => w464246 K (w968726 K (w220534 1) hN :) (w139685 K (w616670 K (w408590 K m hc))
      (Φ := fun e Q => (∀ j, Val (b (σ e)) (Y (σ e)) (Q j)) ∧ (N e : ℂ) = ∑ j, z (σ e) j * Q j) fun _ _ m' _ hQ =>
        (w903260 K V (w864074 K (v879687 K m m') t :) (w408590 K (v879687 K m m') hb) (w408590 K (v879687 K m m') hc) (w408590 K m' hN) (w119351 K (v879687 K m m') hY :)
          (w119351 K (v879687 K m m') hz :) hQ :))
end w904834

theorem w028316 : w032377 → w803312 → w348858 → w544939 := by
  intro K _ V Γ ι _ _ t κ _ _ b c y h h' u hb hc hy hh hh'
  refine w465623 K (w354098 K u hc) (Φ := fun a k => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ,
    (∀ j, Val (b a) (Sum.elim (y a) (Sum.elim (fun j => h a j (k j)) fun j => h' a j (k j))) (Q j)) ∧
      (N : ℂ) = ∑ j, h a j (k j) * Q j) fun Δ σ m k hk => ?_
  have f := w616670 K (w408590 K m hc)
  have z := w904834.w996693 K (h := fun e => h (σ e)) (w119351 K m hh :) hk
  have z' := w904834.w996693 K (h := fun e => h' (σ e)) (w119351 K m hh' :) hk
  have s := w904834.w853616 K V (w597710 K (w864074 K m t) (w597710 K f f)) (w408590 K m hb) (w408590 K m hc)
    (w219778 K (w864074 K m t) (w119351 K m hy :) (w219778 K f z z')) z
  exact s

end w341306.w618655
