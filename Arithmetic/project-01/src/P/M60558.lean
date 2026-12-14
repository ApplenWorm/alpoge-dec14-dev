import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

namespace w405494

variable {σ : Type}

private lemma mono (hL : w450958) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma w219426 (hL : w450958) (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma w723306 (hL : w450958) (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma w796450 (hL : w450958) (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma w340147 (hL : w450958) (i : σ) (k : ℕ) :
    v992012 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (w219426 hL i) k

private lemma w559723 (hL : w450958) (i i' : σ) (k : ℕ) :
    v992012 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (w219426 hL i) (w340147 hL i' k)

end w405494

open w405494 in
theorem w528175 : w405494 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, v992012 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (w219426 hL i)
  have h0 : v992012 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := w723306 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact w796450 hL _
  · unfold w907641
    split_ifs
    · exact hX _
    · exact h0
  · unfold w049674
    split_ifs
    · exact hX _
    · exact h0
  · unfold w479048 v724479 w405995
    have := hW f l
    exact mono hL (by omega) (w559723 hL _ _ _)
  · unfold w759651 w405995
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (w340147 hL _ _)
  · unfold w206809 v724479
    exact mono hL (by split_ifs <;> omega) (w340147 hL _ _)

end w439130.w078010
