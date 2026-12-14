module
public import P.M56690
public import P.M85885

@[expose] public section

noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

theorem w363927 (hE : w126998) (hD : w347211) (hR : w790259) (hW : w186466)
    (hC : w706934) (hT : w180145) (hP : w518688) (h1 : w721636)
    (w542852 : w768826) (hRT : w478137) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), w111525 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum w640775
  exact ⟨v209279 p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => w542852 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum w640775 b A hb hA hV⟩

theorem w818269
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), w111525 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w332132 p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w425830 p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w455595 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), v462320 p K n) : v483322 :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem w303338 (hRE : w024467) (w886503 : w017432) (w862524 : w197960)
    (hSC : w841411) (w203611 : w493294) (w775492 : w439130.w966260.w249689.v176865) (hT : v483322)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : w727626 (s * (n - 1)) ((a + w110723 s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : w007973 K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (w640775 : w445050 p K n (β := β) den ≠ 0)
    (hIn : v734020 p K n den num e u k P) :
    ∃ 𝒳, w808508 p K n den num e u a ((2 * k + n * k + 1) * w110723 s n) κ (w553117 n k (w110723 s n) a + w771857 n k (w110723 s n) a)
      (w450973 n k (w110723 s n) a + w692957 n k (w110723 s n) a + w500834 n k (w110723 s n) a + k * (w553117 n k (w110723 s n) a + w771857 n k (w110723 s n) a) + κ) P 𝒳 := by
  have hθ : 0 < w110723 s n := Nat.succ_pos _
  obtain ⟨T, w337249, w857782, w416322, w421401⟩ := (hT p K n).1 α β den num k (w110723 s n) hn hθ hden hnum w640775
  have hspec : w580950 p K n den num T k (w110723 s n) := ⟨w337249, w857782, w416322, w421401⟩
  obtain ⟨w795580, w240723⟩ := w886503 p K n α β den num T k (w110723 s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, w307765, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨w313231 p K n T (w110723 s n) a P, ⟨w795580 _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => w240723 τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, w741127⟩ := hIn.loc f
    exact w862524 n k (w110723 s n) a p K α β den num T P R (u f) hRE hT w775492 hn hθ hden hnum w640775 hspec hIn.deg hR w741127 _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact w203611 s n k (w110723 s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 w307765 hQ hγ
      le_rfl fun I hI => hSC n k (w110723 s n) a p K α β den num σ e T P Q γ A j hRE hT w775492 hn hθ he hden hnum w640775 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem w631765 (hRE : w024467) (w886503 : w017432) (w862524 : w197960)
    (hSC : w841411) (w203611 : w493294) (w775492 : w439130.w966260.w249689.v176865) : w701079 := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * w110723 s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := w245915 (s * (n - 1)) ((a + w110723 s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum w640775 hIn =>
    w303338 hRE w886503 w862524 hSC w203611 w775492 hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum w640775 hIn⟩

end w439130.w966260.w279396
