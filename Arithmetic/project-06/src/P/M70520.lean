import P.M39165
import P.M84549

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w357961.w560388.w846893 NumberField w351061 w439130.V w439130.V.v748001 w439130.V.w618655.v477383.w633369
open Fintype (card)

namespace w633369

theorem w106361 (w727006 : w155274) {γ σ ν ζ φ : Type} {𝒜 : v748001 γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ} (hB : B ≤ B') (h : w649349 𝒜 I e B δ C r ρ) :
    w649349 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((w727006 F).2 B).2.2 B' hB).trans hs)

end w633369

open w633369 in
theorem w126252 : w633369 := by
  intro w727006 lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C r _ hn w368920 w382262 hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', w348608, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, w843468, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : w618655.v992012 (g + g + G (𝒜.W.natDegree + E + k')) τ :=
    w586498 w843468 ((hG.1 (by omega : 𝒜.W.natDegree + E ≤ 𝒜.W.natDegree + E + k')).trans (by omega))
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (g + g + G (𝒜.W.natDegree + E + k')) τ (by omega)
    (w344077 hcs (by omega)) hτ₁
  set g₁ := g + g + G (𝒜.W.natDegree + E + k') with hg₁
  have et' : ℬ.v961944 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, w930919]
  have w502181 : ℬ.w026080 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, w724196, h₀, he, hg, hR⟩ := w382262 p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM w368920 hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', w724196, h₀, he, hg, fun i =>
      ⟨w606670.2 fun a ha => (w606670.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  have hk₁ : k' ≤ G (𝒜.W.natDegree + E + k') := (hG.v269580 _).le.trans' (by omega)
  have hsq := w419028 hG g₁
  have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcard : n + k' + e + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.v269580 g₁).le
  obtain ⟨ρ, hρ, w857340⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e (G g₁) δ C r
    (by simp [hℬ.trivial]) hn et' w502181 hcard hℬs (w885172 hgg hδ)
    (hC.trans (Nat.cast_le.2 hgg)) (w885172 hgg hr)
  have h₄ : 𝒜.W.natDegree + E + k' ≤ G^[4] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    have h₂ : 𝒜.W.natDegree + g + n + k ≤ G^[2] g :=
      (hG.v707039 (hG.v707039 h₀ h₀) (hG.v707039 h₀ h₀)).trans' (by omega)
    have h₃ : E + k' ≤ G^[3] g := w348608.trans (hG.v073861 h₂)
    exact (hG.v707039 (hG.up h₀ (by omega : 0 ≤ 3)) h₃).trans' (by omega)
  have h₆ : g₁ ≤ G^[6] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    exact hG.v707039 (hG.up (hG.v707039 h₀ h₀) (by omega)) (hG.v073861 h₄)
  have h₈ : G (G g₁) ≤ G' g := hL.le (hG.v073861 (hG.v073861 h₆)) (by omega)
  exact ⟨ρ, w885172 h₈ hρ,
    lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE w368920 hτ hℬ (w106361 w727006 h₈ w857340)⟩

end w439130.w906888.w487073.w451509
