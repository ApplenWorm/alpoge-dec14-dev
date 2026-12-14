module
public import P.M04412
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 NumberField w351061 w439130.V.v748001
open Fintype (card)

namespace w633369

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w069882 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : w596923 g q)
    (hg : g ≤ g') : w596923 g' q :=
  ⟨h.1.trans hg, fun k => w586498 (h.2 k) hg⟩

theorem w344077 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : v748001 γ ι ζ φ} (h : w420545 g 𝒜) (hg : g ≤ g') :
    w420545 g' 𝒜 :=
  ⟨w586498 h.1 hg, w069882 h.2.1 hg, fun f i => w069882 (h.2.2.1 f i) hg,
    fun f => w069882 (h.2.2.2 f) hg⟩

theorem w885172 {a b : ℕ} {x : ℝ} (hab : a ≤ b) (h : 1 ≤ (a : ℝ) * x) : 1 ≤ (b : ℝ) * x := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  have hx : 0 ≤ x := by
    by_contra hx
    nlinarith
  nlinarith

theorem w419028 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

end w633369

open w633369 in
theorem w126252 : w633369 := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn w368920 w382262 hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', w348608, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, w843468, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : v992012 (g + g + G (𝒜.W.natDegree + E + k')) τ :=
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
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.v269580 g₁).le
  obtain ⟨ρ, hρ, w857340⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e d (G g₁) δ C r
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
  exact ⟨ρ, w885172 h₈ hρ, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE w368920 hτ hℬ w857340⟩

end w439130.V.w618655.v477383
