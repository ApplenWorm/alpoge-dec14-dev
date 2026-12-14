import P.M40798

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 NumberField Module w351061
open w439130.V w439130.V.v817492 w439130.V.w618655 w439130.V.w618655.v477383 w439130.V.v748001 w439130.w906888.w487073
open Fintype (card)

private lemma w442213 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private lemma w586498 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private lemma w069882 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ}
    (h : w596923 g q) (hg : g ≤ g') : w596923 g' q :=
  ⟨h.1.trans hg, fun k => w586498 (h.2 k) hg⟩

private lemma w344077 {γ ι ζ φ : Type} {𝒜 : v748001 γ ι ζ φ} {g g' : ℕ} (h : w420545 g 𝒜)
    (hg : g ≤ g') : w420545 g' 𝒜 :=
  ⟨w586498 h.1 hg, w069882 h.2.1 hg, fun f i => w069882 (h.2.2.1 f i) hg,
    fun f => w069882 (h.2.2.2 f) hg⟩

private lemma w106361 (w727006 : w155274) {γ σ ν ζ φ : Type}
    {𝒜 : v748001 γ (σ ⊕ ν) ζ φ} {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ}
    (hB : B ≤ B') (h : w451509.w649349 𝒜 I e B δ C r ρ) : w451509.w649349 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((w727006 F).2 B).2.2 B' hB).trans hs)

private lemma w169921 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (g : ℕ) :
    G (G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2) ≤ G^[9] g := by
  have sq := w442213 hG
  have mono := hG.1
  have up : ∀ x, x ≤ G x := fun x => by nlinarith [sq x]
  have two : ∀ x, 2 * x ≤ G x := fun x => by nlinarith [sq x]
  have three : ∀ x, 3 * x ≤ G x := fun x => by nlinarith [sq x]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have w223984 : g ≤ G g := up g
  have y2 : G g ≤ G (G g) := up _
  have w501625 : G (G g) ≤ G (G (G g)) := up _
  have h1 : G (3 * g) ≤ G (G g) := mono (three g)
  have h2 : g + G (3 * g) ≤ G (G (G g)) := (two _).trans' (by omega)
  have h3 : G (g + G (3 * g)) ≤ G (G (G (G g))) := mono h2
  have w822701 : G (G (G g)) ≤ G (G (G (G g))) := up _
  have h4 : 2 * g + G (g + G (3 * g)) ≤ G (G (G (G (G g)))) := (three _).trans' (by omega)
  have h5 : G (2 * g + G (g + G (3 * g))) ≤ G (G (G (G (G (G g))))) := mono h4
  have w372155 : G (G (G (G g))) ≤ G (G (G (G (G g)))) := up _
  have w556408 : G (G (G (G (G g)))) ≤ G (G (G (G (G (G g))))) := up _
  have w911673 : G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 ≤
      G (G (G (G (G (G (G g)))))) := (three _).trans' (by have := sq g; omega)
  exact (mono w911673).trans (up _)

theorem w813009 : w469761 := by
  intro w727006 lift a G G' w424931 hsum hbase hdesc w728137 γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r _
    hn hna w368920 himp w105152 hsize hδ hC hr
  rcases isEmpty_or_nonempty φ with hφ | hφ
  · have hQ : (1 : ℝ) ≤ Q + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    refine ⟨1, by simpa using one_le_pow₀ hQ, ?_⟩
    intro F _ _ J c t ϑ a' b'
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (IsEmpty.false (a' w)).elim
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  obtain ⟨E, k', w348608, hE, hk, desc⟩ := hdesc 𝒜.W.natDegree g n k (by omega) hn
  have hb₁ : E + k' ≤ G (3 * g) := w348608.trans (w424931.1.1 (by omega))
  obtain ⟨τ, w843468, hτ⟩ := hsum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬs, hℬ⟩ := hbase γ σ ν ζ φ 𝒜 g (2 * g + G (g + G (3 * g))) τ (by omega)
    (w344077 hsize (by omega)) (w586498 w843468 (by
      have := w424931.1.1 (show 𝒜.W.natDegree + E ≤ g + G (3 * g) by omega); omega))
  have et' : ℬ.v961944 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, w930919]
  have imp' : ∀ (p : ℕ) [Fact p.Prime], k' < p → ∀ c, w094771 I c → w393499 ℬ p n k' e c :=
    fun p _ hp c hc =>
      desc γ σ ν ζ φ 𝒜 I τ ℬ rfl hM w368920 hτ hℬ p c e hc (himp p (hk.trans_lt hp) c hc)
  set g₂ := G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 with hg₂
  have hcard : k' + e + card γ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤ g₂ := by
    simp only [Base, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    nlinarith
  have hg : g ≤ g₂ := by nlinarith
  have hδ₀ : 0 < δ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨ρ, hρ, w857340⟩ := w728137 γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e g₂ Q δ C r
    (by simp [hℬ.trivial]) hn hna et' imp' hcard (w344077 hℬs (by omega))
    (hδ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hδ₀.le))
    (hC.trans (by exact_mod_cast hg)) hr
  have hG : G g₂ ≤ G' g := (w169921 w424931.1 g).trans (w424931.2 g)
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE w368920 hτ hℬ
    (w106361 w727006 hG w857340)⟩
  have w150613 : 0 < ρ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < Q + 2) (G g₂)]
  calc (1 : ℝ) ≤ (Q + 2) ^ G g₂ * ρ := hρ
    _ ≤ (Q + 2) ^ G' g * ρ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG) w150613.le

end w439130.v274497
