module
public import P.M04412

@[expose] public section

namespace w439130.V.w618655

private theorem w767388.w605277 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : x < G x :=
  lt_of_lt_of_le (by calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.lt_pow_self (by omega) |>.le) (hG.2 x)

private theorem w612744 (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> norm_num
  · have h₁ : 4 ≤ (m + 2) ^ 2 := by nlinarith
    have h₂ : (m + 1) ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 4 * (m + 1) ^ 2 ≤ (m + 2) ^ 2 * (m + 2) ^ 2 := Nat.mul_le_mul h₁ h₂
      _ = (m + 2) ^ 4 := by ring
      _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w767388.w522362 {G : ℕ → ℕ} (hG : w767388 G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m ∧ x * y ≤ G m ∧ 4 * (m + 1) ^ 2 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ G m := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 m)
  have h₄ : 4 * (m + 1) ^ 2 ≤ G m := (w612744 m).trans (hG.2 m)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]
  · exact h₄

private theorem w767388.w324033 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun x => (hG.w605277 x).le) h b

private theorem v992012.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by omega) hg)⟩

namespace v477383
open w357961.w560388.w846893 w439130.V w439130.V.v748001 Polynomial
open Fintype (card)

private theorem w420545.mono {γ ι ζ φ : Type} {𝒜 : v748001 γ ι ζ φ} {g g' : ℕ}
    (h : w420545 g 𝒜) (hg : g ≤ g') : w420545 g' 𝒜 := by
  have hp : ∀ q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ), w596923 g q → w596923 g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => (hq.2 k).mono hg⟩
  exact ⟨h.1.mono hg, hp _ h.2.1, fun f i => hp _ (h.2.2.1 f i), fun f => hp _ (h.2.2.2 f)⟩

theorem w126252 : w633369 := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn w368920 w382262 hg hsize
    hδ hC hr
  have hG : w767388 G := hL.1
  have w571671 : ∀ i, g ≤ G^[i] g := fun i => hG.w324033 (Nat.zero_le i) g
  have hsq : 4 * (g + 1) ^ 2 ≤ G g := (hG.w522362 le_rfl le_rfl).2.2
  have w227713 : 4 * g ≤ 4 * (g + 1) ^ 2 := by nlinarith
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  obtain ⟨E, k', w348608, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  have w777427 : E + k' ≤ G^[2] g := w348608.trans (hG.1 (by omega))
  obtain ⟨τ, w925897, hτ⟩ := sum 𝒜.W.natDegree E
  have h₃ : 𝒜.W.natDegree + E ≤ G^[3] g := by
    rw [Function.iterate_succ_apply']
    exact (hG.w522362 (hN.trans (w571671 2)) (show E ≤ G^[2] g by omega)).1
  have h₄ : G (𝒜.W.natDegree + E) ≤ G^[4] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 h₃
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (G^[4] g) τ
    (by
      have := hG.w324033 (show 1 ≤ 4 by omega) g
      simp only [Function.iterate_one] at this
      omega)
    (hsize.mono (w571671 4)) (w925897.mono h₄)
  rw [← Function.iterate_succ_apply' G] at hℬs
  have et' : ℬ.v961944 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, w930919]
  have w502181 : ℬ.w026080 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, q, h₀, he, hq, hR⟩ := w382262 p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM w368920 hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    refine ⟨m, Q, A, R', q, h₀, he, hq, fun i => ⟨?_, fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
    exact w606670.2 fun a ha => (w606670.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk)
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) +
      card (Base 𝒜.W.natDegree g ζ) + card φ ≤ G^[5] g := by
    have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) ^ 2 := by nlinarith
    have h₃' : G^[2] g + 4 * (g + 1) ^ 2 ≤ G^[3] g := by
      rw [Function.iterate_succ_apply']
      exact (hG.w522362 le_rfl (hsq.trans (hG.w324033 (show 1 ≤ 2 by omega) g))).1
    have := hG.w324033 (show 3 ≤ 5 by omega) g
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    omega
  have hδ₀ : 0 ≤ δ := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hr₀ : 0 ≤ r := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have w698821 : (g : ℝ) ≤ (G^[5] g : ℕ) := by exact_mod_cast w571671 5
  obtain ⟨ρ, hρ, hc⟩ := h γ σ (Option ν) _ φ ℬ I n k' e d (G^[5] g) δ C r (by simp [hℬ.trivial])
    hn et' w502181 hcard hℬs (hδ.trans (mul_le_mul_of_nonneg_right w698821 hδ₀)) (hC.trans w698821)
    (hr.trans (mul_le_mul_of_nonneg_right w698821 hr₀))
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE w368920 hτ hℬ hc⟩
  have w150613 : 0 ≤ ρ := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg (G (G^[5] g)) : (0 : ℝ) ≤ _)]
  have hG' : G (G^[5] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G]
    exact (hG.w324033 (by omega) g).trans (hL.2 g)
  exact hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG') w150613)

end v477383

end w439130.V.w618655
