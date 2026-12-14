module
public import P.M28601
public import P.M58809
public import P.M40799
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.v262029.w988133.v645707.w764083 w439130.v262029.w988133.v645707.w735106
  w439130.v262029.w988133.v645707.w534390
open Fintype (card)

namespace w251550

section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)

theorem w266687 (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    w930919 c t ϑ (p * q) = w930919 c t ϑ p * w930919 c t ϑ q := Polynomial.eval₂_mul _ _

theorem w201592 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    w930919 c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, w930919 c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _

theorem w858887 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    w930919 c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, w930919 c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _

end Eval

variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r)) (emb : γ → π)

def v796865 : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  w534390.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)

def w374670 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, w534390.lift emb (w475112 (pderiv l ρ) 𝒮.A 𝒮.B D) * w055177 𝒮 emb Z l

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)

omit [Fintype γ] in
theorem w394875 : w930919 p t ϑ (v796865 𝒮 emb) = w930919 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    w930919 (p ∘ emb) t ϑ 𝒮.B * ∏ l, w930919 (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [v796865, w534390.w812813, w266687, w266687, w858887]

theorem w014055 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : w930919 (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : w930919 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, w930919 (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    w930919 p t ϑ (w374670 𝒮 emb ρ D Z) = w930919 (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      w930919 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.v724479 (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.v724479 (p ∘ emb) t ϑ l * 𝒮.w481404 (p ∘ emb) t ϑ (fun k => w021680 p t (Z k)) l) := by
  rw [w374670, w201592, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : w930919 (p ∘ emb) t ϑ (w475112 (pderiv l ρ) 𝒮.A 𝒮.B D) =
      w930919 (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.v724479 (p ∘ emb) t ϑ) (pderiv l ρ) :=
    w785643 (w021680 (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [w266687, w534390.w812813, hH, w972586 𝒮 emb p t ϑ Z l hW (hA l) hB, w156643.v724479]
  field_simp
  ring


theorem w982575 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.v703907 (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.v724479 (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.v724479 (p ∘ emb) t ϑ l * 𝒮.w481404 (p ∘ emb) t ϑ (fun k => w021680 p t (Z k)) l) = 0) ↔
    (w930919 (p ∘ emb) t ϑ 𝒮.W = 0 → w930919 p t ϑ (v796865 𝒮 emb) ≠ 0 →
      w930919 p t ϑ (w374670 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h w547309 hden
    rw [w394875] at hden
    obtain ⟨w173605, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp w173605
    rw [Finset.prod_ne_zero_iff] at hA
    rw [w014055 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨w547309, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨w547309, hW, hc⟩
    by_cases hB : w930919 (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [w156643.v724479, hB, div_zero]) (hc l)
    have hA : ∀ l, w930919 (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h w547309 (by
      rw [w394875]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [w014055 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)

theorem w115704 {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring

omit [Fintype γ] in
theorem w831473 (w246726 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : v686540 x x 𝒮.W) (hB : v686540 x x 𝒮.B) (hA : ∀ l, v686540 x x (𝒮.A l)) :
    v686540 (128 * x ^ 3) (128 * x ^ 3) (v796865 𝒮 emb) := by
  have w728137 : v686540 (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := w696734 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := w534390.w779593 w246726 (w779533 (w779533 (w587112 hW) hB) w728137)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := w115704 (by omega) hl
  refine w587752 h ?_ ?_
  · linarith
  · nlinarith

theorem w972284 (w246726 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : v992012 x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (w512847 : ∀ k, v992012 x (Z k)) (hW : v686540 x x 𝒮.W)
    (hB : v686540 x x 𝒮.B) (hA : ∀ l, v686540 x x (𝒮.A l)) :
    v686540 (128 * x ^ 3) (128 * x ^ 3) (w374670 𝒮 emb ρ (2 * x) Z) := by
  have w220495 : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), v686540 (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (w534390.lift emb (w475112 (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * w055177 𝒮 emb Z l) := fun l _ =>
    w779533 (w534390.w779593 w246726 (w762834 (pderiv l ρ) (w450958.w954167 hρ l) 𝒮.A 𝒮.B hA hB))
      (w205133 𝒮 w246726 w512847 hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := w115704 (by omega) hl
  refine w587752 (w067796 _ _ w220495) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith

theorem w010388 {a g : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end w251550

open w251550 in
theorem w402322 : w046962 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have w246726 : Function.Injective (Sum.inl : γ → γ ⊕ w620880 γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ w620880 γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have w512847 : ∀ k, v992012 (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact w450958.w586498 (by omega) (w450958.w721313 _)
    · exact w450958.w231464 _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : v686540 (a + g + 2) (a + g + 2) 𝒮.W := w587752 hW (by omega) (by omega)
  have hB' : v686540 (a + g + 2) (a + g + 2) 𝒮.B := w587752 hB (by omega) (by omega)
  have hA' : ∀ l, v686540 (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => w587752 (hA l) (by omega) (by omega)
  have hG' := w010388 (g := g) hG
  refine ⟨v796865 𝒮 Sum.inl, w374670 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    w587752 (w831473 𝒮 Sum.inl w246726 hx (by omega) hW' hB' hA') hG' hG',
    w587752 (w972284 𝒮 Sum.inl w246726 hx (by omega) (by omega) (by omega) (ρ i)
      (w450958.w586498 (by omega) (hρ i)) Z w512847 hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (w450958.w585398 _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => w021680 (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ w377315 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, w021680, w377315]
  have h := w982575 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h

end w439130.v262029.w988133.v645707.w049159
