import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w545473

namespace w673163

variable {s r : ℕ} {φ : Type}

theorem w515303 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : w991129 s r φ → R) (i₀ : w991129 s r φ) (n : ℕ) :
    ∏ i, F i ^ w545473.v565515 i₀ n i = F i₀ ^ n := by
  simp [w545473.v565515, pow_ite]

theorem w898346 {ι : Type} [Fintype ι] (κ : v088177 ι) (D W : ℕ) :
    κ.v798554 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold v088177.v798554
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem w878828 {κ : v088177 (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.w225876 W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem w594580 [Fintype φ] [DecidableEq φ] {P : w308973 s r φ} {D W T θ g : ℕ}
    (hP : P.w626514 W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : w991129 s r φ) : w050994 P D W j f i ≤ v495401 g := by
  obtain ⟨-, -, -, w068746, hG, -⟩ := hP
  have h1 := w898346 (P.shape f) D W
  have h2 := w878828 (w068746 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : w991129 s r φ) n, w545473.v565515 i₀ n i ≤ n := fun i₀ n => by
    unfold w545473.v565515
    split_ifs <;> omega
  have hk : w050994 P D W j f i ≤ (P.shape f).v798554 D W + P.G j := by
    have h5 := hs (w756120 (P.shape f).real) ((P.shape f).v798554 D W)
    have w911673 := hs w871733 (P.G j)
    simp only [w050994, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold v495401
  nlinarith

theorem w840545 [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, w021680 c x (w252402 P 𝓛 i) ^ w050994 P D W j f i =
      w021680 c x (w405995 (P.shape f).real) ^ (P.shape f).v798554 D W *
        w021680 c x (size (P.shape f).real) ^ P.G j := by
  simp only [w050994, Pi.add_apply, pow_add, Finset.prod_mul_distrib, w515303]
  cases (P.shape f).real
  · simp [w252402, w756120, size]
  · simp only [↓reduceIte, w515303]
    simp [w252402, w756120, w871733, size]

end w673163

open w673163 in
theorem w606902 : w673163 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 w181343 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := w181343
  have hden : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [mul_comm, ← hE]
    simp [v796865, map_prod, map_pow]
  have key := hFE R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g)
    (w050994 P D W j f) E (w021680 c x (w698790 P 𝓛 D T j f))
    (fun i => w594580 hP (by omega) j f i) hden
  rw [w840545] at key
  calc z.β (some j) f * u ^ κ.v798554 D W * v ^ P.G j
      = E * (w021680 c x (w698790 P 𝓛 D T j f) * ∏ i, w021680 c x (w252402 P 𝓛 i) ^
          (v495401 g - w050994 P D W j f i)) * (w021680 c x (w405995 (P.shape f).real) ^
          (P.shape f).v798554 D W * w021680 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, w515368, w441624, v022325, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = w021680 c x (w698790 P 𝓛 D T j f) := key
    _ = _ := by simp [z, w515368, w698790, map_prod, map_pow]

end w439130.w078010
