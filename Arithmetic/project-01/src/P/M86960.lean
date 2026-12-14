import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

namespace w114333

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem w475805 (c : γ → F) (z : v295377 s r φ F) (l : Fin s ⊕ Fin r) :
    w021680 c (w452128 z) (v724479 (γ := γ) (φ := φ) l) = z.x l := by
  simp [v724479, w021680, w452128]

theorem w554661 (c : γ → F) (z : v295377 s r φ F) (a : Bool) :
    w021680 c (w452128 z) (w405995 (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [w405995, w021680, w452128]

theorem w669708 (c : γ → F) (z : v295377 s r φ F) (w573381 : z.v false = 1) (a : Bool) :
    w021680 c (w452128 z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, w021680, w452128, w573381]

theorem w678880 (c : γ → F) (z : v295377 s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    w021680 c (w452128 z) (w907641 (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [w907641, w021680, w452128, h]
  · simp [w907641, h, hb q (lt_of_not_ge h)]

theorem w451754 (c : γ → F) (z : v295377 s r φ F) (P : w308973 s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    w021680 c (w452128 z) (w049674 (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [w049674, w021680, w452128, h]
  · simp [w049674, h, hy h i]

theorem w515303 [Fintype φ] [DecidableEq φ] (U : w991129 s r φ → F) (i : w991129 s r φ) (n : ℕ) :
    ∏ i', U i' ^ v565515 i n i' = U i ^ n := by
  simp [v565515, pow_ite]

theorem w382626 [DecidableEq φ] (i i' : w991129 s r φ) (n : ℕ) : v565515 i n i' ≤ n := by
  unfold v565515; split <;> omega

theorem w888553 [Fintype φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : w033810 s r φ → F) (k : w991129 s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ v495401 g) (hδ : w021680 c x (v796865 P 𝓛 g) ≠ 0) :
    w021680 c x (v022325 P 𝓛 g k a) / w021680 c x (v796865 P 𝓛 g) =
      w021680 c x a / ∏ i, w021680 c x (w252402 P 𝓛 i) ^ k i := by
  have hsplit : w021680 c x (v796865 P 𝓛 g) =
      (∏ i, w021680 c x (w252402 P 𝓛 i) ^ (v495401 g - k i)) *
        ∏ i, w021680 c x (w252402 P 𝓛 i) ^ k i := by
    rw [v796865, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [v022325, map_mul, map_prod, mul_comm (w021680 c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem w642458 [Fintype φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : w033810 s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : w021680 c x (v796865 P 𝓛 g) ≠ 0) :
    w021680 c x (v022325 P 𝓛 g 0 a) / w021680 c x (v796865 P 𝓛 g) = w021680 c x a := by
  rw [w888553 P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem w878828 (κ : v088177 (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.w225876 W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem w898346 (κ : v088177 (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.w225876 W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.v798554 D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := w878828 κ W g hκ hW hsr
  unfold v088177.v798554
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end w114333

open w114333 in
theorem w875176 : w114333 := by
  intro _ w760459 w758730 w115381 s r D W T θ e t g φ _ _ P 𝓛 w181343 F _ c z w604799 hU w083319
  have hδ := w115381 w760459 w758730 s r D W T θ e t g φ P 𝓛 w181343 F c z hU w083319
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, w068746, w811323, -⟩, -, hsum⟩ := w181343
  obtain ⟨w573381, w318535⟩ := w604799
  obtain ⟨hloc, w890221, hj⟩ := w318535 f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((w068746 f).1 l).trans (by omega)
  have w354342 : 3 * (g * g) + 3 * g + 1 ≤ v495401 g := by unfold v495401; nlinarith
  have hfr := fun k a hk => w888553 P 𝓛 g c (w452128 z) k a hk hδ
  have w998595 := fun a => w642458 P 𝓛 g c (w452128 z) a hδ
  have w080926 : ∀ a, w021680 c (w452128 z) (w252402 P 𝓛 (w756120 a)) = z.u a := fun a => w554661 c z a
  have w227335 : ∀ l, w021680 c (w452128 z) (w252402 P 𝓛 (w023087 l)) = z.x l := fun l => w475805 c z l
  have w849036 : w021680 c (w452128 z) (w252402 P 𝓛 w871733) = z.v true := w669708 c z w573381 true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show w021680 c (w452128 z) (v022325 P 𝓛 g 0 (w405995 (P.shape f).real)) / w021680 c (w452128 z) (v796865 P 𝓛 g) = z.u (P.shape f).real
      rw [w998595, w554661]
    | some l =>
      show w021680 c (w452128 z) (v022325 P 𝓛 g (v565515 (w756120 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (w479048 P 𝓛 f l)) / w021680 c (w452128 z) (v796865 P 𝓛 g) = z.u' f l
      have hk : ∀ i : w991129 s r φ, v565515 (w756120 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat i ≤ v495401 g :=
        fun i => (w382626 _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, w515303, w080926, w479048, map_mul, map_pow, w475805, w554661,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show w021680 c (w452128 z) (v022325 P 𝓛 g (v565515 (w023087 (φ := φ) l) 1 + v565515 (w756120 (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (w759651 P 𝓛 f l)) / w021680 c (w452128 z) (v796865 P 𝓛 g) = z.t f l
    have hk : ∀ i : w991129 s r φ, ((v565515 (w023087 l) 1 + v565515 (w756120 (P.shape f).real)
        (-(P.shape f).e l).toNat : w991129 s r φ → ℕ)) i ≤ v495401 g := fun i => by
      have h1 := w382626 (w023087 l) i 1
      have h2 := w382626 (w756120 (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, w515303, w080926, w227335,
      w759651, map_mul, map_pow, w554661, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat * (hloc l).2
  · show w021680 c (w452128 z) (v022325 P 𝓛 g 0 (w049674 P j f i)) / w021680 c (w452128 z) (v796865 P 𝓛 g) = z.y j f (none, i)
    rw [w998595, w451754 c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show w021680 c (w452128 z) (v022325 P 𝓛 g 0 (size (P.shape f).real)) / w021680 c (w452128 z) (v796865 P 𝓛 g) = z.v (P.shape f).real
      rw [w998595, w669708 c z w573381]
    | some q =>
      show w021680 c (w452128 z) (v022325 P 𝓛 g 0 (w907641 j f q)) / w021680 c (w452128 z) (v796865 P 𝓛 g) = z.b j f q
      rw [w998595, w678880 c z j f (hj j).2.1]
  · cases o with
    | none =>
      show w021680 c (w452128 z) (v022325 P 𝓛 g 0 (w206809 P 𝓛 e t f)) / w021680 c (w452128 z) (v796865 P 𝓛 g) = z.β none f
      rw [w998595, w206809, map_pow, w475805, w890221]
    | some j' =>
      show w021680 c (w452128 z) (v022325 P 𝓛 g (w050994 P D W j' f) (w698790 P 𝓛 D T j' f)) / w021680 c (w452128 z) (v796865 P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, w169087⟩ := hj j'
      have w937357 := w898346 (P.shape f) D W g (w068746 f) (by omega) (by omega) (by omega)
      have hG := (w811323 j').1
      have hk : ∀ i, w050994 P D W j' f i ≤ v495401 g := fun i => by
        have h1 := w382626 (w756120 (φ := φ) (P.shape f).real) i ((P.shape f).v798554 D W)
        have h2 : (if (P.shape f).real then v565515 w871733 (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact w382626 _ _ _
          · exact Nat.zero_le _
        simp only [w050994, Pi.add_apply]
        omega
      have w728137 : ∏ i, w021680 c (w452128 z) (w252402 P 𝓛 i) ^ w050994 P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).v798554 D W * z.v (P.shape f).real ^ P.G j' := by
        unfold w050994
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, w515303, w080926, w573381, one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, w515303, w080926,
            w849036]
      have hnum : w021680 c (w452128 z) (w698790 P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [w698790, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [w475805, w678880 c z j' f hb']
      rw [hfr _ _ hk, w728137, hnum, ← w169087, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end w439130.w078010
