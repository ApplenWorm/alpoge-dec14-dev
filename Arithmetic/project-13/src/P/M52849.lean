import P.M29086

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w545473

namespace w367963

variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]

omit [Fintype φ] in
theorem w382626 (i i' : w991129 s r φ) (n : ℕ) : v565515 i n i' ≤ n := by
  unfold v565515; split_ifs <;> omega

theorem w515303 (F : w991129 s r φ → R) (i : w991129 s r φ) (n : ℕ) :
    ∏ i', F i' ^ v565515 i n i' = F i ^ n := by
  simp only [v565515, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp

omit [DecidableEq φ] in
theorem w066188 (hfe : w989151) (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R) (hE : w021680 c x (v796865 P 𝓛 g) * E = 1)
    (k : w991129 s r φ → ℕ) (hk : ∀ i, k i ≤ v495401 g) (a : Poly 𝓛.γ s r φ) :
    E * w021680 c x (v022325 P 𝓛 g k a) * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ k i =
      w021680 c x a := by
  have hD : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [mul_comm, ← hE, v796865, map_prod]
    simp only [map_pow]
  have h := hfe R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g) k E
    (w021680 c x a) hk hD
  rw [v022325, map_mul, map_prod]
  simp only [map_pow]
  exact h

omit [DecidableEq φ] in
theorem w192277 (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R) (hE : w021680 c x (v796865 P 𝓛 g) * E = 1)
    (i : w991129 s r φ) : IsUnit (w021680 c x (w252402 P 𝓛 i)) := by
  have hu : IsUnit (w021680 c x (v796865 P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [v796865, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold v495401; positivity)).1
      (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))

omit [Fintype φ] [DecidableEq φ] in
theorem w494533 (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (a : Bool) :
    w252402 P 𝓛 (w756120 a) = w405995 a := rfl

omit [Fintype φ] [DecidableEq φ] in
theorem w531989 (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (l : Fin s ⊕ Fin r) :
    w252402 P 𝓛 (w023087 l) = v724479 l := rfl

end w367963

open w367963 in
theorem w773238 : w367963 := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ v495401 g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold v495401; omega
  have key := w066188 hfe P 𝓛 g c x E hE
  refine ⟨by simp [w515368, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have w456038 := key (v565515 (w756120 (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (w382626 _ i _).trans (by omega)) (w479048 P 𝓛 f l)
    have w475049 := key (v565515 (w023087 l) 1 + v565515 (w756120 (P.shape f).real)
        (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (w382626 _ i _) (w382626 _ i _)).trans (by omega))
      (w759651 P 𝓛 f l)
    have e1 : w021680 c x (w479048 P 𝓛 f l) = w021680 c x (v724479 l) *
        w021680 c x (w405995 (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [w479048, map_mul, map_pow]
    have e2 : w021680 c x (w759651 P 𝓛 f l) =
        w021680 c x (w405995 (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          w021680 c x (w405995 (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [w759651, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at w456038
    rw [e2] at w475049
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, w515303, w494533,
      w531989, pow_one] at w456038 w475049
    have hu := (w192277 P 𝓛 g c x E hE (w756120 (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [w494533] at hu
    have w012213 : w021680 c x (w811814 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      w021680 c x (v022325 P 𝓛 g (v565515 (w756120 (P.shape f).real) ((P.shape f).e l).toNat)
        (w479048 P 𝓛 f l)) := rfl
    have w368920 : w021680 c x (w811814 P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      w021680 c x (v022325 P 𝓛 g (v565515 (w023087 l) 1 +
        v565515 (w756120 (P.shape f).real) (-(P.shape f).e l).toNat) (w759651 P 𝓛 f l)) := rfl
    dsimp only [w515368]
    rw [w012213, w368920]
    refine ⟨by rw [← w456038]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, w456038, w475049]
  · have w303567 := key 0 (fun i => Nat.zero_le _) (w206809 P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at w303567
    have w779527 : w021680 c x (w441624 P 𝓛 D W T e t g none f) =
      w021680 c x (v022325 P 𝓛 g 0 (w206809 P 𝓛 e t f)) := rfl
    dsimp only [w515368]
    rw [w779527, w303567, w206809, map_pow]
