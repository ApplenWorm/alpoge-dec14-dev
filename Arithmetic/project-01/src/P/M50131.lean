import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

private lemma w525111 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    v992012 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma w824403 {σ : Type} (n : ℕ) : v992012 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma w806128 {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    v992012 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact w824403 n
  · exact w525111 hn _

private lemma w344780 (hF : w989151) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : w033810 s r φ → R) (E : R) (hE : w021680 c x (v796865 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : w021680 c x a = E * w021680 c x (v022325 P 𝓛 g 0 a) := by
  have w745764 : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [mul_comm]
    simpa [v796865, map_prod, map_pow] using hE
  have h := hF R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g) 0 E
    (w021680 c x a) (fun _ => Nat.zero_le _) w745764
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [v022325, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem w261514 : w625564 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr w023342 R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, v992012 ((g + 2) ^ 4) a → q (w021680 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, w344780 hF P 𝓛 g c x E hE a⟩
  have w536605 : ∀ j f i, q (E * w021680 c x (w811814 P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (w023342 j f i).1, rfl⟩
  have w348245 : ∀ j f i a, w811814 P 𝓛 g j f i = v022325 P 𝓛 g 0 a → q (w021680 c x a) :=
    fun j f i a h => ⟨_, (w023342 j f i).1, by rw [h]; exact w344780 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (w525111 hpos _), fun k => free _ (w525111 hpos _)⟩,
    fun a => ⟨free _ (w525111 hpos _), free _ (w806128 hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact w348245 0 f (.inl (.inl (.inl none))) _ rfl
  · exact w536605 0 f _
  · exact w536605 0 f _
  · exact w536605 _ f _
  · exact w348245 0 f (.inr none) _ rfl
  · exact w348245 (j.getD 0) f (.inr (some q')) _ rfl

end w439130.w078010
