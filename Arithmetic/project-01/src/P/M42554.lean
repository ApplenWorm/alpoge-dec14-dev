import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w545473

namespace w502084

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem w515303 {α : Type} [CommMonoid α] (F : w991129 s r φ → α) (a : w991129 s r φ)
    (n : ℕ) : ∏ x, F x ^ v565515 a n x = F a ^ n := by
  simp [v565515, pow_ite]

theorem w638745 {α : Type} [CommMonoid α] (P : w308973 s r φ) (j : Fin (s + 1)) (f : φ)
    (F : w991129 s r φ → α) :
    ∏ x, F x ^ w763162 P j f x = F (w756120 (P.shape f).real) * ∏ i, F (w815074 j f i) := by
  simp only [w763162, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, w515303]
  rw [Finset.prod_comm]
  simp only [w515303, pow_one]

omit [Fintype φ] in
theorem w024096 (P : w308973 s r φ) (j : Fin (s + 1)) (f : φ) (x : w991129 s r φ) :
    w763162 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : w991129 s r φ, v565515 a 1 x ≤ 1 := fun a => by
    unfold v565515; split_ifs <;> simp
  simp only [w763162, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end w502084

open w502084 in
theorem w712443 : w502084 := by
  intro w257526 w617340 s r D W T θ e t g φ _ _ P 𝓛 w181343 R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * w021680 c x (v022325 P 𝓛 g 0 (w049674 P j f i)) = 0
    simp [v022325, w049674, hk']
  · show w021680 c x (w907641 j f q) = 0
    simp [w907641, not_le.mpr hq]
  set F : w991129 s r φ → R := fun i => w021680 c x (w252402 P 𝓛 i)
  have hE : E * ∏ i, F i ^ v495401 g = 1 := by
    rw [← hden, mul_comm]
    simp [v796865, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := w181343; omega
  have hk : ∀ i, w763162 P j f i ≤ v495401 g := fun i =>
    (w024096 P j f i).trans (by unfold v495401; nlinarith)
  have hfr : ∀ (k : w991129 s r φ → ℕ) a,
      w021680 c x (v022325 P 𝓛 g k a) = w021680 c x a * ∏ i, F i ^ (v495401 g - k i) := by
    intro k a
    simp only [v022325, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (w551600 𝓛 j f).map (w021680 c x)
  set M := (w293657 P 𝓛 j f).map (w021680 c x)
  have w557112 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show w021680 c x (w907641 j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [w907641, hki']
  have w594804 : ∏ i, F i ^ w763162 P j f i = w021680 c x (w405995 (P.shape f).real) * B.det := by
    rw [w638745, w557112]; rfl
  set w := E * ∏ i, F i ^ (v495401 g - w763162 P j f i) with hw
  have hwu : w * (w021680 c x (w405995 (P.shape f).real) * B.det) = 1 := by
    have := w257526 R (w991129 s r φ) F (v495401 g) (w763162 P j f) E 1 hk hE
    rwa [one_mul, w594804] at this
  have w091560 : (w293657 P 𝓛 j f * (w551600 𝓛 j f).adjugate).map (w021680 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (w021680 c x) _
  have hcol : ∀ i, w021680 c x (w453601 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * w021680 c x (w049674 P j f i) * B.det := by
    intro i
    rw [w453601, map_sub, map_mul, map_mul, map_intCast, map_prod, w557112, ← w091560]
    rfl
  have hY : ∀ i, E * w021680 c x (v022325 P 𝓛 g (w763162 P j f) (w453601 P 𝓛 j f l i)) =
      w * w021680 c x (w453601 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have w062432 : ∀ i, E * w021680 c x (v022325 P 𝓛 g 0 (w049674 P j f i)) =
      w021680 c x (w049674 P j f i) := by
    intro i
    have := w257526 R (w991129 s r φ) F (v495401 g) 0 E (w021680 c x (w049674 P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have w800938 : M l k = w021680 c x (w405995 (P.shape f).real) * w021680 c x (size (P.shape f).real) ^
      P.σ j k * P.v761929 (w515368 P 𝓛 D W T e t g c x E) j l k := by
    show w021680 c x (w293657 P 𝓛 j f l k) = _
    simp only [w293657, map_mul, map_pow]
    rw [(w617340 s r φ 𝓛.γ R P c x (w515368 P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show w021680 c x (w405995 (P.shape f).real) * w021680 c x (size (P.shape f).real) ^ P.σ j k *
      P.v761929 (w515368 P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (w021680 c x (w405995 (P.shape f).real) *
      (E * w021680 c x (v022325 P 𝓛 g (w763162 P j f) (w453601 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * w021680 c x (v022325 P 𝓛 g 0 (w049674 P j f i)))) * B i k
  simp only [hY, w062432, hcol, ← w800938]
  have key : ∀ i, (w021680 c x (w405995 (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * w021680 c x (w049674 P j f i) * B.det)) +
      ((P.shape f).e l : R) * w021680 c x (w049674 P j f i)) * B i k =
      w021680 c x (w405995 (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * w021680 c x (w049674 P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end w439130.w078010
