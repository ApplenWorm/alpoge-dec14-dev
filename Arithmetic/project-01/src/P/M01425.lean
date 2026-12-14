import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open w439130.V.w214750.v126221 (subst)

namespace w521553
variable {s r : ℕ} {φ γ F : Type}

theorem w678880 [CommRing F] (c : γ → F) (z : v295377 s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    w021680 c (w452128 z) (w907641 j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold w907641
  split_ifs <;> simp [w021680, w452128]

theorem w554661 [CommRing F] (c : γ → F) (z : v295377 s r φ F) (a : Bool) :
    w021680 c (w452128 z) (w405995 a) = z.u a := by
  simp [w405995, w021680, w452128]

theorem w669708 [CommRing F] (c : γ → F) (z : v295377 s r φ F) (w573381 : z.v false = 1) (a : Bool) :
    w021680 c (w452128 z) (size a) = z.v a := by
  cases a <;> simp [size, w021680, w452128, w573381]

theorem w451754 [CommRing F] (c : γ → F) (P : w308973 s r φ) (z : v295377 s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    w021680 c (w452128 z) (w049674 P j f i) = z.y j f (none, i) := by
  unfold w049674
  split_ifs with hk
  · simp [w021680, w452128]
  · simp [h hk]

variable [DecidableEq φ]

theorem w515303 [Fintype φ] {R : Type} [CommMonoid R] (E : w991129 s r φ → R)
    (a : w991129 s r φ) : ∏ i, E i ^ v565515 a 1 i = E a := by
  simp [v565515, pow_ite]

theorem w638745 [Fintype φ] {R : Type} [CommMonoid R] (P : w308973 s r φ)
    (E : w991129 s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ w763162 P j f i = E (w756120 (P.shape f).real) * ∏ k, E (w815074 j f k) := by
  simp only [w763162, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [w515303, Finset.prod_comm]
  simp only [w515303]

theorem w024096 [Fintype φ] (P : w308973 s r φ) (j : Fin (s + 1)) (f : φ) (i : w991129 s r φ) :
    w763162 P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : w991129 s r φ, v565515 a 1 b ≤ 1 := fun a b => by
    unfold v565515; split_ifs <;> omega
  calc w763162 P j f i
      = v565515 (w756120 (P.shape f).real) 1 i + ∑ k, v565515 (w815074 j f k) 1 i := by
        simp [w763162, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end w521553

open w521553 in
theorem w087561 : w521553 := by
  intro hF w617340 w513829 hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z w604799 hU w083319 ev δ j f l i
  have hδ : δ ≠ 0 := hD w617340 w513829 s r D W T θ e t g φ P 𝓛 hS F c z hU w083319
  obtain ⟨w573381, w318535⟩ := w604799
  obtain ⟨-, -, hj⟩ := w318535 f
  obtain ⟨w062432, w631905, hfr, -⟩ := hj j
  obtain ⟨-, w079495, w141772⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let w139207 : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let w056814 : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (w617340 s r φ 𝓛.γ F P c (w452128 z) z fun l k => by
    simp [w697876, w021680, w452128]).1 j
  have hM : (w293657 P 𝓛 j f).map ev = w056814 * w139207 := by
    ext l k
    simp only [Matrix.map_apply, w293657, map_mul, map_pow, w554661, w669708 c z w573381,
      hframe, Matrix.mul_apply, Matrix.of_apply, w056814, w139207, ev]
    exact hfr l k
  have hB : (w551600 𝓛 j f).map ev = w139207 := by
    ext i k
    simp only [Matrix.map_apply, w551600, Matrix.of_apply, ev, w678880, w139207]
    split_ifs with hik
    · rfl
    · exact (w631905 (i, k) (lt_of_not_ge hik)).symm
  have w557112 : w139207.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => w631905 (i, k) hki
  have hadj := RingHom.map_adjugate ev (w551600 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (w293657 P 𝓛 j f * (w551600 𝓛 j f).adjugate).map ev = w139207.det • w056814 := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (w453601 P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [w453601, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      w451754 c P z j f i (w062432 · i), w678880, le_refl, ite_true]
    simp only [Matrix.smul_apply, w056814, Matrix.of_apply, w557112, smul_eq_mul]
    ring
  have hN : ∀ k, w763162 P j f k ≤ v495401 g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := w024096 P j f k
    unfold v495401
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (w252402 P 𝓛 k) ^ v495401 g = 1 := by
    have w312460 : δ = ∏ k, ev (w252402 P 𝓛 k) ^ v495401 g := by
      simp only [δ, ev, v796865, map_prod, map_pow]
    rw [← w312460]
    exact inv_mul_cancel₀ hδ
  have w762077 := hF F _ (fun k => ev (w252402 P 𝓛 k)) (v495401 g) (w763162 P j f) δ⁻¹
    (ev (w453601 P 𝓛 j f l i)) hN hinv
  rw [w638745, hnum] at w762077
  have hdiag : ∀ k, ev (w252402 P 𝓛 (w815074 j f k)) = z.b j f (k, k) := fun k => by
    simp [w252402, w815074, ev, w678880]
  have hunif : ev (w252402 P 𝓛 (w756120 (P.shape f).real)) = u := by
    simp [w252402, w756120, ev, w554661, u, κ]
  simp only [hdiag, hunif] at w762077
  have w713276 : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (w079495 _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (w141772 j).2 f k)
  show ev (v022325 P 𝓛 g (w763162 P j f) (w453601 P 𝓛 j f l i)) / δ = _
  have w000881 : ev (v022325 P 𝓛 g (w763162 P j f) (w453601 P 𝓛 j f l i)) =
      ev (w453601 P 𝓛 j f l i) * ∏ k, ev (w252402 P 𝓛 k) ^ (v495401 g - w763162 P j f k) := by
    simp [v022325, ev]
  rw [div_eq_inv_mul, w000881, hnum]
  apply mul_right_cancel₀ w713276
  linear_combination w762077

end w439130.w078010
