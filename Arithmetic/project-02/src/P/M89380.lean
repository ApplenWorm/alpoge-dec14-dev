import P.M76444

noncomputable section

namespace w439130.w893729.v425721

namespace w793779

open Filter

variable {K : Type} [Field K] {A : Subfield K}

theorem w969088 {r : ℕ} (M : ∀ τ : v359570 K, Matrix (Fin r) (Fin r) τ.k)
    (p : ∀ τ : v359570 K, Fin r → τ.k) (c : Fin r) (hM : ∀ i j, w851393 A fun τ => M τ i j)
    (hp : ∀ i, w851393 A fun τ => p τ i) (i j : Fin r) :
    w851393 A fun τ => (M τ).updateCol c (p τ) i j := by
  by_cases h : j = c
  · subst h
    simpa [Matrix.updateCol_self] using hp i
  · simpa [Matrix.updateCol_ne h] using hM i j

variable (hA : w148383 A) (hm : w264690 A) {J : Type} [Fintype J] {r : ℕ}
  (M : ∀ τ : v359570 K, Matrix (Fin r) J τ.k) (ω : v359570 K → J → ℝ)
  (hM : ∀ i j, w851393 A fun τ => M τ i j) (hω : ∀ j, v174850 A fun τ => ω τ j)
include hA hm hM hω

theorem w328594 : v174850 A fun τ => w085440 τ.v (M τ) (ω τ) :=
  hm.sup (Fin r → J) (fun σ τ => τ.v ((M τ).submatrix id σ).det * ∏ j, ω τ (σ j)) fun σ =>
    hm.mul _ _ (hm.atom _ (hA.det r (fun τ => (M τ).submatrix id σ) fun i j => hM i (σ j)))
      (hm.prod (Fin r) Finset.univ (fun j τ => ω τ (σ j)) fun j _ => hω (σ j))

omit hA in
theorem w638591 : v174850 A fun τ => top τ.v (M τ) (ω τ) :=
  hm.sup (Fin r × J) (fun q τ => τ.v (M τ q.1 q.2) * ω τ q.2) fun q =>
    hm.mul _ _ (hm.atom _ (hM q.1 q.2)) (hω q.2)

theorem w181808 : v174850 A fun τ => v887172 τ.v (M τ) (ω τ) :=
  hm.mul _ _ (hm.pow _ r (hm.max _ _ hm.one (w638591 hm M ω hM hω)))
    (hm.max _ _ hm.one (hm.inv _ (w328594 hA hm M ω hM hω)))

theorem w628501 (p : ∀ τ : v359570 K, Fin r → τ.k) (hp : ∀ i, w851393 A fun τ => p τ i) :
    v174850 A fun τ => w955998 τ.v (M τ) (ω τ) (p τ) := by
  have hs : v174850 A fun τ => ⨆ x : (Fin r → J) × Fin r,
      τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j) :=
    hm.sup ((Fin r → J) × Fin r) (fun x τ => τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j)) fun x =>
      hm.mul _ _ (hm.atom _ (hA.det r _ (w969088 (fun τ => (M τ).submatrix id x.1) p x.2
          (fun i j => hM i (x.1 j)) hp)))
        (hm.prod (Fin r) _ (fun j τ => ω τ (x.1 j)) fun j _ => hω (x.1 j))
  exact hm.congr _ _ (hm.mul _ _ hs (hm.inv _ (w328594 hA hm M ω hM hω)))
    (Eventually.of_forall fun τ => (div_eq_mul_inv _ _).symm)

end w793779

open w793779 in
theorem w207655 : w670420 := fun hA hm K _ _ _ A _ M ω hM hω =>
  ⟨w328594 (hA K A) (hm K A) M ω hM hω, w181808 (hA K A) (hm K A) M ω hM hω,
    fun p hp => w628501 (hA K A) (hm K A) M ω hM hω p hp⟩

end w439130.w893729.v425721
