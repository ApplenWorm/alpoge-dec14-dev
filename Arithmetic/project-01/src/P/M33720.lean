module

public import P.M64109

@[expose] public section

namespace w439130.w611278.v160468

open Matrix

variable {g n n' r : ℕ} {ι B S R K J L A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : w194980 g n n' ι B S R K}
  (μ : 𝒟.w428298 J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)

private theorem w641283 (u : Fin g → L → A) (a : Fin g) (v : L → A) :
    μ.w774583 y β γ (Function.update u a v) =
      (updateCol (Matrix.of fun i j : Fin g ⊕ Fin r =>
        Sum.elim u (fun b => μ.v157218 y (𝒟.v690442 (μ.func (β b)))) j (γ i))
        (Sum.inl a) fun i => v (γ i)).det := by
  rw [w194980.w428298.w774583]
  congr 1
  ext i (b | b)
  · by_cases h : b = a
    · subst h
      rw [updateCol_self, of_apply, Sum.elim_inl, Function.update_self]
    · rw [updateCol_ne (Sum.inl_injective.ne h), of_apply, of_apply, Sum.elim_inl, Sum.elim_inl,
        Function.update_of_ne h]
  · rw [updateCol_ne Sum.inr_ne_inl, of_apply, of_apply, Sum.elim_inr, Sum.elim_inr]

private theorem w357487 (w307406 : w494858) (hr : μ.w003172 r)
    (u : Fin g → L → A) (a : Fin g) (z : 𝒟.v124024 n) :
    μ.w774583 y β γ (Function.update u a (μ.v157218 y (𝒟.v690442 z))) = 0 := by
  let e : Fin (r + 1) ↪ Fin g ⊕ Fin r :=
    ⟨Fin.cons (Sum.inl a) Sum.inr, Fin.cons_injective_iff.2 ⟨by simp, Sum.inr_injective⟩⟩
  rw [w194980.w428298.w774583]
  refine w307406 A _ _ e _ fun ρ => ?_
  have h : ((Matrix.of fun i j : Fin g ⊕ Fin r =>
      Sum.elim (Function.update u a (μ.v157218 y (𝒟.v690442 z)))
        (fun b => μ.v157218 y (𝒟.v690442 (μ.func (β b)))) j (γ i)).submatrix ρ e) =
      y.mapMatrix (Matrix.of fun i k => μ.form (γ (ρ i))
        (𝒟.v690442 ((Fin.cons z fun b => μ.func (β b) : Fin (r + 1) → 𝒟.v124024 n) k))) := by
    ext i k
    cases k using Fin.cases <;>
      simp only [e, submatrix_apply, of_apply, RingHom.mapMatrix_apply, map_apply,
        Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ, Sum.elim_inl, Sum.elim_inr,
        Function.update_self, w194980.w428298.v157218]
  rw [h, ← RingHom.map_det, hr, map_zero]

private theorem w348875 (w307406 : w494858) (hr : μ.w003172 r)
    (u : Fin g → L → A) (a : Fin g) {v : L → A}
    (w573381 : v ∈ Submodule.span A (Set.range fun z => μ.v157218 y (𝒟.v690442 z))) :
    μ.w774583 y β γ (Function.update u a v) = 0 := by
  induction w573381 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact w357487 μ y β γ w307406 hr u a z
  | zero =>
    rw [w641283]
    exact det_eq_zero_of_column_eq_zero (Sum.inl a) fun i => by simp
  | add x x' _ _ hx hx' =>
    rw [w641283] at hx hx' ⊢
    rw [show (fun i => (x + x') (γ i)) = (fun i => x (γ i)) + fun i => x' (γ i) from rfl,
      det_updateCol_add, hx, hx', add_zero]
  | smul c x _ hx =>
    rw [w641283] at hx ⊢
    rw [show (fun i => (c • x) (γ i)) = c • fun i => x (γ i) from rfl, det_updateCol_smul, hx,
      mul_zero]

private theorem w714191 (w307406 : w494858) (hr : μ.w003172 r)
    (u : Fin g → L → A) (a : Fin g) {v : L → A}
    (w573381 : v - u a ∈ Submodule.span A (Set.range fun z => μ.v157218 y (𝒟.v690442 z))) :
    μ.w774583 y β γ (Function.update u a v) = μ.w774583 y β γ u := by
  have h := w348875 μ y β γ w307406 hr u a w573381
  conv_rhs => rw [← Function.update_eq_self a u]
  simp only [w641283] at h ⊢
  rw [show (fun i => v (γ i)) = (fun i => u a (γ i)) + fun i => (v - u a) (γ i) by ext; simp,
    det_updateCol_add, h, add_zero]

theorem w765452 : w741393 := by
  intro w307406 g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u u' hr hu
  have key : ∀ s : Finset (Fin g),
      μ.w774583 y β γ (fun a => if a ∈ s then u' a else u a) = μ.w774583 y β γ u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h : (fun a => if a ∈ insert i s then u' a else u a) =
          Function.update (fun a => if a ∈ s then u' a else u a) i (u' i) := by
        ext b : 1
        by_cases hb : b = i
        · subst hb; simp
        · simp [hb]
      rw [h, w714191 μ y β γ w307406 hr _ i, ih]
      simpa [hi] using Submodule.neg_mem _ (hu i)
  simpa using (key Finset.univ).symm

end w439130.w611278.v160468
