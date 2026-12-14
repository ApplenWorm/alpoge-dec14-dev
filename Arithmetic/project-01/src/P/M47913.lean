module
public import P.M57687
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w939290

open MvPolynomial Matrix w439130.V.w618655 Fintype

section Laws
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w266155 (hP : v992012 g P) (n : ℕ) : v992012 (n * g) (P ^ n) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP n

theorem w954167 [DecidableEq σ] (hP : v992012 g P) (i : σ) : v992012 (2 * g) (pderiv i P) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem w903527 {τ : Type} (hP : v992012 g P) (f : σ → τ) : v992012 g (rename f P) :=
  (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem w480969 (hP : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 hP

theorem w002415 : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

theorem w231464 : v992012 g (0 : MvPolynomial σ ℤ) := (w951798 σ σ g g 0 0).2.1

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w951798 σ σ 1 1 0 0).2.2.1 i

theorem w418337 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem w524220 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (s.card * g) (∏ i ∈ s, f i) :=
  ((w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

theorem w975226 {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, v992012 g (M i j)) : v992012 (card τ * (g + card τ)) M.det :=
  (w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Laws

variable {G : ℕ → ℕ} (hG : w767388 G) {𝒞 : Cone} {g s : ℕ} {𝓗 : w303889 𝒞 g} (hS : 𝓗.v686540 s) {τ : Type}
  [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (w719490 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

omit [DecidableEq τ] in
theorem v728609 (hS : 𝓗.v686540 s) : card 𝒞.θ ≤ s ∧ card 𝒞.η ≤ s ∧ card 𝒞.Φ ≤ s ∧ card 𝓗.E ≤ s ∧ g ≤ s ∧ 𝒞.k₁ ≤ s := by
  have h := hS.w849280
  rw [Fintype.card_sum] at h
  omega

include hG hS

theorem w470012 (j : Fin g) (q : τ × 𝓗.E) : v992012 (G^[2] s) (w811814 𝓗 a₀ E₀ j q) := by
  have w220495 : ∀ c ∈ (Finset.univ : Finset 𝒞.θ),
      v992012 (s + 1) (rename Sum.inl (𝓗.R a₀ (E₀ j) q.2 c) * (X (.inr (q.1, .inl c)) : MvPolynomial (Base 𝒞 τ) ℤ)) :=
    fun c _ => w248387 (w903527 (hS.w382262.2.2.1 _ _ _ _) _) (w721313 _)
  refine w586498 (w418337 _ _ w220495) ?_
  rw [Finset.card_univ]
  exact hG.v707039 (i := 1) (by simpa using hG.v269580 s) ((v728609 hS).1.trans (hG.w016201 1 s))


theorem w704405 (hk : k ≤ g) : v992012 (G^[4] s) (w170175 𝓗 a₀ E₀ col σ) := by
  have w099518 : k ≤ G^[2] s := hk.trans ((v728609 hS).2.2.2.2.1.trans (hG.w016201 2 s))
  refine w586498 (w975226 _ fun i j => w470012 hG hS a₀ E₀ _ _) ?_
  rw [Fintype.card_fin]
  exact hG.v904578 (i := 3) (hG.up w099518 (by norm_num)) (hG.v707039 le_rfl w099518)

theorem w620143 (hk : k ≤ g) (i j : Fin k) :
    v992012 (G^[4] s) ((w207319 (w811814 𝓗 a₀ E₀) col σ).adjugate i j) := by
  have w099518 : k ≤ G^[2] s := hk.trans ((v728609 hS).2.2.2.2.1.trans (hG.w016201 2 s))
  rw [adjugate_apply]
  refine w586498 (w975226 (g := G^[2] s) _ fun a b => ?_) ?_
  · rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact w002415
      · exact w231464
    · exact w470012 hG hS a₀ E₀ _ _
  · rw [Fintype.card_fin]
    exact hG.v904578 (i := 3) (hG.up w099518 (by norm_num)) (hG.v707039 le_rfl w099518)

theorem w055376 (hk : k ≤ g) (i : Fin (g - k)) (j : Fin g) :
    v992012 (G^[6] s) (w428683 (w811814 𝓗 a₀ E₀) col σ i j) := by
  have w099518 : k ≤ G^[4] s := hk.trans ((v728609 hS).2.2.2.2.1.trans (hG.w016201 4 s))
  unfold w428683
  rcases σ.symm j with i' | t
  · simp only [Sum.elim_inl]
    split_ifs
    · exact w586498 (w704405 hG hS a₀ E₀ col σ hk) (hG.w324033 (by norm_num) le_rfl)
    · exact w231464
  · simp only [Sum.elim_inr, vecMul, dotProduct]
    refine w480969 (w586498 (w418337 _ _ fun c _ => w248387
      (w470012 hG hS a₀ E₀ _ _) (w620143 hG hS a₀ E₀ col σ hk c t)) ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.v707039 (i := 5) (hG.v707039 (hG.up le_rfl (by norm_num)) le_rfl) (hG.up w099518 (by norm_num))

theorem w130886 (hk : k ≤ g) (I : Fin k → 𝓗.E) : v992012 (G^[8] s) (w078823 𝓗 a₀ E₀ col σ I) := by
  have hgs : g ≤ G^[6] s := (v728609 hS).2.2.2.2.1.trans (hG.w016201 6 s)
  refine w586498 (w975226 (g := G^[6] s) _ fun a b => ?_) ?_
  · rcases a with i | i
    · exact w055376 hG hS a₀ E₀ col σ hk i _
    · exact w586498 (w903527 (hS.w382262.2.1 _) _) (hG.w016201 6 s)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hk]
    exact hG.v904578 (i := 7) (hG.up hgs (by norm_num)) (hG.v707039 le_rfl hgs)

theorem w159122 (hk : k ≤ g) (j : v262029 𝓗 k) : v992012 (G^[9] s) (w388306 𝓗 a₀ E₀ col σ j) := by
  have w735523 : s ≤ G^[8] s := hG.w016201 8 s
  rcases j with ⟨i, j⟩ | I | q | c
  · exact w586498 (w055376 hG hS a₀ E₀ col σ hk i j) (hG.w324033 (by norm_num) le_rfl)
  · exact w586498 (w248387 (w903527 (hS.w382262.2.1 _) _) (w130886 hG hS a₀ E₀ col σ hk I))
      (hG.v707039 w735523 le_rfl)
  · have hr : g - k ≤ s := (Nat.sub_le g k).trans (v728609 hS).2.2.2.2.1
    refine w586498 (w903527 (w248387 (hS.w382262.2.1 _) (w266155 (hS.w382262.1 _) _)) _) ?_
    have h1 : (g - k) * s ≤ G^[1] s := hG.v904578 (i := 0) hr le_rfl
    exact hG.up (hG.v707039 (i := 1) (hG.w016201 1 s) h1) (by norm_num)
  · exact w002415

theorem w294983 (hk : k ≤ g) (hPc : ∀ c, v992012 (G s) (w719490 c)) (j : v262029 𝓗 k) :
    v992012 (G^[9] s) (w760308 𝓗 a₀ E₀ col σ T w719490 α f j) := by
  have hr : g - k ≤ s := (Nat.sub_le g k).trans (v728609 hS).2.2.2.2.1
  have w099518 : k ≤ s := hk.trans (v728609 hS).2.2.2.2.1
  rcases j with ⟨i, j⟩ | I | q | c | u
  · exact w586498 (w704405 hG hS a₀ E₀ col σ hk) (hG.w324033 (by norm_num) le_rfl)
  · refine w586498 (w248387 (w266155 (w704405 hG hS a₀ E₀ col σ hk) _)
      (w266155 (w903527 (hS.w382262.2.1 _) _) _)) ?_
    have h1 : (g - k) * G^[4] s ≤ G^[5] s := hG.v904578 (hr.trans (hG.w016201 4 s)) le_rfl
    have h2 : k * s ≤ G^[5] s := hG.up (hG.v904578 (i := 0) w099518 le_rfl) (by norm_num)
    exact hG.up (hG.v707039 h1 h2) (by norm_num)
  · exact w002415
  · refine w586498 (w903527 (w954167 (hPc c) _) _) ?_
    have h2 : 2 ≤ G^[1] s := by have := hG.w188650 s; simp only [Function.iterate_one]; omega
    exact hG.up (hG.v904578 (i := 1) h2 le_rfl) (by norm_num)
  · refine w586498 (w903527 (w248387 (w248387 (hS.w382262.2.2.2 _) (hS.w382262.1 _))
      (hS.w382262.2.1 _)) _) ?_
    have h1 : s + s ≤ G^[1] s := hG.v707039 (i := 0) le_rfl le_rfl
    exact hG.up (hG.v707039 (i := 1) h1 (hG.w016201 1 s)) (by norm_num)

end w439130.w611278.w960669.w939290
