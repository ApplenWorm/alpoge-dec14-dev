import P.M06625

noncomputable section

namespace w439130.w824234.w287546

open MvPolynomial V.w052580 V.w618655 Height

theorem w306758 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (f ∘ w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

def w106614 (T : List ℕ) (D : v107705) : MvPolynomial ℕ ℤ := D.val (v918387 T X)

theorem w482029 {E : Type} [CommRing E] (T : List ℕ) (D : v107705) (w : ℕ → E) :
    aeval w (w106614 T D) = D.val (v918387 T w) := by
  have hX : ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) ∘ X = w :=
    funext fun i => aeval_X w i
  have h := w820787 ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) (v918387 T X) D
  rw [w164499 _ (map_zero _), hX] at h
  exact h

def w518276 {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) (l : ℕ) : F := if h : l < N then y ⟨l, h⟩ else 0

theorem w192476 {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) : v918387 (List.range N) (w518276 y) = w518276 y := by
  funext l
  rw [w757863]
  split_ifs with h
  · rfl
  · simp [w518276, h]

variable {c : w838412} {N : ℕ} {T : List ℕ} {η x : ℕ → ℂ}

theorem w635160 {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j) :
    i ∘ w518276 y = v918387 (List.range N) x := by
  funext l
  rw [Function.comp_apply, w757863, w518276]
  split_ifs with h
  · exact hy _
  · exact map_zero i

theorem w007237 {e : ℕ} {F : Type} [Field F] (i : F →+* ℂ) (u : Fin T.length → F)
    (hu : ∀ l, i (u l) = x (T.get l)) (h : w536890 e u) : w371575 e T x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := congrArg i h0
  rw [w306758, map_zero] at h1
  rw [← h1]
  congr 2
  funext l
  exact (hu l).symm

theorem w333626 (hC : w323431) (hB : w450958) (w573381 : c.v225906 N T η) {e : ℕ}
    (he : size c.1 ≤ e) (hD : c.1.val (v918387 T x) = 0) : w371575 e T x := by
  let v : ℕ → MvPolynomial (Fin T.length) ℤ := fun k => if h : k < T.length then X ⟨k, h⟩ else 0
  have hv' : ∀ w : ℕ → ℂ, c.1.val (v918387 T w) = aeval (fun l => w (T.get l)) (c.1.val v) := by
    intro w
    rw [← AlgHom.coe_toRingHom, w820787]
    congr 1
    funext k
    by_cases h : k < T.length
    · simp [v, h, w874790 _ _ h]
    · simp [v, h, w808906 _ _ (not_lt.1 h)]
  refine ⟨c.1.val v, fun h0 => w573381.1 ?_, w586498 hB he (hC.bounded c.1 v fun k => ?_), ?_⟩
  · rw [hv' η, h0, map_zero]
  · by_cases h : k < T.length
    · exact Or.inr ⟨⟨k, h⟩, by simp [v, h]⟩
    · exact Or.inl (by simp [v, h])
  · rw [← hv' x]
    exact hD

variable (w573381 : c.v225906 N T η) (hT : ∀ i ∈ T, i < N) (hbelow : w098372 N η x)
  (hD : c.1.val (v918387 T x) ≠ 0) {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j)

include w573381 hT hbelow hD hy in
theorem transfer (Φ : MvPolynomial ℕ ℤ)
    (h : aeval (v189870 (1 / c.1.val (v918387 T η)) (v918387 (List.range N) η)) Φ = 0) :
    aeval (v189870 (1 / c.1.val (v918387 T (w518276 y))) (w518276 y)) Φ = 0 := by
  obtain ⟨k, Ψ, hΨ⟩ := w755664 (w106614 T c.1) Φ
  have hη : aeval (v918387 (List.range N) η) (w106614 T c.1) = c.1.val (v918387 T η) := by
    rw [w482029, w406568 hT]
  have h1 := hΨ ℂ (v918387 (List.range N) η) (by rw [hη]; exact w573381.1)
  rw [hη, ← one_div, h, zero_mul] at h1
  let w306442 : MvPolynomial (Fin N) ℤ := aeval (fun l => if h : l < N then X ⟨l, h⟩ else 0) Ψ
  have w795795 : ∀ w : ℕ → ℂ, aeval (fun j : Fin N => w j) w306442 = aeval (v918387 (List.range N) w) Ψ := by
    intro w
    rw [w922060]
    congr 2
    funext l
    rw [w757863]
    split_ifs <;> simp
  have h2 : aeval (v918387 (List.range N) x) Ψ = 0 := by
    rw [← w795795]
    exact hbelow w306442 (by rw [w795795]; exact h1.symm)
  have hd : c.1.val (v918387 T (w518276 y)) ≠ 0 := by
    intro e
    apply hD
    have h5 := congrArg i e
    rw [map_zero, w820787, w164499 _ (map_zero _), w635160 i hy, w406568 hT] at h5
    exact h5
  have h3 : aeval (w518276 y) Ψ = 0 := by
    apply i.injective
    rw [w306758, w635160 i hy, h2, map_zero]
  have w418463 : aeval (w518276 y) (w106614 T c.1) = c.1.val (v918387 T (w518276 y)) := w482029 _ _ _
  have h4 := hΨ F (w518276 y) (by rw [w418463]; exact hd)
  rw [w418463, h3, ← one_div] at h4
  exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ hd)

include w573381 hT hbelow hD hy in
theorem w086823 (Φ₁ Φ₂ : MvPolynomial ℕ ℤ)
    (h : aeval (v189870 (1 / c.1.val (v918387 T η)) (v918387 (List.range N) η)) Φ₁ =
      aeval (v189870 (1 / c.1.val (v918387 T η)) (v918387 (List.range N) η)) Φ₂) :
    aeval (v189870 (1 / c.1.val (v918387 T (w518276 y))) (w518276 y)) Φ₁ = aeval (v189870 (1 / c.1.val (v918387 T (w518276 y))) (w518276 y)) Φ₂ := by
  have := transfer w573381 hT hbelow hD i hy (Φ₁ - Φ₂) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end w439130.w824234.w287546
