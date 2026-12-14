import P.M72033

set_option autoImplicit false
noncomputable section
open MvPolynomial hiding funext

namespace w675311.E.w927262

theorem null {k K ι : Type} [Field k] [IsAlgClosed k] [Field K] {N : ℕ} (H : ι → v288669 N k) (f : v288669 N k)
    (h : ∀ x : Fin N → k, x ≠ 0 → (∀ i, eval x (H i) = 0) → eval x f = 0) (φ : k →+* K) (x : Fin N → K) (h0 : x ≠ 0)
    (hx : ∀ i, eval₂ φ x (H i) = 0) : eval₂ φ x f = 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
  have h1 : X l * f ∈ (Ideal.span (Set.range H)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro y hy
    rw [map_mul, aeval_X]
    by_cases e : y = 0
    · exact mul_eq_zero_of_left (congrFun e l) _
    · exact mul_eq_zero_of_right _ (h y e fun i => hy _ (Ideal.subset_span ⟨i, rfl⟩))
  have h2 : Ideal.span (Set.range H) ≤ RingHom.ker (eval₂Hom φ x) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 hx)
  have h3 : eval₂Hom φ x (X l * f) = 0 := ((RingHom.ker_isPrime (eval₂Hom φ x)).radical_le_iff.2 h2) h1
  rw [map_mul, eval₂Hom_X'] at h3
  exact (mul_eq_zero.1 h3).resolve_left hl

variable {N n a b e : ℕ} {A J k : Type} [CommRing A] [Fintype J] [Field k] {G : J → v288669 N A} {φ : A →+* k}
  {x : Fin N → k}

theorem v833398 (gb : w274341) (cr : w199437) (ci : w820184) (hS : w802996 (N - (n + 1)) G) (hN : n + 1 ≤ N)
    (hx : w662836 (gen G) φ x) (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N) (μ : Fin N) (j : J) :
    ∑ m, eval₂ φ x (pderiv m (G j)) * eval₂ φ x (w627130 (G ∘ ι) κ μ (X m)) = 0 := by
  have h0 : w487496 n 0 0 0 (gen G) fun _ _ => 1 := by
    refine (ci N n 0 0 0 A J G _ hS hN fun _ _ => by simpa using isHomogeneous_one (Fin N) A).2 fun k _ φ x hx => ⟨?_, ?_⟩
    · obtain ⟨l, -⟩ := Function.ne_iff.1 hx.1
      exact ⟨l, Fin.elim0, by simp⟩
    · intro ι κ μ l l' S S'
      simp [rel]
  obtain ⟨w, c, h1, h2, -⟩ := h0.2 k φ x hx.1 hx.2
  have h3 := ((((gb N A J G).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2.2 (Fin.cons j ι) (Fin.cons μ κ)
  have h4 : eval₂ φ x (w627130 (G ∘ ι) κ μ (G j)) = 0 :=
    Eq.trans (congrArg (eval₂ φ x) (congrArg Matrix.det (Matrix.ext fun r q => by cases r using Fin.cases <;> rfl))) h3
  rw [(cr N _ A (G ∘ ι) κ μ).1 (G j), eval₂_sum] at h4
  simpa only [eval₂_mul] using h4

theorem v455516 (gb : w274341) {γ : w915440 N n a A} (h : w487496 n a b e (gen G) γ) (hx : w662836 (gen G) φ x)
    (w : Fin (n + 1) → Fin N → k) (hw : ∀ i j, ∑ m, eval₂ φ x (pderiv m (G j)) * w i m = 0) (l l' : Fin N)
    (S S' : Fin a → Fin (n + 1) → Fin N) :
    x l' ^ e * (∏ t, (Matrix.of fun i j => w i (S' t j)).det) * eval₂ φ x (γ l S) =
      x l ^ e * (∏ t, (Matrix.of fun i j => w i (S t j)).det) * eval₂ φ x (γ l' S') := by
  obtain ⟨w₀, c, -, h2, -, h4⟩ := h.2 k φ x hx.1 hx.2
  obtain ⟨d, hd⟩ := w256058.w683317 (w := w₀) (W := w) fun i => h2.ge (((((gb N A J G).1 k φ x).2 hx).1 _).2 (hw i))
  rw [h4, h4]
  simp only [hd, Finset.prod_mul_distrib]
  ring

theorem v037707 (gb : w274341) (ci : w820184) [IsAlgClosed k] {G : J → v288669 N k} {γ : w915440 N n a k}
    (hS : w802996 (N - (n + 1)) G) (hN : n + 1 ≤ N) (hγ : ∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b))
    (h : ∀ x : Fin N → k, x ≠ 0 → (∀ j, eval x (G j) = 0) → (∃ l S, eval x (γ l S) ≠ 0) ∧
      ∀ (ι : Fin (N - (n + 1)) → J) κ μ l l' S S', eval x (rel e γ (G ∘ ι) κ μ l l' S S') = 0) :
    w487496 n a b e (gen G) γ := by
  refine (ci N n a b e k J G γ hS hN hγ).2 fun K _ φ x hx => ?_
  obtain ⟨h0, h1⟩ := ((gb N k J G).1 K φ x).1.1 hx
  refine ⟨by_contra fun h2 => ?_, fun ι κ μ l l' S S' => null G _ (fun y w253539 hy => (h y w253539 hy).2 ι κ μ l l' S S') φ x h0 h1⟩
  push Not at h2
  have h3 := null (Sum.elim G fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ u.1 u.2) 1 (fun y w253539 hy => by
    obtain ⟨l, S, h4⟩ := (h y w253539 fun j => hy (.inl j)).1
    exact absurd (hy (.inr (l, S))) h4) φ x h0 (Sum.forall.2 ⟨h1, fun u => h2 u.1 u.2⟩)
  simp at h3

end w675311.E.w927262
