import P.M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial hiding funext
namespace w675311
namespace w256058

variable {k : Type} [Field k] {N m c : ℕ}

lemma v345744 {w : Fin m → Fin N → k} (h : LinearIndependent k w) : ∃ s : Fin m → Fin N, (Matrix.of fun i j => w i (s j)).det ≠ 0 := by
  obtain ⟨κ, a, h1, h2, h3⟩ := exists_linearIndependent' k (Matrix.of w).col
  have := Finite.of_injective a h1
  have := Fintype.ofFinite κ
  have h4 : Fintype.card κ = m := by
    rw [← finrank_span_eq_card h3, h2, ← Matrix.rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := Matrix.of w) h,
      Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq h4).symm
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 (h3.comp e e.injective))).ne_zero⟩

lemma w683317 {w W : Fin m → Fin N → k} (h : ∀ i, W i ∈ Submodule.span k (Set.range w)) : ∃ d : k, ∀ s : Fin m → Fin N,
    (Matrix.of fun i j => W i (s j)).det = d * (Matrix.of fun i j => w i (s j)).det := by
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h i)
  refine ⟨(Matrix.of M).det, fun s => ?_⟩
  rw [← Matrix.det_mul]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  simp only [Matrix.of_apply, Matrix.mul_apply, ← hM, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma v761929 (B : Matrix (Fin c) (Fin N) k) (κ : Fin c → Fin N) (hB : (Matrix.of fun r q => B r (κ q)).det ≠ 0) (hm : N - c = m)
    (V : Fin N → Fin N → k) (Δ : k) (hΔ : Δ ≠ 0) (h1 : ∀ j, B.mulVec (V j) = 0)
    (h2 : ∀ j i, i ∉ Set.range κ → V j i = if i = j then Δ else 0) : ∃ μ : Fin m → Fin N, LinearIndependent k (fun i => V (μ i)) ∧
      (∀ v, v ∈ Submodule.span k (Set.range fun i => V (μ i)) ↔ B.mulVec v = 0) ∧ (Matrix.of fun i j => V (μ i) (μ j)).det ≠ 0 := by
  have hκ : Function.Injective κ := fun q q' h => by_contra fun n => hB (Matrix.det_zero_of_column_eq n fun r => congrArg (B r) h)
  obtain ⟨μ, hμ, h3⟩ : ∃ μ : Fin m → Fin N, Function.Injective μ ∧ ∀ s, s ∈ Set.range μ ↔ s ∉ Set.range κ := by
    have h : (Finset.univ.image κ)ᶜ.card = m := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ hκ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hm]
    exact ⟨_, (Finset.orderEmbOfFin _ h).injective, fun s => by simp [Finset.range_orderEmbOfFin]⟩
  have h4 : ∀ i j, V (μ i) (μ j) = if i = j then Δ else 0 := fun i j => by
    simp only [h2 _ _ ((h3 _).1 ⟨j, rfl⟩), hμ.eq_iff, eq_comm]
  have h5 : ∀ (g : Fin m → k) j, (∑ i, g i • V (μ i)) (μ j) = g j * Δ := fun g j => by simp [h4]
  refine ⟨μ, Fintype.linearIndependent_iff.2 fun g hg j => (mul_eq_zero.1 ((h5 g j).symm.trans (congrFun hg _))).resolve_right hΔ,
    fun v => ⟨fun h => (Submodule.span_le (p := LinearMap.ker B.mulVecLin)).2 (Set.range_subset_iff.2 fun i => h1 _) h,
      fun h => (Submodule.mem_span_range_iff_exists_fun k).2 ⟨fun i => v (μ i) / Δ, sub_eq_zero.1 ?_⟩⟩, ?_⟩
  · generalize hu : ∑ i, (v (μ i) / Δ) • V (μ i) - v = u
    have w911673 : ∀ s, s ∉ Set.range κ → u s = 0 := fun s hs => by
      obtain ⟨j, rfl⟩ := (h3 s).2 hs
      rw [← hu, Pi.sub_apply, h5, div_mul_cancel₀ _ hΔ, sub_self]
    have h7 : B.mulVec u = 0 := by
      simp only [← hu, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul, h1, h, smul_zero, Finset.sum_const_zero, sub_zero]
    have w376869 := Matrix.eq_zero_of_mulVec_eq_zero hB (v := fun q => u (κ q)) (funext fun r => (Fintype.sum_of_injective κ hκ _
      (fun s => B r s * u s) (fun s hs => by rw [w911673 s hs, mul_zero]) fun _ => rfl).trans (congrFun h7 r))
    funext s
    by_cases hs : s ∈ Set.range κ
    · obtain ⟨q, rfl⟩ := hs
      exact congrFun w376869 q
    · exact w911673 s hs
  · rw [show (Matrix.of fun i j => V (μ i) (μ j)) = Matrix.diagonal fun _ => Δ from Matrix.ext h4, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => hΔ

lemma w884626 {n a e : ℕ} {A : Type} [CommRing A] (φ : A →+* k) (x : Fin N → k) (γ : w915440 N n a A) (G : Fin c → v288669 N A)
    (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) :
    eval₂ φ x (rel e γ G κ μ l l' S S') =
      x l' ^ e * (∏ t, (Matrix.of fun i j => eval₂ φ x (w627130 G κ (μ i) (X (S' t j)))).det) * eval₂ φ x (γ l S) -
      x l ^ e * (∏ t, (Matrix.of fun i j => eval₂ φ x (w627130 G κ (μ i) (X (S t j)))).det) * eval₂ φ x (γ l' S') := by
  simp only [rel, ← coe_eval₂Hom, map_sub, map_mul, map_pow, map_prod, RingHom.map_det, eval₂Hom_X']
  rfl

end w256058
open w256058

theorem w121498 : w274341 → w199437 → w820184 := by
  intro gb cr N n a b e A J _ _ G γ hS hN hγ
  have w382967 : ∀ (k : Type) [Field k] (φ : A →+* k) x (ι : Fin (N - (n + 1)) → J) κ j f, eval₂ φ x (w627130 (G ∘ ι) κ j f) =
      ∑ i, eval₂ φ x (pderiv i f) * eval₂ φ x (w627130 (G ∘ ι) κ j (X i)) := fun k _ φ x ι κ j f => by
    rw [(cr N _ A (G ∘ ι) κ j).1 f, eval₂_sum]
    simp only [eval₂_mul]
  refine ⟨fun h k _ φ x hx => ?_, fun h => ⟨hγ, fun k _ φ x x0 hx => ?_⟩⟩
  · obtain ⟨w, c, h1, h2, h3, h4⟩ := h.2 k φ x hx.1 hx.2
    obtain ⟨h5, w911673⟩ := ((gb N A J G).1 k φ x).2 hx
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    obtain ⟨s, hs⟩ := v345744 h1
    refine ⟨⟨l, fun _ => s, ?_⟩, fun ι κ μ l l' S S' => ?_⟩
    · rw [h4]
      exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero e hl)) (Finset.prod_ne_zero_iff.2 fun _ _ => hs)
    · obtain ⟨d, hd⟩ := w683317 (w := w) (W := fun i s => eval₂ φ x (w627130 (G ∘ ι) κ (μ i) (X s))) fun i =>
        h2.ge ((h5 _).2 fun j => (w382967 k φ x ι κ (μ i) (G j)).symm.trans (Eq.trans (congrArg (eval₂ φ x) (congrArg Matrix.det
          (Matrix.ext fun r q => by cases r using Fin.cases <;> rfl)))
          ((w911673 n w ⟨h1, h2⟩).2.2 (Fin.cons j ι) (Fin.cons (μ i) κ))))
      rw [w884626, h4, h4]
      simp only [hd, Finset.prod_mul_distrib]
      ring
  · obtain ⟨⟨l₁, S₁, h1⟩, h2⟩ := h k φ x ⟨x0, hx⟩
    obtain ⟨ι, κ, g, h3, h4⟩ := hS k φ x ⟨x0, hx⟩
    rw [eval₂_mul, mul_ne_zero_iff] at h4
    have h5 := (((gb N A J G).1 k φ x).1.1 ⟨x0, hx⟩).2
    have w911673 := (((gb N A J G).1 k φ x).2 ⟨x0, hx⟩).1
    have h7 := (((gb N A _ (G ∘ ι)).1 k φ x).2 (((gb N A _ (G ∘ ι)).1 k φ x).1.2 ⟨x0, fun r => h5 _⟩)).1
    obtain ⟨μ, w376869, w004267, w754179⟩ := v761929 (m := n + 1) (Matrix.of fun r s => eval₂ φ x (pderiv s (G (ι r)))) κ
      (fun h0 => h4.2 ((RingHom.map_det (eval₂Hom φ x) _).trans h0)) (by omega)
      (fun j s => eval₂ φ x (w627130 (G ∘ ι) κ j (X s))) _ h4.2
      (fun j => funext fun r => (w382967 k φ x ι κ j (G (ι r))).symm.trans
        ((congrArg (eval₂ φ x) ((cr N _ A (G ∘ ι) κ j).2.1 r)).trans (eval₂_zero _ _)))
      fun j i hi => by
        rw [(cr N _ A (G ∘ ι) κ j).2.2.1 i hi]
        split_ifs
        exacts [rfl, eval₂_zero _ _]
    obtain ⟨l₀, hl⟩ := Function.ne_iff.1 x0
    have w206190 := mul_ne_zero (pow_ne_zero e hl) (Finset.prod_ne_zero_iff.2 fun (_ : Fin a) (_ : _ ∈ Finset.univ) => w754179)
    have h12 := fun l S => eq_div_of_mul_eq w206190 ((mul_comm _ _).trans
      (sub_eq_zero.1 ((w884626 φ x γ (G ∘ ι) κ μ l l₀ S fun _ => μ).symm.trans (h2 ι κ μ l l₀ S fun _ => μ))))
    refine ⟨_, _, w376869, Set.ext fun v => (w004267 v).trans ⟨fun w573381 => (w911673 v).2 fun j => ?_, fun w573381 => funext fun r => (w911673 v).1 w573381 _⟩,
      div_ne_zero (a := eval₂ φ x (γ l₀ fun _ => μ)) (fun h0 => h1 (by rw [h12, h0, mul_zero, zero_div])) w206190, fun l S => (h12 l S).trans
        (by rw [mul_comm, mul_div_right_comm, ← mul_assoc])⟩
    have h13 := (h7 v).2 (congrFun w573381) _ (h3 j)
    simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, h5, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum] at h13
    exact (mul_eq_zero.1 h13).resolve_left h4.1

end w675311
