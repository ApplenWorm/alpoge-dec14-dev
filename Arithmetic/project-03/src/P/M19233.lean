module
public import P.M44104

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

theorem w862624 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {s : ℕ} (h : ∀ a, |p.coeff a| ≤ s) (a : τ →₀ ℕ) :
    |(rename f p).coeff a| ≤ s := by
  classical
  by_cases ha : a ∈ (rename f p).support
  · rw [support_rename_of_injective hf] at ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    rw [coeff_rename_mapDomain f hf]
    exact h b
  · rw [mem_support_iff, not_not] at ha
    rw [ha]
    simp

namespace v897773

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem w276547 (V : v897773 α) (e : α ≃ β) (b : β) :
    b ∈ V.dependent.map e.toEmbedding ↔ e.symm b ∈ V.dependent :=
  Finset.mem_map_equiv

def w819123 (V : v897773 α) (e : α ≃ β) :
    V.dependent.map e.toEmbedding ≃ V.dependent where
  toFun i := ⟨e.symm i, (V.w276547 e i).1 i.2⟩
  invFun j := ⟨e j, (V.w276547 e _).2 (by simp)⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

def w761232 (V : v897773 α) (e : α ≃ β) : v897773 β where
  dependent := V.dependent.map e.toEmbedding
  eqn i := rename e (V.eqn (V.w819123 e i))
  Δ := rename e V.Δ
  w245440 := by
    have hM : (Matrix.of fun i j : V.dependent.map e.toEmbedding =>
        pderiv (j : β) (rename e (V.eqn (V.w819123 e i)))) =
        (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).mapMatrix
          ((Matrix.of fun i j : V.dependent => pderiv (j : α) (V.eqn i)).submatrix
            (V.w819123 e) (V.w819123 e)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      conv_lhs => rw [← e.apply_symm_apply (j : β)]
      exact pderiv_rename (R := ℤ) e.injective _ _
    rw [hM, ← AlgHom.map_det, Matrix.det_submatrix_equiv_self]
    exact map_dvd _ V.w245440

theorem w862133 (V : v897773 α) (e : α ≃ β) (x : V.dependent) :
    (V.w761232 e).eqn ⟨e x, (V.w276547 e _).2 (by simp)⟩ =
      rename e (V.eqn x) := by
  change (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ) (V.eqn (V.w819123 e _)) = _
  congr 2
  ext
  simp [w819123]

theorem w626483 (V : v897773 α) (e : α ≃ β) {q : MvPolynomial α ℤ}
    (hq : q ∈ Ideal.span (Set.range V.eqn)) :
    rename e q ∈ Ideal.span (Set.range (V.w761232 e).eqn) := by
  have h := Ideal.mem_map_of_mem (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).toRingHom hq
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, V.w862133 e x⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem w418884 (e : α ≃ β) {p : MvPolynomial α ℤ} {v : β}
    (w573381 : v ∈ (rename e p).vars) : ∃ u ∈ p.vars, e u = v := by
  classical
  simpa using vars_rename (⇑e) p w573381

theorem w368794 (V : v897773 α) (e : α ≃ β) (hV : V.v967289) :
    (V.w761232 e).v967289 := by
  obtain ⟨d⟩ := hV
  have w578199 : ∀ u, e u ∈ (V.w761232 e).dependent ↔ u ∈ V.dependent := fun u => by
    change e u ∈ V.dependent.map e.toEmbedding ↔ _
    simp
  have w895881 := V.w862133 e ⟨d.w719260, d.w030057⟩
  refine ⟨{
    w719260 := e d.w719260
    w030057 := (w578199 _).2 d.w030057
    degree := d.degree
    degree_pos := d.degree_pos
    leading := rename e d.leading
    remainder := rename e d.remainder
    w108578 := by
      rw [w895881, d.w108578]
      simp
    w768566 := by
      rw [degreeOf_rename_of_injective e.injective]
      exact d.w768566
    w271371 := by
      intro v w573381
      rw [w895881] at w573381
      obtain ⟨u, hu, rfl⟩ := w418884 e w573381
      rcases d.w271371 u hu with h | h
      · exact Or.inl (by rwa [w578199])
      · exact Or.inr (by rw [h])
    w035393 := by
      intro v w573381
      obtain ⟨u, hu, rfl⟩ := w418884 e w573381
      rw [w578199]
      exact d.w035393 u hu
    denominator := rename e d.denominator
    w131410 := by
      intro v w573381
      obtain ⟨u, hu, rfl⟩ := w418884 e w573381
      rw [w578199]
      exact d.w131410 u hu
    w374670 := fun x => rename e (d.w374670 (e.symm x))
    w674642 := by
      intro x hx w713276 v w573381
      obtain ⟨u, hu, rfl⟩ := w418884 e w573381
      have hx' : e.symm x ∈ V.dependent := by rwa [← w578199, e.apply_symm_apply]
      have hne' : e.symm x ≠ d.w719260 := fun h => w713276 (by rw [← h, e.apply_symm_apply])
      rcases d.w674642 _ hx' hne' u hu with h | h
      · exact Or.inl (by rwa [w578199])
      · exact Or.inr (by rw [h])
    w534404 := by
      intro x w713276
      have hne' : ((V.w819123 e x : V.dependent) : α) ≠ d.w719260 := fun h =>
        w713276 (by rw [← h]; simp [w819123])
      change rename e (V.eqn (V.w819123 e x)) = _
      rw [d.w534404 _ hne']
      simp [w819123]
    discriminant := rename e d.discriminant
    w066564 := by
      intro v w573381
      obtain ⟨u, hu, rfl⟩ := w418884 e w573381
      rw [w578199]
      exact d.w066564 u hu
    w435420 := rename e d.w435420
    w525668 := rename e d.w525668
    w096180 := by
      rw [w895881, pderiv_rename e.injective, ← map_mul, ← map_mul, ← map_add, d.w096180]
    w555777 := map_dvd _ d.w555777
    w856439 := map_dvd _ d.w856439
    w411171 := map_dvd _ d.w411171 }⟩

theorem w859974 [Fintype α] [Fintype β] (V : v897773 α) (e : α ≃ β) {s : ℕ}
    (h : V.w016848 s) : (V.w761232 e).w016848 s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(Fintype.card_congr e).symm ▸ h1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (totalDegree_rename_le _ _).trans (h2 _).1
  · exact w862624 e.injective (h2 _).2
  · exact (totalDegree_rename_le _ _).trans h3
  · exact w862624 e.injective h4

end v897773

def v897773.w318007 (ι : Type) [DecidableEq ι] : v897773 (Option ι) where
  dependent := {none}
  eqn _ := X none
  Δ := 0
  w245440 := dvd_zero _

theorem v897773.w772867 (ι : Type) [DecidableEq ι] :
    (v897773.w318007 ι).v967289 :=
  ⟨{w719260 := none
    w030057 := Finset.mem_singleton_self _
    degree := 1
    degree_pos := one_pos
    leading := 1
    remainder := 0
    w108578 := by simp [v897773.w318007]
    w768566 := by simp
    w271371 := by
      intro v w573381
      right
      simpa [v897773.w318007, vars_X] using w573381
    w035393 := by simp
    denominator := 1
    w131410 := by simp
    w374670 := fun _ => 0
    w674642 := by
      intro x hx w713276
      exact absurd (Finset.mem_singleton.1 hx) w713276
    w534404 := by
      rintro ⟨x, hx⟩ w713276
      exact absurd (Finset.mem_singleton.1 hx) w713276
    discriminant := 1
    w066564 := by simp
    w435420 := 0
    w525668 := 1
    w096180 := by simp [v897773.w318007]
    w555777 := dvd_zero _
    w856439 := dvd_zero _
    w411171 := dvd_zero _ }⟩

theorem v897773.w672241 (ι : Type) [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hcard : Fintype.card ι + 1 ≤ s) : (v897773.w318007 ι).w016848 s := by
  classical
  refine ⟨by simpa using hcard, fun _ => ⟨?_, fun a => ?_⟩, by simp [v897773.w318007],
    fun a => by simp [v897773.w318007]⟩
  · simp only [v897773.w318007, totalDegree_X]
    omega
  · simp only [v897773.w318007, coeff_X]
    split_ifs
    · simp
      omega
    · simp

end w439130.w611278
