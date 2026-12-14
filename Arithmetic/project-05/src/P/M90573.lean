import P.M56503
import P.M89065

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial w387988.w430892

namespace w493976

open w743285

variable {K : w186652} {A : w864268 K} {r n : ℕ} {c : A.w874488 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : w473788 ρ} {G : ω.w606158}
  {f : Additive (A.v294081 (algebraMap K v864631)) ≃+ G.v294081 v864631}

theorem w937017 (P : A.v294081 (algebraMap K v864631)) : IsIrreducible (Set.range P.left) := by
  rw [← Set.image_univ]
  have h : IsIrreducible (Set.univ : Set (Spec (.of v864631))) := IrreducibleSpace.isIrreducible_univ _
  exact h.image _ P.left.continuous.continuousOn

noncomputable def w195482 (w634787 : w698173) (c : A.w874488 (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    Set A.X.left :=
  open Classical in
  if h : ∃ m, p.IsHomogeneous m then Classical.choose ((w634787 K A r c).1 p _ (Classical.choose_spec h)) else ∅

theorem w277118 (w634787 : w698173) (c : A.w874488 (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    IsClosed (w195482 w634787 c p) := by
  unfold w195482
  split_ifs with h
  · exact (Classical.choose_spec ((w634787 K A r c).1 p _ (Classical.choose_spec h))).1
  · exact isClosed_empty

theorem w687217 (w634787 : w698173) {p : MvPolynomial (Fin (r + 1)) K} (hp : ∃ m, p.IsHomogeneous m)
    {P : A.v294081 (algebraMap K v864631)} {y} (hy : c.w806029 P y) :
    Set.range P.left ⊆ w195482 w634787 c p ↔ aeval y p = 0 := by
  unfold w195482
  rw [dif_pos hp]
  exact (Classical.choose_spec ((w634787 K A r c).1 p _ (Classical.choose_spec hp))).2 P y hy

theorem w741669 (cut : w675249) (w634787 : w698173) (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x) {n' : ℕ} (σ : Fin n' → MvPolynomial (Fin (r + 1)) K)
    {W : Set A.X.left} (hW : IsClosed W) (w455493 : ∀ P y, c.w806029 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W)
    (w292249 : ∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ)
    (S : Set (MvPolynomial (Fin (r + 1)) K)) (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (w691372 : w122875 ρ S v864631)
    (w693242 : ∀ y : Fin (r + 1) → v864631, w947263 ρ S y → ∀ i, aeval y (σ i) = 0) :
    ∃ S' : Set (MvPolynomial (Fin (r + 1)) K), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ w122875 ρ S' v864631 ∧
      (∀ y : Fin (r + 1) → v864631, w947263 ρ S y → w947263 ρ S' y) ∧
      (∃ y : Fin (r + 1) → v864631, w947263 ρ S' y ∧ ¬ w947263 ρ S y) ∧
      ∃ y : Fin (r + 1) → v864631, v915932 ρ y ∧ ¬ w947263 ρ S' y := by
  have w692779 := (w634787 K A r c).2
  have w734129 := w288385 hρ hΛ hf
  set Y := ⋂ p ∈ S, w195482 w634787 c p with w850221
  have w776505 : IsClosed Y := isClosed_biInter fun p _ => w277118 w634787 c p
  have w052208 : ∀ P y, c.w806029 P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0) := by
    intro P y hy
    simp only [w850221, Set.subset_iInter_iff]
    exact forall₂_congr fun p hp => w687217 w634787 (hS p hp) hy
  have hon : ∀ P y, c.w806029 P y → Set.range P.left ⊆ Y → w947263 ρ S y := fun P y hy w768970 =>
    ⟨(w734129 y).1 ⟨P, hy⟩, (w052208 P y hy).1 w768970⟩
  have hYW : Y ⊆ W := w692779 Y W w776505 hW fun P w768970 => by
    obtain ⟨y, hy⟩ := w887413 hf P
    exact w455493 P y hy (w693242 y (hon P y hy w768970))
  have w413901 : IsIrreducible Y := by
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 fun C₁ C₂ hC₁ hC₂ hsub => ?_⟩
    · obtain ⟨y, hy⟩ := w691372.1
      obtain ⟨P, hP⟩ := (w734129 y).2 hy.1
      obtain ⟨x, hx⟩ := (w937017 P).nonempty
      exact ⟨x, (w052208 P y hP).2 hy.2 hx⟩
    obtain ⟨a₁, τ₁, hτ₁, h₁⟩ := cut K A r c C₁ hC₁
    obtain ⟨a₂, τ₂, hτ₂, h₂⟩ := cut K A r c C₂ hC₂
    have w728137 : ∀ j l, ∀ y : Fin (r + 1) → v864631, w947263 ρ S y → aeval y (τ₁ j * τ₂ l) = 0 := by
      intro j l y hy
      obtain ⟨P, hP⟩ := (w734129 y).2 hy.1
      rcases isPreirreducible_iff_isClosed_union_isClosed.1 (w937017 P).isPreirreducible C₁ C₂ hC₁ hC₂
        (((w052208 P y hP).2 hy.2).trans hsub) with h | h
      · rw [map_mul, (h₁ P y hP).1 h j, zero_mul]
      · rw [map_mul, (h₂ P y hP).1 h l, mul_zero]
    have key : (∀ j, ∀ y : Fin (r + 1) → v864631, w947263 ρ S y → aeval y (τ₁ j) = 0) ∨
        ∀ l, ∀ y : Fin (r + 1) → v864631, w947263 ρ S y → aeval y (τ₂ l) = 0 := by
      by_contra hno
      push_neg at hno
      obtain ⟨⟨j, y, hy, hj⟩, ⟨l, y', hy', hl⟩⟩ := hno
      obtain ⟨d₁, hd₁⟩ := hτ₁ j
      obtain ⟨d₂, hd₂⟩ := hτ₂ l
      rcases w691372.2 _ _ _ _ hd₁ hd₂ (w728137 j l) with h | h
      · exact hj (h y hy)
      · exact hl (h y' hy')
    rcases key with h | h
    · refine .inl (w692779 Y C₁ w776505 hC₁ fun P w768970 => ?_)
      obtain ⟨y, hy⟩ := w887413 hf P
      exact (h₁ P y hy).2 fun j => h j y (hon P y hy w768970)
    · refine .inr (w692779 Y C₂ w776505 hC₂ fun P w768970 => ?_)
      obtain ⟨y, hy⟩ := w887413 hf P
      exact (h₂ P y hy).2 fun l => h l y (hon P y hy w768970)
  obtain ⟨Y', w518336, w038950, w373605, w387596⟩ := w292249 Y hYW w776505 w413901
  obtain ⟨a, τ, hτ, hY'⟩ := cut K A r c Y' w518336
  have w915186 : ∀ P y, c.w806029 P y → (Set.range P.left ⊆ Y' ↔ ∀ p ∈ Set.range τ, aeval y p = 0) :=
    fun P y hy => (hY' P y hy).trans (Set.forall_mem_range (p := fun p => aeval y p = 0)).symm
  refine ⟨Set.range τ, (Set.forall_mem_range (p := fun p : MvPolynomial (Fin (r + 1)) K => ∃ m, p.IsHomogeneous m)).2 fun i => hτ i, w461533 w634787 hρ hΛ hf w518336 w038950 _ w915186,
    fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (w734129 y).2 hy.1
    exact ⟨hy.1, (w915186 P y hP).1 (((w052208 P y hP).2 hy.2).trans w373605.1)⟩
  · by_contra hno
    push_neg at hno
    refine w373605.2 (w692779 Y' Y w518336 w776505 fun P hP => ?_)
    obtain ⟨y, hy⟩ := w887413 hf P
    exact (w052208 P y hy).2 (hno y ⟨(w734129 y).1 ⟨P, hy⟩, (w915186 P y hy).1 hP⟩).2
  · by_contra hno
    push_neg at hno
    refine w387596 (Set.eq_univ_of_univ_subset (w692779 _ Y' isClosed_univ w518336 fun P _ => ?_))
    obtain ⟨y, hy⟩ := w887413 hf P
    exact (w915186 P y hy).2 (hno y ((w734129 y).1 ⟨P, hy⟩)).2

end w493976

open w827606 w743285 w493976 in
theorem w188386 : w493976 := by
  intro w290048 cut presentation w634787 w574981 w771921 K _ A r c n' σ e hσ W hW w455493 w292249 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := w398425 w290048 presentation c
  have hirr := w539528 w634787 hρ hΛ hf
  obtain ⟨w871030, _, _, o, ξ, w938824, w117854, hadj, hξ⟩ := w278811 (E := v864631) hρ hirr
  have w219096 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → v864631, v915932 ρ y → aeval y q = 0) :=
    fun q m hq => w537941 hρ hirr w938824 hξ hq
  have hgen := w994200 (ω := ω) hρ hΛ w938824 w117854 hadj w219096
  have w734129 := w288385 hρ hΛ hf
  have w845741 : v178736 σ := fun i => ⟨e, hσ i⟩
  have w786965 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have w527015 : Set.univ ⊆ W := (w634787 K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := w887413 hf P
      exact w455493 P y hy fun i => (w219096 (σ i) e (hσ i)).1 (hno i) y ((w734129 y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := w292249 Set.univ w527015 isClosed_univ (v874040 A)
    exact hY'.2 (Set.subset_univ _)
  have w127619 := w574981 K r (Fin n) ρ hρ ω G span closed w871030 o ξ hgen hΛ (Fin n') σ w845741 w786965
  have w779375 : ω.w289368 w871030 σ := fun L _ _ b x hx w689345 =>
    w083411 (E := v864631) hρ hirr w117854 hξ w219096 σ w845741
      (fun S hS w691372 w693242 => w741669 cut w634787 hρ hΛ hf σ hW w455493 w292249 S hS w691372 w693242) L b x hx.2.1 hx.2.2 w689345
  obtain ⟨q, m, A₀, B₀, hq, w401847, h⟩ :=
    w771921 K r (Fin n) ρ hρ ω G span closed w871030 o ξ hgen (Fin n') σ e hσ w779375 w127619 ε hε
  obtain ⟨Z, w512847, w921384⟩ := (w634787 K A r c).1 q m hq
  refine ⟨Z, B₀, w512847, fun w336062 => w401847 ((w219096 q m hq).2 fun y hy => ?_), fun F _ w345919 P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (w734129 y).2 hy
    exact (w921384 P y hP).1 (w336062 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion w345919).toRingHom.toAlgebra
  haveI : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F v864631 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨v576004 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [w901920, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((w901920 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (w921384 _ _ ((hf _ _).1 (w473788.v294081.w627354 _))).2 (hPb ())
  · rw [w767303 hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end w630365
