module
public import P.M29544
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w304008
open MvPolynomial w439130.V.w618655

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, (w951798 (Option τ) Unit g g' H H).1 h hb, hz⟩

theorem w291260 {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : σ → K)
    (H : MvPolynomial σ ℤ) : aeval (f ∘ y) H = f (aeval y H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w696035 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : w854558 g (f ∘ y) (f x)) : w854558 g y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have e : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← w291260, ← e]
  exact hz

namespace w240228

variable {K : Type} [Field K] [CharZero K] {J ι : Type}

def w126133 (A : Finset J) (T' : Finset ι) : Set (J ⊕ ι) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set ι)

theorem w661099 (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι) :
    Sum.elim Y ξ '' w126133 A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [w126133, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem w855260 (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι)
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (w126133 A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → w126133 A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end w240228

open w240228 in
theorem v059528 {K : Type} [Field K] [CharZero K] {γ ι : Type} [Fintype γ] [Fintype ι] (Y : γ → K)
    (ξ : ι → K) :
    ∃ (U : Finset γ) (T : Finset ι), AlgebraicIndependent ℚ (Sum.elim (fun u : U => Y u) fun t : T => ξ t) ∧
      (∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : U => Y u)) (Y j)) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : U => Y u) fun t : T => ξ t))) (ξ i) := by
  classical
  obtain ⟨A, hA, w074116⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset γ => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (w126133 A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [w126133, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have w908940 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (w126133 A ∅) := (Finset.mem_filter.1 hA).2
  have w313435 : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : A => Y u)) (Y j) := by
    intro j
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' w126133 A ∅ := by
      rw [w661099]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra w592256
      have w627888 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (w126133 (insert j A) ∅) := by
        have : w126133 (insert j A) (∅ : Finset ι) = insert (Sum.inl j) (w126133 A ∅) := by
          simp [w126133, Set.image_insert_eq]
        rw [this]
        exact w908940.insert (by rw [← hr]; exact w592256)
      have := w074116 (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, w627888⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨B, w236528, hBmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B : Finset ι => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (w126133 A B)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, w908940⟩⟩
  have hBi : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (w126133 A B) := (Finset.mem_filter.1 w236528).2
  refine ⟨A, B, w855260 Y ξ A B hBi, w313435, fun i => ?_⟩
  by_cases hi : i ∈ B
  · exact isAlgebraic_algebraMap (⟨ξ i, Algebra.subset_adjoin ⟨Sum.inr ⟨i, hi⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : A => Y u) fun t : B => ξ t)))
  · by_contra w592256
    have w627888 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (w126133 A (insert i B)) := by
      have : w126133 A (insert i B) = insert (Sum.inr i) (w126133 A B) := by
        simp [w126133, Set.image_insert_eq, Set.union_insert]
      rw [this]
      exact hBi.insert (by rw [w661099]; exact w592256)
    have := hBmax (insert i B) (Finset.mem_filter.2 ⟨Finset.mem_univ _, w627888⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem w468602 {β Ω E : Type} [CommRing Ω] [CommRing E] [Algebra E Ω]
    (H : MvPolynomial (Option β) ℤ) (a : Ω) (v : β → Ω) :
    ((optionEquivLeft ℤ β H).map (MvPolynomial.map (Int.castRingHom E))).eval₂ (aeval v).toRingHom a =
      aeval (fun o : Option β => o.elim a v) H := by
  induction H using MvPolynomial.induction_on with
  | C n =>
    rw [optionEquivLeft_C, Polynomial.map_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp_all [Polynomial.map_mul, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w723645 {E L γ ι : Type} [Field E] [Field L] [Algebra E L] (c : γ → E) (y : ι → L)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (aeval (Sum.elim (fun j => C (c j)) X) f : MvPolynomial ι E) =
      aeval (Sum.elim (fun j => algebraMap E L (c j)) y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem w979937 {E K₀ γ ι : Type} [Field E] [Field K₀] [Algebra E K₀] (c : γ → E) (w545084 : ι → K₀)
    (x : ι → E) (h : w309589 E w545084 x) (f : MvPolynomial (γ ⊕ ι) ℤ)
    (hf : aeval (Sum.elim (fun j => algebraMap E K₀ (c j)) w545084) f = 0) : aeval (Sum.elim c x) f = 0 := by
  have h1 := h _ ((w723645 c w545084 f).trans hf)
  rw [w723645 c x f] at h1
  simpa using h1

end w387988.w430892.w304008
