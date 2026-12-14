import P.M51607

noncomputable section

namespace w439130.w824234.w000834

open MvPolynomial V.w052580

theorem w104209 {σ B B' : Type} [CommRing B] [CommRing B'] [Algebra ℤ B] [Algebra ℤ B'] (φ : B →+* B')
    (v : σ → B) (P : MvPolynomial σ ℤ) : φ (aeval v P) = aeval (φ ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem v768383 (p : v107705) (x : ℕ → w742652 N η) : ((p.val x : w742652 N η) : ℂ) = p.val fun k => (x k : ℂ) :=
  (w820787 (w742652 N η).val.toRingHom x p).symm

theorem w409174 (hT : ∀ i ∈ T, i < N) {i : ℕ} (hi : i < N) :
    (fun k => ((v189870 (w003080 N η i) (w975862 N η T) k : w742652 N η) : ℂ)) = v189870 (η i) (v918387 T η) := by
  funext k
  cases k with
  | zero => exact w740365 N η hi
  | succ k => exact w812156 N η T hT k

theorem w284820 (h : w173926) (hT : ∀ i ∈ T, i < N) {Q : List v107705} (hQ : v352400 N T Q η) {i : ℕ}
    (hi : i < N) : IsAlgebraic (w851393 N η T) (w003080 N η i) := by
  rcases hQ i hi with w941877 | ⟨h0, h1⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem w941877
    have hm : w003080 N η T[l] ∈ w851393 N η T := Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : w851393 N η T)
  obtain ⟨E, hE⟩ : ∃ E, E = (Q.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨_, rfl⟩
  have w107972 : ∀ x : ℕ → w742652 N η, (Q.getD i []).val x = aeval x E := fun x => by
    rw [hE]; exact (h _ []).2.2.2.2.2.1 _ x
  have w378460 : ∀ x : ℕ → w742652 N η, ((Q.getD i []).v187407 0).val x = aeval x (pderiv 0 E) := fun x => by
    rw [w572598 h, hE]
  let vA : ℕ → Polynomial (w851393 N η T) := v189870 Polynomial.X fun k => Polynomial.C ⟨w975862 N η T k, w252080 N η T k⟩
  let vK : ℕ → Polynomial (w742652 N η) := v189870 Polynomial.X fun k => Polynomial.C (w975862 N η T k)
  have w428092 : Polynomial.map (algebraMap (w851393 N η T) (w742652 N η)) (aeval vA E) = aeval vK E := by
    have : ⇑(Polynomial.mapRingHom (algebraMap (w851393 N η T) (w742652 N η))) ∘ vA = vK := by
      funext k
      cases k with
      | zero => simp [vA, vK]
      | succ k => simp [vA, vK]
    rw [← Polynomial.coe_mapRingHom, w104209, this]
  have w000881 : ∀ z (P : MvPolynomial ℕ ℤ), Polynomial.eval z (aeval vK P) = aeval (v189870 z (w975862 N η T)) P := by
    intro z P
    have : ⇑(Polynomial.evalRingHom z) ∘ vK = v189870 z (w975862 N η T) := by
      funext k
      cases k <;> simp [vK]
    rw [← Polynomial.coe_evalRingHom, w104209, this]
  have w197245 : Polynomial.derivative (aeval vK E) = aeval vK (pderiv 0 E) := by
    have := w936188 (Polynomial.derivative' : Derivation (w742652 N η) _ _) vK {0} ?_ E
    · simpa [vK] using this
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k => simp [vK]
  have hK : aeval vK E ≠ 0 := by
    intro w918091
    have := congrArg (Polynomial.eval (w003080 N η i)) (congrArg Polynomial.derivative w918091)
    rw [w197245, w000881, Polynomial.derivative_zero, Polynomial.eval_zero, ← w378460] at this
    apply h1
    rw [← w409174 hT hi, ← v768383, this, ZeroMemClass.coe_zero]
  have hp0 : aeval vA E ≠ 0 := fun hp => hK (by rw [← w428092, hp, Polynomial.map_zero])
  have w432456 : (aeval vA E).eval₂ (algebraMap (w851393 N η T) (w742652 N η)) (w003080 N η i) = 0 := by
    rw [← Polynomial.eval_map, w428092, w000881, ← w107972]
    have : (((Q.getD i []).val (v189870 (w003080 N η i) (w975862 N η T)) : w742652 N η) : ℂ) = 0 := by
      rw [v768383, w409174 hT hi]
      exact h0
    exact_mod_cast this
  exact ⟨aeval vA E, hp0, w432456⟩

theorem w363197 (h : w173926) (hT : ∀ i ∈ T, i < N) {Q : List v107705} (hQ : v352400 N T Q η)
    (y : w742652 N η) : IsAlgebraic (w851393 N η T) y ∧ v208099 N η T y := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range fun i : Fin N => w003080 N η i) := by
    rw [w732841]
    exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨w284820 h hT hQ i.2, ⟨1, by simp, w644606 _ _⟩⟩
  | algebraMap q =>
    have hm : algebraMap ℚ (w742652 N η) q ∈ w851393 N η T := Subalgebra.algebraMap_mem _ q
    exact ⟨isAlgebraic_algebraMap (⟨_, hm⟩ : w851393 N η T), w567223 hm⟩
  | add y z _ _ hy hz => exact ⟨hy.1.add hz.1, hy.2.add hz.2⟩
  | inv y _ hy => exact ⟨IsAlgebraic.inv_iff.mpr hy.1, hy.2.v308409 hy.1⟩
  | mul y z _ _ hy hz => exact ⟨hy.1.mul hz.1, hy.2.mul hz.2⟩

theorem w465704 (h : w173926) (hT : ∀ i ∈ T, i < N) (hgen : w597018 T η) {Q : List v107705}
    (hQ : v352400 N T Q η) : IsTranscendenceBasis ℚ (w975244 N η T) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨?_, ⟨fun y => (w363197 h hT hQ y).1⟩⟩
  refine AlgebraicIndependent.of_comp (w742652 N η).val ?_
  have : ((w742652 N η).val ∘ w975244 N η T) = fun l => η (T.get l) := by
    funext l
    exact w740365 N η (hT _ (List.get_mem T l))
  rw [this]
  exact hgen

theorem w181075 (h : w173926) (hT : ∀ i ∈ T, i < N) {Q : List v107705} (hQ : v352400 N T Q η) {k : ℕ}
    (y : Fin k → w742652 N η) : ∃ D : MvPolynomial ℕ ℤ, aeval (w975862 N η T) D ≠ 0 ∧ ∀ j, w598075 N η T D (y j) := by
  choose D hD hP using fun j => (w363197 h hT hQ (y j)).2
  refine ⟨∏ j, D j, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (hP j).v229617 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i)

end w439130.w824234.w000834
