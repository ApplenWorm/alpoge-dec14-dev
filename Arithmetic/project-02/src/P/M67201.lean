module
public import P.M17812
public import P.M98030
public import P.M12867
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655 w840643

theorem w840643 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w190408 : w215539) (S : w192698)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.w534570 g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.v079265 o₁ ζ) {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {C : IntermediateField S.E Ω} (Γ : S.w778601 g θ P o ξ C) :
    ∃ (γ : Type) (_ : Fintype γ) (k' K' : Type) (_ : Field k') (_ : CharZero k') (_ : Field K') (_ : CharZero K')
      (_ : Algebra k' K') (f : S.k →+* k') (c : γ → k') (j₀ : γ) (w005195 : Fin (S.r + 1) → K') (φ : K' →+* Ω)
      (Φ : (S.ω.v288993 f).w126505 o w005195) (U : Finset γ) (T : Finset (Fin (S.r + 1))),
      Φ.w534570 (G^[3] g) c U T ∧ c j₀ = f θ ∧ (∀ l, φ (w005195 l) = ξ l) ∧
      (∀ a, φ (algebraMap k' K' (f a)) = algebraMap S.k Ω a) ∧
      (∀ j, w854558 (G^[3] g) (w970900 c U w005195 T) (algebraMap k' K' (c j))) ∧
      gen (Sum.elim (fun j => algebraMap k' K' (c j)) w005195) = ⊤ ∧
      ∀ j, φ (algebraMap k' K' (c j)) = algebraMap S.k Ω θ ∨
        (∃ i, φ (algebraMap k' K' (c j)) = algebraMap C Ω (Γ.u i)) ∨
          ∃ i b, φ (algebraMap k' K' (c j)) = algebraMap S.E Ω (Γ.lam i b) := by
  classical
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨n, D, e, σ, hδ, w382228, w863052, w575570, w442929⟩ := w911203 S Γ
  let w722205 : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → Ω := fun j => j.elim (algebraMap S.k Ω θ)
    (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun x => algebraMap S.E Ω (Γ.lam x.1 x.2))
  let k' : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range w722205)
  have w960916 : ∀ j, w722205 j ∈ k' := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have w634171 : ∀ a : S.k, algebraMap S.k Ω a ∈ k' := by
    intro a
    let φ₀ := IsScalarTower.toAlgHom ℚ S.k Ω
    have h : φ₀ a ∈ (IntermediateField.adjoin ℚ {θ}).map φ₀ :=
      (IntermediateField.mem_map _).2 ⟨a, hD.1 ▸ IntermediateField.mem_top, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (w960916 none)) h
  let f : S.k →+* k' := (algebraMap S.k Ω).codRestrict k' w634171
  have hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a := fun a => rfl
  have w732115 : ∀ i, ∀ x ∈ k', D i x = 0 := by
    intro i x hx
    refine w671996.w715105 ((D i).restrictScalars ℚ) (S := Set.range w722205) ?_
      (isAlgebraic_algebraMap (⟨x, hx⟩ : k'))
    rintro _ ⟨j | j | j, rfl⟩
    · change D i (algebraMap S.k Ω θ) = 0
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω, Derivation.map_algebraMap]
    · exact w575570 i j
    · exact (D i).map_algebraMap _
  have he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k' := fun i a =>
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, rfl⟩; exact w960916 (some (Sum.inr x))) (w382228 i a)
  have w477261 : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.w911943 D' P (σ s) • D s :=
    fun D' h => w442929 D' fun j => h _ (w960916 (some (Sum.inl j)))
  obtain ⟨Φ, a', ha', w355875⟩ := w019431 S k' ξ w190408 hΛ K o₁ ζ hgen Γ.w821796 Γ.w994966 f hf D e σ hδ
    he w863052 w732115 w477261
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let w005195 := w401966 S k' ξ
  let c : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → k' := fun j => ⟨w722205 j, w960916 j⟩
  let U : Finset (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) :=
    Finset.univ.map ⟨fun i => some (Sum.inl i), fun i j h => by simpa using h⟩
  have hU : ∀ i, some (Sum.inl i) ∈ U := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let w094317 : Fin Γ.a ≃ U := Equiv.ofBijective (fun i => ⟨_, hU i⟩) ⟨fun i j h => by simpa using h, fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 j.2
    exact ⟨i, Subtype.ext hi⟩⟩
  let E : U ⊕ Γ.T ≃ Fin Γ.a ⊕ Γ.T := Equiv.sumCongr w094317.symm (Equiv.refl _)
  let y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  have w559697 : ∀ x, K'.val (w970900 c U w005195 Γ.T x) = y (E x) := by
    rintro (j | t)
    · change w722205 j.1 = algebraMap C Ω (Γ.u (w094317.symm j))
      have hj : j.1 = some (Sum.inl (w094317.symm j)) := congrArg Subtype.val (w094317.apply_symm_apply j).symm
      rw [hj]
      rfl
    · rfl
  have w240261 : ∀ {z : K'} {m : ℕ}, w854558 m y (K'.val z) → w854558 m (w970900 c U w005195 Γ.T) z := by
    intro z m h
    have h3 := w446235 E h
    have h4 : (y ∘ E) = fun t => K'.val.toRingHom (w970900 c U w005195 Γ.T t) := funext fun t => (w559697 t).symm
    rw [h4] at h3
    exact w696035 K'.val.toRingHom.injective h3
  have w498175 : ∀ b, b ≤ G b := fun b =>
    le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have w626430 : ∀ b, G b ≤ G^[3] b := fun b => by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le w498175 2 _
  have hg3 : g ≤ G^[3] g := (w498175 g).trans (w626430 g)
  have h23 : 2 ≤ G^[3] g := by
    refine le_trans ?_ (w626430 g)
    exact le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (g + 2)) (hG.2 g))
  have w924030 : ∀ j, w854558 (G^[3] g) y (w722205 j) := by
    rintro (_ | i | x)
    · exact (w649717 (algebraMap S.k Ω) hD.2.1 y).mono hg3
    · exact (w385598 y (Sum.inl i)).mono h23
    · exact (w649717 (algebraMap S.E Ω) (Γ.w041821 x.1 x.2).1 y).mono hg3
  have w585670 : ∀ i j, S.w911943 (D i) P (σ j) = if i = j then 1 else 0 := fun i j => by
    rw [w863052 i]
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  refine ⟨Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g), inferInstance, k', K', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, c, none, w005195, K'.val.toRingHom, Φ, U, Γ.T,
    ⟨?_, ?_, ?_, ⟨a', ha'⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩, rfl, fun l => rfl, fun a => rfl,
    fun j => w240261 (w924030 j), ?_, ?_⟩
  ·
    exact w067298 k'.val c fun z => z.2
  ·
    have hcard : Fintype.card (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) = Γ.a + Γ.p * S.ω.g + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
    change Fintype.card _ + S.r + S.ω.g + 1 ≤ G^[3] g
    rw [hcard]
    have hc := Γ.card
    have w695476 := hD.2.2.2.2.2.1
    have hpg : Γ.p * S.ω.g ≤ g * g := Nat.mul_le_mul (by omega) w695476
    have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have w227713 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    have w688451 := hG.2 g
    have w386185 := w626430 g
    linarith
  ·
    intro a b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a b l
    let ρ' : Option (Fin (S.r + 1)) → Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) ⊕ Fin (S.r + 1) :=
      fun x => x.elim (Sum.inl none) Sum.inr
    have hq' : v992012 g (rename ρ' q) := hq.rename ρ'
    refine ⟨rename ρ' q, hq'.mono hg3, ?_⟩
    change _ = map f (S.ω.c a b l)
    rw [← hqp, aeval_rename]
    unfold w607049.w809924
    refine Eq.trans ?_ (w291260 (MvPolynomial.map f : MvPolynomial (Fin (S.r + 1)) S.k →+* MvPolynomial (Fin (S.r + 1)) k')
      (fun x : Option (Fin (S.r + 1)) => x.elim (MvPolynomial.C θ) X) q)
    refine congrArg (fun v => aeval v q) (funext fun x => ?_)
    rcases x with _ | i
    · change MvPolynomial.C (c none) = map f (MvPolynomial.C θ)
      rw [map_C]
      rfl
    · change X i = map f (X i)
      rw [map_X]
  ·
    refine AlgebraicIndependent.of_comp (K'.val : K' →+* Ω).toRatAlgHom ?_
    have h1 := Γ.basis.1.comp E E.injective
    convert h1 using 1
    funext x
    exact w559697 x
  ·
    intro j
    refine w696035 (φ := k'.val.toRingHom) k'.val.toRingHom.injective ?_
    rcases j with _ | i | x
    · exact (w649717 (algebraMap S.k Ω) hD.2.1 _).mono hg3
    · have h := (w385598 (fun j : U => k'.val.toRingHom (c j)) (w094317 i)).mono h23
      exact h
    · exact (w649717 (algebraMap S.E Ω) (Γ.w041821 x.1 x.2).1 _).mono hg3
  · exact w240261 ((Γ.size l).mono hg3)
  · obtain ⟨j, hj⟩ := w355875 i l
    refine w240261 ?_
    rw [show K'.val (Φ.D i (w005195 l)) = D j (ξ l) from hj]
    exact w904254 hG hT S hS' Γ D σ w585670 w575570 w442929 j l
  ·
    refine w067298 (K'.val : K' →+* Ω).toRatAlgHom _ fun z => ?_
    have hr : (Set.range fun i => (K'.val : K' →+* Ω).toRatAlgHom
        (Sum.elim (fun j => algebraMap k' K' (c j)) w005195 i)) = Set.range w722205 ∪ Set.range ξ := by
      rw [← Set.Sum.elim_range]
      congr 1
      funext i
      rcases i with i | i <;> rfl
    rw [hr, ← IntermediateField.adjoin_adjoin_left]
    exact z.2
  · rintro (_ | i | x)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨x.1, x.2, rfl⟩)

end w387988.w430892
