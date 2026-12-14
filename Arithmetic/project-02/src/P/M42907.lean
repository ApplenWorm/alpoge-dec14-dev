module
public import P.M93004
public import P.M44924
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open MvPolynomial Module w351061 w439130.V w439130.V.w618655

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def v080867 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def w174005 (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := v080867 W (T₀.equivFin.symm s)

private theorem w590730 (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    v812463 W (w037091 T₀ s) = w174005 W T₀ s :=
  Subtype.ext (by simp [v812463, w335607, w037091, w174005, v080867, v958394, h0 (T₀.equivFin.symm s)])

private theorem w631704 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (w174005 W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem w040581 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (v080867 W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (v080867 W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact z.2
  obtain ⟨z', hz', w808970⟩ := hz
  exact (Subtype.ext w808970 : z' = z) ▸ hz'

private theorem w996380 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) (i : ι) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (w174005 W T₀))) (v080867 W i) := by
  have w105903 := hind.comp _ T₀.equivFin.symm.injective
  have hC : IsAlgebraic (Algebra.adjoin ℚ (Set.range ((fun t : T₀ => W t) ∘ T₀.equivFin.symm))) (W i) := by
    rw [EquivLike.range_comp]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (halg i)
  have w929843 : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) =>
      o.elim (W i) ((fun t : T₀ => W t) ∘ T₀.equivFin.symm) := by
    rw [w105903.option_iff_transcendental]
    exact fun h => h hC
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) => o.elim (v080867 W i) (w174005 W T₀) := by
    intro h
    refine w929843 ?_
    have h' := h.map' (f := (gen W).val) Subtype.val_injective
    convert h' using 1
    funext o
    cases o <;> rfl
  rw [(w631704 W T₀ hind).option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem w463254 (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    IsTranscendenceBasis ℚ (w174005 W T₀) := by
  refine (w631704 W T₀ hind).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set K := IntermediateField.adjoin ℚ (Set.range (w174005 W T₀))
  have hgen : IntermediateField.adjoin K (Set.range (v080867 W)) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : IntermediateField.adjoin ℚ (Set.range (v080867 W)) ≤
        (IntermediateField.adjoin K (Set.range (v080867 W))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ hx
    rw [w040581] at hle
    exact hle (show z ∈ (⊤ : IntermediateField ℚ (gen W)) from trivial)
  have hA := IntermediateField.isAlgebraic_adjoin (K := K) (S := Set.range (v080867 W)) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (w996380 W T₀ hind halg i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField K (gen W)).val⟩

theorem w326537 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    ∃ w107538 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)),
      w798481.w360299 (w258928 W w107538) (w037091 T₀) := by
  classical
  obtain ⟨b, hb⟩ := w671996.w996701 (E := ℚ) (C := gen W) (K := gen W)
    (w463254 W T₀ hind halg)
  refine ⟨b, fun i j => ?_⟩
  refine (congrArg (b j) (w590730 W T₀ (fun t => hind.ne_zero t) i)).trans ((hb j i).trans ?_)
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁.symm h₂ | exact absurd h₂.symm h₁

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : w854558 g y 1 := by
  have hL := w951798 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : v992012 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (w951798 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem w921950 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem w240544 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (w575453 : m ≤ g) (i : ι)
    (h : w854558 m (fun t : T₀ => W t) (W i)) : w854558 g (w174005 W T₀) (v080867 W i) := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => w152520 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (w951798 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 w575453
      ((w951798 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 w954584 _)
  · apply Subtype.val_injective
    rw [aeval_rename, w921950]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [w174005, v080867]

private theorem w592000 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (w575453 : m ≤ g) (hg : 2 ≤ g)
    (w240261 : ∀ i, w854558 m (fun t : T₀ => W t) (W i)) (b : Fin (Fintype.card ι + 1)) :
    w854558 g (w174005 W T₀) (v812463 W b) := by
  induction b using Fin.cases with
  | zero =>
    have h1 : v812463 W 0 = 1 := Subtype.ext (by simp [v812463, w335607])
    rw [h1]
    exact w354289 _ hg
  | succ b =>
    by_cases hi : W ((Fintype.equivFin ι).symm b) = 0
    · have h1 : v812463 W b.succ = 1 := Subtype.ext (by simp [v812463, w335607, v958394, hi])
      rw [h1]
      exact w354289 _ hg
    · have h1 : v812463 W b.succ = v080867 W ((Fintype.equivFin ι).symm b) :=
        Subtype.ext (by simp [v812463, w335607, v958394, hi, v080867])
      rw [h1]
      exact w240544 W T₀ w575453 _ (w240261 _)

theorem w477733 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G) (W : ι → C) (T₀ : Finset ι)
    (w107538 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W))) (m : ℕ) (hm : Fintype.card ι + 2 ≤ m)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) (w240261 : ∀ i, w854558 m (fun t : T₀ => W t) (W i)) :
    w260337 (G m) (w258928 W w107538) (w037091 T₀) := by
  have hx : (w258928 W w107538).x ∘ w037091 T₀ = w174005 W T₀ :=
    funext (w590730 W T₀ fun t => hind.ne_zero t)
  have w763151 : m ≤ G m := (Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 m))
  refine ⟨show Fintype.card ι + 1 ≤ G m by omega, hx ▸ w631704 W T₀ hind,
    fun b => hx ▸ w592000 W T₀ w763151 (by omega) w240261 b, fun _ => ?_⟩
  show v992012 (G m) (1 : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ)
  simpa using (w951798 (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) (G m) (G m) 0 0).2.2.2.1 1
    (by simpa using Nat.one_le_two_pow)

end w387988.w430892.w870462
