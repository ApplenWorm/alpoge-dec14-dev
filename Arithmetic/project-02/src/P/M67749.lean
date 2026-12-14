import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section w432382

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def w866950 (hb : v696127 L t) (a : Ω) : v752461 L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ {a},
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral⟩

theorem w447015 (hb : v696127 L t) (a : Ω) : a ∈ (w866950 hb a).1 :=
  IntermediateField.mem_adjoin_simple_self _ a

theorem w452377 (hb : v696127 L t) {a : Ω} {N : v752461 L t} (ha : a ∈ N.1) :
    (w866950 hb a).1 ≤ N.1 :=
  IntermediateField.adjoin_simple_le_iff.mpr ha

theorem w379246 (N : v752461 L t) : t ∈ N.1 :=
  N.1.algebraMap_mem (⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯)

theorem w444596 (N : v752461 L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem (algebraMap L L⟮t⟯ c)

theorem w456698 (hc : w325526) (hm : w476863 L t) (N : v752461 L t) :
    ∃ π : w267866 L t → w877358 L N.1, Function.Surjective π ∧
      (∀ b b', π b = π b' ↔ w267866.w694117 N b b') ∧ w030724 L N.1 ∧
      ∀ b (a : N.1), (a ∈ (π b).R ↔ b.1 a ≤ 1) := by
  obtain ⟨w539097, π, hs, w789555, w472461, -⟩ := hm.w683356 N
  refine ⟨π, hs, w789555, w539097, fun b a => ?_⟩
  rw [hc.w130204 L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [w877358.v494659]
  · rw [w877358.w428718 (π b) ha]
    have hu := (hm.w405995 N b).1
    have h := w472461 b a
    have e1 : (0 : ℤ) ≤ (π b).v121985 a ↔ 0 ≤ w553964 (b.1 a) := by
      rw [h, mul_nonneg_iff_of_pos_right hu]
      exact Int.cast_nonneg_iff.symm
    rw [e1, w553964, neg_nonneg, Real.log_nonpos_iff (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one

def w272680 (V : ValuationSubring Ω) (N : v752461 L t) (b : w267866 L t) : Prop :=
  ∀ a ∈ N.1, (b.1 a ≤ 1 ↔ a ∈ V)

theorem w801040 (hb : v696127 L t) (hc : w325526) (hm : w476863 L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (w713276 : V ≠ ⊤)
    (N : v752461 L t) : ∃ b, w272680 V N b := by
  obtain ⟨π, hs, -, w539097, hr⟩ := w456698 hc hm N
  have := w539097
  let R : ValuationSubring N.1 := V.comap (algebraMap N.1 Ω)
  have w042702 : ∀ c : L, algebraMap L N.1 c ∈ R := fun c =>
    ValuationSubring.mem_comap.mpr (hV c)
  have w032191 : R ≠ ⊤ := by
    intro h
    apply w713276
    have hF : ∀ a : N.1, algebraMap N.1 Ω a ∈ V := fun a => by
      have : a ∈ R := by rw [h]; exact ValuationSubring.mem_top a
      exact ValuationSubring.mem_comap.mp this
    let _ : Algebra N.1 V := ((algebraMap N.1 Ω).codRestrict V hF).toAlgebra
    have : IsScalarTower N.1 V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := hb.alg
    have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
    rw [eq_top_iff]
    intro e _
    have hi : IsIntegral N.1 e := (Algebra.IsAlgebraic.isAlgebraic e).isIntegral
    have hi' : IsIntegral V e := hi.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
    rw [← hy]
    exact y.2
  obtain ⟨b, hb'⟩ := hs ⟨R, w042702, w032191⟩
  refine ⟨b, fun a ha => ?_⟩
  rw [← hr b ⟨a, ha⟩, hb']
  exact ValuationSubring.mem_comap

theorem w167016 (hc : w325526) (hm : w476863 L t) {V : ValuationSubring Ω}
    {N : v752461 L t} {b b' : w267866 L t} (h : w272680 V N b) (h' : w272680 V N b') :
    ∀ a ∈ N.1, b.1 a = b'.1 a := by
  obtain ⟨π, -, w789555, w539097, hr⟩ := w456698 hc hm N
  have := w539097
  have e : π b = π b' := by
    apply w877358.w906786
    ext x
    rw [hr b x, hr b' x, h x x.2, h' x x.2]
  exact (w789555 b b').1 e

theorem w991831 (hb : v696127 L t) (hc : w325526) (hm : w476863 L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (w713276 : V ≠ ⊤) :
    ∃ v : Valuation Ω ℝ≥0, ∀ (N : v752461 L t) (b : w267866 L t), w272680 V N b →
      ∀ a ∈ N.1, v a = b.1 a := by
  have good := w801040 hb hc hm V hV w713276
  choose bN w369194 using good
  let f : Ω → ℝ≥0 := fun a => (bN (w866950 hb a)).1 a
  have key : ∀ (N : v752461 L t) (b : w267866 L t), w272680 V N b → ∀ a ∈ N.1, f a = b.1 a := by
    intro N b h a ha
    exact w167016 hc hm (w369194 (w866950 hb a))
      (fun x hx => h x (w452377 hb ha hx)) a (w447015 hb a)
  have two : ∀ a a' : Ω, ∃ N : v752461 L t, a ∈ N.1 ∧ a' ∈ N.1 := by
    intro a a'
    obtain ⟨N', hle, hs, -⟩ := hm.level (w866950 hb a) {a'}
    exact ⟨N', hle (w447015 hb a), hs a' (Finset.mem_singleton_self a')⟩
  refine ⟨{
      toFun := f
      map_zero' := ?_
      map_one' := ?_
      map_mul' := ?_
      map_add_le_max' := ?_ }, ?_⟩
  · rw [key _ _ (w369194 (w866950 hb 0)) 0 (w447015 hb 0)]
    exact map_zero _
  · rw [key _ _ (w369194 (w866950 hb 1)) 1 (w447015 hb 1)]
    exact map_one _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := w369194 N
    rw [key N _ hG _ (N.1.mul_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact map_mul _ _ _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := w369194 N
    rw [key N _ hG _ (N.1.add_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact Valuation.map_add _ _ _
  · exact key

end w432382

theorem w871395 : w834900 := by
  rintro ⟨hc, hA⟩ L Ω _ _ _ t hb V hV
  have hm := hA.mean L Ω t hb
  by_cases w713276 : V = ⊤
  · obtain ⟨π, hs, -, w539097, -⟩ := w456698 hc hm (w866950 hb t)
    have := w539097
    have := hc.w807625 L (w866950 hb t).1
    obtain ⟨P⟩ := (inferInstance : Nonempty (w877358 L (w866950 hb t).1))
    obtain ⟨b, -⟩ := hs P
    exact ⟨b, fun a _ => w713276 ▸ ValuationSubring.mem_top a⟩
  obtain ⟨v, w573381⟩ := w991831 hb hc hm V hV w713276
  have good := w801040 hb hc hm V hV w713276
  obtain ⟨b₀, h₀⟩ := good (w866950 hb t)
  have e₀ := w573381 _ _ h₀
  refine ⟨⟨v, fun c hc0 => ?_, ?_⟩, fun a ha => ?_⟩
  · rw [e₀ _ (w444596 _ c)]
    exact b₀.2.1 c hc0
  · rcases b₀.2.2 with h | ⟨c, h⟩
    · left
      rw [e₀ _ (w379246 _)]
      exact h
    · right
      refine ⟨c, ?_⟩
      rw [e₀ _ (IntermediateField.sub_mem _ (w379246 _) (w444596 _ c))]
      exact h
  · obtain ⟨b, hG⟩ := good (w866950 hb a)
    have e := w573381 _ _ hG a (w447015 hb a)
    exact (hG a (w447015 hb a)).1 (e ▸ ha)

end w439130.w893729.w657597
