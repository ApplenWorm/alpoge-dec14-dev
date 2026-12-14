import P.M55354
import P.M70575
import P.M71183
import P.M95360

set_option autoImplicit false
noncomputable section
namespace w258468.w440191
open MvPolynomial IntermediateField Set Module w803620
open w740347.w196953.J (w707046)
open w848704 (w687479)
section
variable {k F L K σ ι : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K]
omit [Field k] [Field F] [Algebra F L] [Algebra k K] in
theorem v759039 (φ : K →+* L) (O : ValuationSubring L) {a b : K} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)
theorem w661860 [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (f : w387038 z D) (cm : ∀ a x, D' a (φ x) = φ (D a x)) (x : ι → K) (c : ℤ) {m : ℕ} {g : K}
    (h : ∀ O, w927134 k O → w588642 D O m g (ht x O ^ c)) (O : ValuationSubring L) (w726233 : w927134 F O) : w588642 D' O m (φ g) (ht (φ ∘ x) O ^ c) := by
  have := w726233.1
  rcases w657534.w433116 φ O with t | t
  · refine ⟨φ ∘ z, fun _ => t _, ?_⟩
    rw [w657534.w874362 φ cm, show w707046 D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, mul_one,
      show ht (φ ∘ x) O = 1 from le_antisymm (w161048 le_rfl fun i => (O.valuation_le_one_iff _).2 (t _)) (w017923 _ _), one_zpow]
    exact (O.valuation_le_one_iff _).2 (t g)
  obtain ⟨u, p, q⟩ := h (O.comap φ) ⟨t, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ w726233.2 c'⟩
  obtain ⟨β, b, -, e⟩ := w549013 x (O.comap φ)
  have e' : O.valuation (φ β) = ht (φ ∘ x) O := by
    refine le_antisymm ?_ (w161048 ?_ fun i => v759039 φ O ((w647261 x _ i).trans e.ge))
    · rcases b with rfl | ⟨i, rfl⟩
      · rw [map_one, map_one]; exact w017923 _ _
      · exact w647261 (φ ∘ x) O i
    · simpa only [map_one] using v759039 φ O (a := 1) (b := β) (by rw [map_one, e]; exact w017923 _ _)
  rw [← e, ← map_zpow₀, ← map_pow, ← map_mul] at q
  refine ⟨φ ∘ u, p, ?_⟩
  rw [w657534.w874362 φ cm, ← e']
  simpa only [map_mul, map_zpow₀, map_pow] using v759039 φ O q
variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L)
theorem w000942 (U : Submodule k K) (h : U.FG) : finrank F (Submodule.span F (j '' U)) ≤ finrank k U := by
  haveI : Module.Finite k U := Module.Finite.iff_fg.2 h
  obtain ⟨B⟩ : Nonempty (Basis (Fin (finrank k U)) k U) := ⟨finBasis k U⟩
  have le : Submodule.span F (j '' U) ≤ Submodule.span F (range fun i => j (B i)) := Submodule.span_le.2 (by
    rintro _ ⟨g, m, rfl⟩
    have := congrArg (fun a : U => j a) (B.sum_repr ⟨g, m⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  haveI := FiniteDimensional.span_of_finite F (finite_range fun i => j (B i))
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
theorem w193338 (h : adjoin F (range j) = ⊤) {z : ι → K} (e : adjoin k (range z) = ⊤) : adjoin F (range (j ∘ z)) = ⊤ :=
  top_le_iff.1 (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun _ =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩))) trivial)))
end
theorem w244963 (w676138 : w803620.w846000) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) : w258468.w220427 := by
  rintro w511860 ⟨c, cc, h⟩
  refine ⟨c, cc, fun s k _ _ w733864 K _ _ ge n hn z D l u n0 f top ⟨P, P0, w544874, w495851⟩ ⟨w702372, u0, w884060, w907786⟩ _ => ?_⟩
  have := w684624 w687479 k
  have : Countable w687479 := w743976.w804376 ℚ w687479
  have : Countable k := by
    obtain ⟨T, hT⟩ := id w733864
    have := w743976.w455873 (F := w687479) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := w687479) (E := k)).surjective.countable
  obtain ⟨e⟩ := w743976.v602423 k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K f.fg ℂ
  have top' := w193338 j fr.1 top
  obtain ⟨D', f', -⟩ := (w676138 ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (w013702.v042171 fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => w661860 (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (w013702.v387518 j f.tb f.dual f'.dual) z a
  refine h s L (w401430.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans w544874, ?_⟩ ⟨w702372, (map_ne_zero j).2 u0, fun O d => ?_, fun b w277002 => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [w495851, map_zero])
  · exact (up (-1) l u (fun O d => (w884060 O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [w790521 k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (w000942 j _ (w761743 k K f.fg (Fin n) _ D f _).1).trans (w907786 b w277002)
  · obtain ⟨g, w586492, hg⟩ := w511860 k K f.fg (Fin n) _ D f w733864 l w702372 ((Submodule.ne_bot_iff _).2 ⟨u, w106561.2 fun O d => (w884060 O d).mono (inv_le_one_of_one_le₀ (w017923 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 w586492, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (w942054 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end w258468.w440191
