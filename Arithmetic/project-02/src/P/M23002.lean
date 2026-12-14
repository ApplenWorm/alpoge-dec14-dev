import P.M88034

noncomputable section
namespace w439130.v240138
open w563048.V Polynomial CategoryTheory AlgebraicGeometry w285463
open scoped Polynomial.Bivariate

namespace w533925
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem w867373 (M : w667230 L) {U : M.X.Opens} {A : Subring L} (h : M.w449565 U A) : ∃ e : Γ(M.X, U) ≃+* A,
    ∀ a, (e a).1 = M.ι (M.X.presheaf.germ U _ h.2.1 a) := by
  refine ⟨.ofBijective ((M.ι.comp (M.X.presheaf.germ U _ h.2.1).hom).codRestrict A fun a =>
    h.2.2.1.le ⟨_, ⟨_, a, rfl⟩, rfl⟩) ⟨fun a b e => germ_injective_of_isIntegral M.X _ h.2.1
      (M.ι.injective (congrArg Subtype.val e)), fun x => ?_⟩, fun _ => rfl⟩
  obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := h.2.2.1.ge x.2
  exact ⟨a, Subtype.ext e⟩

theorem w510790 {C : Subring L} {x y : L} (hx : x ∈ C) (hy : y ∈ C) {p : K[X][Y]}
    (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C) : aevalAeval x y p ∈ C := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  exact mul_mem (sum_mem fun j _ => by rw [Algebra.smul_def]; exact mul_mem (hp i j) (pow_mem hx j)) (pow_mem hy i)

variable {Q : Fin m → v921748 K L} {d : Derivation K L L} {k : ℕ} {A : v420879 Q d k} (S : v506607 A)

theorem w253155 [CharZero K] (h : v587466) {j : Fin A.n} (hj : j ∈ A.J) {b : Bool} {c : w289150 K L m}
    (hc : c ∈ (A.Δ j).w961102 b) : ∃ O ≤ S.U j b, S.X.w449565 O (c.ring (v449027 A.ρ j)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨e, g, z, u, -⟩ := (A.good j hj).w667821 b c hc
  have φ : c.φ ∈ (A.Δ j).ring (v449027 A.ρ j) b := e ▸ ((A.good j hj).mem b).2
  obtain ⟨O, le, hO⟩ := ((h L).2 S.X).1 _ _ ((S.w667821 j hj).2.1 b) (c.val c.h)
    (w510790 φ z fun i i' => w394308 (g.coeff i i').2) g.ne
  refine ⟨O, le, ?_⟩
  convert hO using 1
  refine le_antisymm (w199476.2 ⟨fun a ha => Subring.subset_closure (.inr (w394308 ha)), ?_⟩)
    (Subring.closure_le.2 (Set.insert_subset (w551681 (by simp))
      (w199476.2 ⟨fun a ha => w394308 ha, Set.range_subset_iff.2 u⟩)))
  rintro _ (rfl | rfl | rfl)
  exacts [Subring.subset_closure (.inr φ), Subring.subset_closure (.inr z), Subring.subset_closure (.inl rfl)]

theorem w575654 {O : S.X.X.Opens} {V : S.T.X.Opens} (le : O ≤ S.π ⁻¹ᵁ V) {y : S.X.X} (hy : y ∈ O)
    (h : genericPoint S.X.X ∈ O) (h' : genericPoint S.T.X ∈ V) (x : Γ(S.T.X, V)) :
    S.X.ι (S.X.X.presheaf.germ O _ h (S.π.appLE V O le x)) =
      algebraMap K L (S.T.ι (S.T.X.presheaf.germ V _ h' x)) := by
  rw [← v861911.w592527.w663342 (show S.π y ∈ V from le hy), ← S.compat,
    ← v861911.w592527.w663342 hy, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE,
    CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

def v714870 : S.X.X.IdealSheafData := ⨅ j, v979759 S.X.ι (Q j).1

theorem w634458 [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w457230) {j : Fin A.n} (hj : j ∈ A.J) {b : Bool}
    {c : w289150 K L m} (hc : c ∈ (A.Δ j).w961102 b) {O : S.X.X.Opens} (le : O ≤ S.π ⁻¹ᵁ S.V j)
    (hO : S.X.w449565 O (c.ring (v449027 A.ρ j))) : ∃ a : Γ(S.X.X, O), a ≠ 0 ∧
    S.X.ι (S.X.X.presheaf.germ O _ hO.2.1 a) = c.v294300 Q ∧ (v714870 S).ideal ⟨O, hO.1⟩ = Ideal.span {a} ∧
    ((Ideal.Quotient.mk (Ideal.span {a})).comp (S.π.appLE (S.V j) O le).hom).Etale := by
  obtain ⟨-, a, ha, n, w368920, mem⟩ := h K L m Q _ c ((A.good j hj).w667821 b c hc).2.1
  obtain ⟨e, he⟩ := w867373 S.X hO
  obtain ⟨e', w681963⟩ := w867373 S.T (S.w667821 j hj).1
  obtain ⟨a, rfl⟩ := e.surjective a
  have sp : Ideal.span {a} = (Ideal.span {e a}).map e.symm.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  refine ⟨a, fun z => n (by rw [z, map_zero]), (he a).symm.trans ha, Ideal.ext fun y => ?_, ?_⟩
  · rw [v714870, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf, Ideal.mem_span_singleton,
      ← map_dvd_iff e, ← Ideal.mem_span_singleton, mem, he]
    refine forall_congr' fun i => (w148108 hO.2.1).trans (imp_congr_left ⟨fun H z hz => ?_, fun H z => ?_⟩)
    · obtain ⟨z', e⟩ := e.surjective ⟨z, hz⟩
      exact (congrArg (Q i).1 ((congrArg Subtype.val e).symm.trans (he z'))).trans_le (H z')
    · exact (congrArg (Q i).1 (he z)).symm.trans_le (H _ (e z).2)
  · have := RingHom.Etale.respectsIso.1 _ (Ideal.quotientEquiv _ _ e.symm sp)
      (RingHom.Etale.respectsIso.2 _ e' (RingHom.etale_algebraMap.2 w368920))
    convert this using 1
    ext x
    have : e (S.π.appLE (S.V j) O le x) = algebraMap (v449027 A.ρ j) _ (e' x) := by
      apply Subtype.ext
      rw [w725641, he, w681963]
      exact w575654 S le hO.2.1 _ _ x
    change Ideal.Quotient.mk _ (S.π.appLE (S.V j) O le x) = Ideal.Quotient.mk _ (e.symm (algebraMap _ _ (e' x)))
    rw [← this, e.symm_apply_apply]

theorem w124570 {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) : S.U j b ≤ S.π ⁻¹ᵁ S.V j := by
  rw [(S.w667821 j hj).2.2]
  cases b
  exacts [le_sup_left, le_sup_right]

end w533925
open w533925

theorem w619930 (h : w389977) : w197833 := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _
  choose j hj b c hc O mem le hO using S.w189907
  choose a n ha sp w368920 using fun y =>
    w634458 S h.w837537 (hj y) (hc y) ((le y).trans (w124570 S (hj y) _)) (hO y)
  refine ⟨_, (v714870 S).subschemeι, fun y => S.X.X.presheaf.germ (O y) _ (hO y).2.1 (a y), inferInstance,
    v508129 _ _ fun y => ⟨⟨O y, (hO y).1⟩, ⟨_, (S.w667821 _ (hj y)).1.1⟩, _, mem y, sp y ▸ w368920 y⟩,
    fun y => ⟨⟨O y, (hO y).1⟩, (hO y).2.1, a y, mem y, ?_, fun w hw => ?_⟩, fun i hi β χ hχ y hy => ?_,
    fun y => v688444 _ _ (sp y) (mem y)⟩
  · rw [Scheme.IdealSheafData.ker_subschemeι, sp]
  · exact w261997 _ _ _ (sp y) (sp w) hw (mem w) (n y) (n w)
  · obtain ⟨O', le', w494166⟩ := w253155 S h.projective hi hχ
    obtain ⟨a', n', ha', w609610, -⟩ := w634458 S h.w837537 hi hχ (le'.trans (w124570 S hi _)) w494166
    obtain ⟨u, v, w⟩ := w261997 _ (hO y).2.1 w494166.2.1 (sp y) w609610 (mem y) ((w494166.2.2.2 y).2 hy) (n y) n'
    dsimp only
    rw [one_mul, ← ha', ← map_div₀]
    exact ⟨(_root_.map_ne_zero _).2 u, ⟨_, v, rfl⟩, ⟨_, w, map_inv₀ _ _⟩⟩

end w439130.v240138
