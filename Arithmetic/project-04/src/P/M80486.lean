import P.M32608
import P.M51070
import P.M03370
set_option autoImplicit false

namespace w803620.w013702.v155653
open IntermediateField Set w740347.w196953.J w955610 Submodule Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037 v511422)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
theorem w510753 {K : Type} [Field K] [Algebra w687479 K] (h : v021549 w687479 K) : w682062 w687479 K :=
  { charZero_of_injective_algebraMap (algebraMap w687479 K).injective with
    fg := h
    reg := fun _ p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
noncomputable def w156232 {K : Type} [Field K] (V : ValuationSubring K) : V →+* w452652 V := IsLocalRing.residue V
theorem v385814 {K : Type} [Field K] {V : ValuationSubring K} {a : K} (h : a ∈ V) : w583508 (w156232 V) a (w398963 V a) := ⟨h, (dif_pos h : w398963 V a = w156232 V ⟨a, h⟩).symm⟩
theorem v073874 {K : Type} [Field K] {V : ValuationSubring K} {a : K} {b : w452652 V} (h : w583508 (w156232 V) a b) : w398963 V a = b := (v385814 h.1).2.symm.trans h.2

theorem w018907 {W : w696482 w687479} (red : v035323 W) {S σ : Type} [Field S] [Algebra w687479 S] [w682062 w687479 S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation w687479 S S}
    (f : w387038 w Δ) {A : S} {r : ℕ} {G H N : Submodule w687479 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (w113447 : w740347.w821864.w767388 W w 1 G {r + 1} (fun _ => H) U)
    (a : A * ∏ j, h j ∈ G) (b : A ^ (r + 1) * (∏ j, h j) ^ r * w707046 Δ h ∈ H) : A * w707046 Δ h ∈ N := by
  by_cases z : w707046 Δ h = 0
  · rw [z, mul_zero]
    exact zero_mem N
  have : w682062 w687479 w687479 := w510753 (fg_top_iff.2 inferInstance)
  have : w727035.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
  obtain ⟨w456038, -, w475049, w303567⟩ := w740347.w821864.w537204 W red w687479 S
  have e1 : ∀ᶠ p in w727035, p.Prime ∧ r + 1 ≤ p := Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left (eventually_ge_atTop _))
  obtain ⟨p, ⟨⟨pp, l⟩, ⟨o⟩, _, _⟩, ⟨w087246, w105579⟩, ⟨w358612, w862949⟩, m1, w066881, w894543⟩ := ((e1.and w456038).and (((w475049 {A * w707046 Δ h} (finite_singleton _)).and
    (w303567 _ N (fg_span_singleton (A * w707046 Δ h)) fN).1).and ((((w740347.w821864.w595857 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (v208596 f).1, (v208596 f).2⟩).and w113447).and
      ((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (w707046 Δ h)⁻¹)))))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨D, fr, d⟩ := w358612
  obtain ⟨C, c⟩ := w740347.w196953.w023119 _ _ _ σ _ D pp fr
  have J : w583508 (w156232 _) (w707046 Δ h) (v511422 D (w398963 (W S (j + (r + 1))) ∘ h)) := w583508.det fun a b => (v385814 (d a _ (w066881 b)).1).imp fun _ q => q.trans (d a _ (w066881 b)).2.symm
  have T : w583508 (w156232 _) (∏ i, h i) (∏ i, (w398963 (W S (j + (r + 1))) ∘ h) i) := w583508.v227210 fun i => v385814 (w066881 i)
  have w585370 := J.mul (v385814 w894543)
  rw [mul_inv_cancel₀ z] at w585370
  obtain ⟨C', c', e⟩ := w740347.w196953.w683317 _ _ _ σ _ D pp fr C _ c (left_ne_zero_of_mul_eq_one (w585370.2.symm.trans (map_one _)))
  have w221899 : ∀ (X : Submodule w687479 S) a b, a ∈ X → w583508 (w156232 _) a b → b ∈ w199037 (W w687479 (j + (r + 1))) (W S (j + (r + 1))) X := fun X a b m q =>
    subset_span ⟨a, m, v073874 q⟩
  have x := w862949 C c j _ (Finset.mem_singleton_self _) (by rw [one_mul]) _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (w221899 _ _ _ a ((v385814 m1).mul T)) j)
    (w221899 _ _ _ b ((((v385814 m1).pow (r + 1)).mul (T.pow r)).mul J)))
  have y : C' ((∏ i, (w398963 (W S (j + (r + 1))) ∘ h) i) ^ (j + r)) = 1 := (congrArg C' (Finset.prod_pow _ _ _).symm).trans
    ((c'.mon fun _ => ⟨j + r, (j + r).lt_succ_self⟩).trans (ite_eq_left fun _ => rfl))
  rw [show ∀ a T J : w452652 (W S (j + (r + 1))), (a * T) ^ j * (a ^ (r + 1) * T ^ r * J) = a ^ (j + (r + 1)) * T ^ (j + r) * J from fun _ _ _ => by ring,
    e, c'.lin, y, mul_one, ← v073874 ((v385814 m1).mul J)] at x
  exact w105579.2.2 (w087246.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem w254406 (w102785 : w866873) (w840570 : w931621) (lim : w719631) (res : w411425) {L S σ : Type} [Field L] [Field S] [Algebra w687479 L] [Algebra w687479 S] [Fintype σ] [DecidableEq σ]
    {O : ValuationSubring L} {φ : O →+* S} (w592866 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : w687479, w583508 φ (algebraMap w687479 L c) (algebraMap w687479 S c))
    (i : σ) : w850436 w687479 φ i := by
  intro u E w Δ f w269440 un hw f' g η A h r hg hη
  obtain ⟨W, red⟩ := w740347.w821864.v144078 (k := w687479)
  have := w510753 f.fg
  have := w510753 f'.fg
  obtain ⟨M, w524152, w113447, -, l⟩ := lim W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, w736026, -⟩ := w102785 w687479 L f.fg σ O u i w269440
  have w232236 : ∀ a b, a * b ∈ O → ∀ b' ∈ span w687479 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have w958869 : ∀ m ∈ M, u i * m ∈ O := fun m q => v798554 w840570 f d w269440 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [pow_one, map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1, w395834 ⟨u, w736026, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      ((one_mul _).trans (pow_zero _)).symm⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := w373349 cs w524152 w958869
  obtain ⟨m, q, e⟩ := (hN _).1 (w018907 (A := A) (h := h) (U := v825352 φ ((u i * ·) '' M)) red f' fN (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, w958869 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (res W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) S O i φ w M w269440 un w592866 lo cs hw w524152
      (fun b q => one_mul b ▸ w232236 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (w232236 _ _ hη.1 a p) (w958869 a' p')) w113447) (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  refine ⟨m, e, fun U w116464 a β w564077 x y => l U w116464 a β w564077 (.inr ⟨w395834 ?_ w116464.2, w395834 y w116464.2⟩) m q⟩
  rwa [one_mul, pow_one]

end w803620.w013702.v155653

theorem w803620.w013702.w709969 : w803620.w006954 := by
  intro w676138 w102785 _ w840570 rel log lim res Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s y' D Δ fg _ w269440 w592866 lo cs hs hy f f' M x x' ρ a w c h
  exact w803620.w013702.v155653.w938564 w676138 w102785 w840570 rel log (w803620.w013702.v155653.w254406 w102785 w840570 lim res w592866 lo cs _) fg w269440 w592866 lo cs hs hy f f'
    (fun U => pow_ne_zero a (one_pos.trans_le (le_max_left _ _)).ne') h
