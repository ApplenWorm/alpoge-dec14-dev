import P.M18206
import P.M80486
set_option autoImplicit false

namespace w803620.w400944
open IntermediateField Set w740347.w196953.J w955610 Submodule Filter w803620.w013702.v155653
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037 v511422)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)

theorem w129134 {W : w696482 w687479} (red : v035323 W) {S σ : Type} [Field S] [Algebra w687479 S] [w682062 w687479 S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation w687479 S S}
    (f : w387038 w Δ) {A : S} {n r : ℕ} {G H N : Submodule w687479 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (w113447 : w740347.w821864.w767388 W w n G {r} (fun _ => H) U)
    (z : w707046 Δ h ≠ 0) (n0 : 0 < n) (w057762 : r % n = 1 % n) {P : MvPolynomial σ w687479} {γ : σ →₀ ℕ} (hγ : γ ∈ P.support) (a : (A * ∏ j, h j) ^ n ∈ G)
    (b : (A * ∏ j, h j) ^ r * MvPolynomial.aeval h P / (∏ i, h i ^ (γ i + 1)) * w707046 Δ h ∈ H) : A * w707046 Δ h ∈ N := by
  have h0 : ∀ i, h i ≠ 0 := fun i e => z (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _))
  obtain ⟨c, c1, b⟩ : ∃ c : (σ →₀ ℕ) → w687479, c γ = 1 ∧ (A * ∏ j, h j) ^ r * (∑ α ∈ P.support, algebraMap w687479 S (c α) * ∏ i, h i ^ α i) *
      (∏ i, (h i)⁻¹ ^ (γ i + 1)) * w707046 Δ h ∈ H := by
    refine ⟨fun α => (P.coeff γ)⁻¹ * P.coeff α, inv_mul_cancel₀ (MvPolynomial.mem_support_iff.1 hγ), ?_⟩
    convert H.smul_mem (P.coeff γ)⁻¹ b using 1
    simp only [map_mul, mul_assoc (algebraMap w687479 S _), ← Finset.mul_sum, inv_pow, Finset.prod_inv_distrib]
    rw [Algebra.smul_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    ring
  have : w682062 w687479 w687479 := w510753 (fg_top_iff.2 inferInstance)
  obtain ⟨w456038, -, w475049, w303567⟩ := w740347.w821864.w537204 W red w687479 S
  have e0 : ∃ᶠ p in w727035, p.Prime ∧ p ≡ 1 [MOD n] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one n0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in w727035, r ≤ p ∧ P.totalDegree < p := mem_inf_of_left ((eventually_ge_atTop _).and (eventually_gt_atTop _))
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨l, l'⟩, ⟨o⟩, _, _⟩, ⟨w087246, w105579⟩, ⟨w358612, w862949⟩, ⟨m1, w066881, w894543⟩, w258653, w743280⟩ := (e0.and_eventually ((e1.and w456038).and (((w475049 {A * w707046 Δ h} (finite_singleton _)).and
    (w303567 _ N (fg_span_singleton (A * w707046 Δ h)) fN).1).and ((((w740347.w821864.w595857 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (v208596 f).1, (v208596 f).2⟩).and w113447).and
      (((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (w707046 Δ h)⁻¹))).and
        ((eventually_all.2 fun j => red.mem S (h j)⁻¹).and ((eventually_all_finset P.support).2 fun α _ => red.mem S (algebraMap w687479 S (c α))))))))).exists
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l).1 (Nat.ModEq.trans w057762 p1.symm)
  replace hj : p = n * j + r := by omega
  obtain ⟨D, fr, d⟩ := w358612
  obtain ⟨C, cc⟩ := w740347.w196953.w023119 _ _ _ σ _ D pp fr
  have J : w583508 (w156232 _) (w707046 Δ h) (v511422 D (w398963 (W S p) ∘ h)) := w583508.det fun a b => (v385814 (d a _ (w066881 b)).1).imp fun _ q => q.trans (d a _ (w066881 b)).2.symm
  have T : w583508 (w156232 _) (∏ i, h i) (∏ i, (w398963 (W S p) ∘ h) i) := w583508.v227210 fun i => v385814 (w066881 i)
  have I : w583508 (w156232 _) (∏ i, (h i)⁻¹ ^ (γ i + 1)) (∏ i, w398963 (W S p) (h i)⁻¹ ^ (γ i + 1)) := w583508.v227210 fun i => (v385814 (w258653 i)).pow _
  have Y : w583508 (w156232 (W S p)) (∑ α ∈ P.support, algebraMap w687479 S (c α) * ∏ i, h i ^ α i)
      (∑ α ∈ P.support, algebraMap (w452652 (W w687479 p)) _ (w398963 (W w687479 p) (c α)) * ∏ i, (w398963 (W S p) ∘ h) i ^ α i) := by
    rw [← Finset.sum_attach, ← Finset.sum_attach P.support]
    exact Finset.sum_hom_rel (r := w583508 (w156232 (W S p))) ⟨zero_mem _, map_zero _⟩ fun α _ _ => w583508.add
      (w583508.mul ((v385814 (w743280 _ α.2)).imp fun _ q => q.trans (o.w221899.2 _).symm) (w583508.v227210 fun i => (v385814 (w066881 i)).pow _))
  have w585370 := J.mul (v385814 w894543)
  rw [mul_inv_cancel₀ z] at w585370
  obtain ⟨C', c', e⟩ := w740347.w196953.w683317 _ _ _ σ _ D pp fr C _ cc (left_ne_zero_of_mul_eq_one (w585370.2.symm.trans (map_one _)))
  have w221899 : ∀ (X : Submodule w687479 S) a b, a ∈ X → w583508 (w156232 _) a b → b ∈ w199037 (W w687479 p) (W S p) X := fun X a b m q => subset_span ⟨a, m, v073874 q⟩
  have x := w862949 C cc j _ (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (w221899 _ _ _ a (((v385814 m1).mul T).pow n)) j)
    (w221899 _ _ _ b ((((((v385814 m1).mul T).pow r).mul Y).mul I).mul J)))
  have := Fact.mk pp
  have y := mono (k := w452652 (W w687479 p)) (fun c => surjective_frobenius _ p c) c'.lin c'.mon pp.pos (u' := fun i => w398963 (W S p) (h i)⁻¹) (fun i => by
      have := (v385814 (w066881 i)).mul (v385814 (w258653 i))
      rw [mul_inv_cancel₀ (h0 i)] at this
      exact this.2.symm.trans (map_one _)) (fun α => w398963 (W w687479 p) (c α)) hγ ((congrArg _ c1).trans (v073874 w583508.v122109))
    fun α hα i => ((MvPolynomial.monomial_le_degreeOf i hα).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans_lt l'
  rw [show ∀ a T Y I J : w452652 (W S p), ((a * T) ^ n) ^ j * ((a * T) ^ r * Y * I * J) = a ^ (n * j + r) * (T ^ (n * j + r) * Y * I) * J from fun _ _ _ _ _ => by ring,
    ← hj, e, c'.lin, y, mul_one, ← v073874 ((v385814 m1).mul J)] at x
  exact w105579.2.2 (w087246.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem w035321 {S σ σ' : Type} [Field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {p : ℕ} {u : σ → S} {C : S →+ S}
    (c : w033648 p u C) : w033648 p (u ∘ ε) C := ⟨fun g => w553629 ε (c.gen g), c.lin, w011656 ε c.mon⟩
theorem w596916 {W : w696482 w687479} {S σ σ' : Type} [Field S] [Algebra w687479 S] [w682062 w687479 S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {w : σ → S}
    {n : ℕ} {G : Submodule w687479 S} {I : Finset ℕ} {H : ℕ → Submodule w687479 S} {U : Set S} (w113447 : w740347.w821864.w767388 W (w ∘ ε) n G I H U) : w740347.w821864.w767388 W w n G I H U := by
  refine Eventually.mono w113447 ?_
  intro p h _ C c
  exact h C (w035321 (u := w398963 (W S p) ∘ w) ε c)

theorem w217030 (w102785 : w803620.w866873) (w840570 : w803620.w931621) (lim : w803620.w719631) (hres : w803620.w411425) : w450011 := by
  intro L S σ σ' _ _ _ _ _ _ _ _ O φ i ε u E w Δ w592866 lo cs f w269440 un hw f' v P A n r g η z n0 w057762 γ hγ hg hη
  obtain ⟨W, red⟩ := w740347.w821864.v144078 (k := w687479)
  have := w510753 f.fg
  have := w510753 f'.fg
  obtain ⟨M, w524152, w113447, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, w736026, -⟩ := w102785 w687479 L f.fg σ O u i w269440
  have w232236 : ∀ a b, a * b ∈ O → ∀ b' ∈ span w687479 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have w958869 : ∀ m ∈ M, u i * m ∈ O := fun m q => v798554 w840570 f d w269440 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', w395834 ⟨u, w736026, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := w373349 cs w524152 w958869
  have w726247 := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M w269440 un w592866 lo cs hw w524152
      (fun b q => one_mul b ▸ w232236 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (w232236 _ _ hη.1 a p) (w958869 a' p')) w113447
  obtain ⟨m, q, e⟩ := (hN _).1 (w129134 (A := A) (h := v) (U := v825352 φ ((u i * ·) '' M)) (G := span w687479 (v825352 φ (span w687479 {g} : Submodule w687479 L)))
    (H := span w687479 (v825352 φ ((u i * ·) '' (span w687479 {η} : Submodule w687479 L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, w958869 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (w596916 ε w726247) z n0 w057762 hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  exact ⟨m, e, fun U w116464 a β w564077 x y => l U w116464 a β w564077 (.inr ⟨w395834 x w116464.2, w395834 y w116464.2⟩) m q⟩

theorem v034202 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w840570 : w803620.w931621) (rel : w803620.w243048) (log : w803620.w938007) (lim : w803620.w719631) (hres : w803620.w411425) : w803620.w600981 :=
  w757643 w676138 w840570 rel log (w217030 w102785 w840570 lim hres)
end w803620.w400944
