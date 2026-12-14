import P.M51359

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix MvPolynomial w056784
open w299695 (w524132 E w981314 w042895 Le v791119 w938564 w633640 w848451 w579519)
open w810138.w250134 (w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] w228282.co w299695.E
variable (w113447 : w697402) (w586492 : F.w579015) (p1 : w250134.w047994) {j M M' R v : ℕ} (w595790 : w299695.w524132 R) (hM : 0 < M') (w841755 : w521616 g r M' (w102747 g M'))
  (eq : w703694 g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → w247873 (g * j) (r * j) M' → w247873 g r M'}
  (hπ : ∀ p : Fin j → w300491 (g + r), (∀ i, p i ∈ w982834 g r) →
    w283160 j p ∈ w982834 (g * j) (r * j) ∧ ∀ k, co M' (w283160 j p) k = ∏ i, co M' (p i) (π i k))
  {ι : w247873 g r M → w247873 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : w247873 g r M} {I : Fin v → w247873 g r M}
include hπ in
theorem w716898 {p : Fin j → w300491 (g + r)} {c : w247873 g r M'} (hp : ∀ i, p i ∈ w982834 g r ∧ co M' (p i) c ≠ 0) :
    co M' (w283160 j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.v343061 (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem w162145 (p1 : w250134.w047994) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : w418758 f Z (2 ^ Z)) : w720778 Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include w113447 w586492 p1 w595790 hM w841755 eq c0 hπ hι
theorem elim {δ R₀ : ℕ} {V : Set (w300491 (g + r))} {W : Set (w300491 (g * j + r * j))} (w246706 : w981314 (w982834 g r) (co M) Set.univ δ V)
    (w333408 : w981314 (w982834 (g * j) (r * j)) (co M') Set.univ δ W) (w747348 : δ + 1 ≤ R₀) (w583709 : (δ + 1) ^ Fintype.card (w247873 g r M) ≤ R₀)
    (w462446 : (δ + 1) ^ Fintype.card (w247873 (g * j) (r * j) M') ≤ R₀) (c1 : R₀ * R₀ + R₀ * R₀ + j * v ≤ R)
    (c2 : j * Fintype.card (w247873 g r M') + 1 ≤ R) (w915672 : (j + 1) * R₀ ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (w571971 : ∀ p : Fin j → w300491 (g + r), (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → w283160 j p ∈ W →
      ¬ AlgebraicIndependent K fun x : Fin j × Fin v => F.v343061 (co M) c₀ (p x.1) (I x.2)) :
    ∃ Φ, (v499387 ((2 ^ E 2 R + 2 ^ E 2 R + 1) ^ (E 2 R + 1) ^ R * E 2 R) Φ ∧ ∃ y, Φ y ≠ 0) ∧ ∀ p : Fin j → w300491 (g + r),
      (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → w283160 j p ∈ W → Φ (fun x : Fin j × Fin v => F.v343061 (co M) c₀ (p x.1) (I x.2)) = 0 := by
  classical
  have w022064 : ∀ T k, F.v343061 (co M) c₀ T k = F.v343061 (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.v343061, hι]
  have sV : V ⊆ w982834 g r := by obtain ⟨_, -, rfl⟩ := w246706; exact fun _ h => h.1
  obtain ⟨μ, m1, n, e, a, 𝒢, g1, g2⟩ := w517224 w246706 w747348 w583709
  obtain ⟨μ', w197437, n', e', a', 𝒢', w457809, w972280⟩ := w517224 w333408 w747348 w462446
  have cd : Fintype.card ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) ≤ R := by simp; omega
  obtain ⟨s, s1, s2⟩ := w529452 ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) (E 2 R)
  obtain ⟨⟨P, x1, w838305⟩, w862646⟩ := w849119 (d := E 2 R)
    (s.filter fun f => w720778 (E 2 R) f ∧ ∃ y, aeval (Sum.elim (Sum.elim a a') y) f ≠ 0)
    (f := fun f y => aeval (Sum.elim (Sum.elim a a') y) f) fun f h => ⟨by
      convert w988558 (Finset.mem_filter.1 h).2.1.1 (Sum.map (Sum.elim a a') id) using 4 with y k
      ext k; cases k <;> rfl, (Finset.mem_filter.1 h).2.2⟩
  refine ⟨_, ⟨⟨P, x1.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (s1.trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by positivity) cd))))), w838305⟩, w862646⟩, fun p hp hW => ?_⟩
  have hp' : ∀ i, p i ∈ w982834 g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨sV (hp i).1, hι _ _ ▸ (hp i).2⟩
  have w669257 : R₀ ≤ R := le_trans (by nlinarith) w915672
  have pr : ∀ {q : Fin j → w300491 (g + r)}, (∀ i, q i ∈ w982834 g r ∧ co M' (q i) (ι c₀) ≠ 0) →
      w478944 (co M' (w283160 j q)) fun k => ∏ i, F.v343061 (co M') (ι c₀) (q i) (π i k) := fun {q} h =>
    have := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (h i).2
    ⟨_, inv_ne_zero this, by rw [w716898 hπ h, smul_smul, inv_mul_cancel₀ this, one_smul]⟩
  rcases w553143 w113447 w586492 w595790 hM w841755 eq c0 (β := Empty) cd (by simpa using c2) K (ι c₀) (Sum.elim a a')
    (fun x : Fin j × Fin v => F.v343061 (co M) c₀ (p x.1) (I x.2)) Empty.elim hp' with ⟨F, f1, f2, w207706⟩ | ⟨y, b', p', h1, h2, h3, -⟩
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨s2 F (w162145 p1 f1), w162145 p1 f1, w207706⟩) f2
  have n0 : ∀ i, co M (p' i) c₀ ≠ 0 := fun i => hι _ _ ▸ (h2 i).2
  refine absurd ?_ (w571971 p' (fun i => ⟨(g2 _ (h2 i).1 _ (w909157 _ (n0 i))).2 fun F hF => ?_, n0 i⟩)
    ((w972280 _ (hπ p' fun i => (h2 i).1).1 _ (pr h2)).2 fun F hF => ?_))
  · refine Eq.subst (motive := fun y : Fin j × Fin v → ℂ => AlgebraicIndependent K y) (funext fun x => ?_) h1
    have key := (h3 _ (w341306.v121055 ((w493005.v910903 (Sum.inl (Sum.inr x))).mono (by omega))
      ((w493005.v910903 (Sum.inr (Sum.inr (x.1, ι (I x.2))))).mono (by omega)) (by omega)))
    simp only [v512875, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact (sub_eq_zero.1 (key (sub_eq_zero.2 (w022064 _ _)))).trans (w022064 _ _).symm
  · have := (g2 _ (hp' i).1 _ (w909157 _ (hp i).2)).1 (hp i).1 F hF
    simp only [w022064] at this ⊢
    have key := h3 _ (w341306.comp (d := 1) (g1 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inl l))))
      fun l => x (Sum.inr (Sum.inr (i, ι (e l))))) (fun k => by cases k <;> exact w493005.v910903 _) (by omega) w669257)
    simp only [v512875, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key this
  · have key := h3 _ (w341306.comp (d := j + 1) (w457809 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inr l))))
      fun l => ∏ i, x (Sum.inr (Sum.inr (i, π i (e' l))))) (fun k => by
        cases k
        exacts [(w493005.v910903 _).mono (by omega), (w493005.v227210 _ fun _ => w493005.v910903 _).mono (by simp)]) w915672 w669257)
    simp only [v512875, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key ((w972280 _ (hπ p fun i => (hp' i).1).1 _ (pr hp')).1 hW F hF)
end w228282.w018871
