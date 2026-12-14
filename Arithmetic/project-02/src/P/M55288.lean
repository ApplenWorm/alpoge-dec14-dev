module
public import P.M33882
public import P.M35351
public import P.M63635

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

private theorem w495354 {G : ℕ → ℕ} (hG : w767388 G) {g k i b : ℕ} (hgb : g ≤ G^[i] b) (hk : k ≤ G^[i] b) :
    8 * g - 8 ≤ G^[i + 5] b ∧ k * (8 * g - 8) ≤ G^[i + 5] b ∧ k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b ∧
      (k * (8 * g - 8) ^ 2 + 1) * (8 * g - 8) ≤ G^[i + 7] b := by
  have w376869 : 8 * g ≤ G^[i + 3] b := hG.v904578 (hG.v764192 (by norm_num)) (hG.up hgb (by omega))
  have w820765 : 8 * g - 8 ≤ G^[i + 3] b := hG.v796781 w376869
  have w058584 : k * (8 * g - 8) ≤ G^[i + 4] b := hG.v904578 (hG.up hk (by omega)) w820765
  have hsq : (8 * g - 8) ^ 2 ≤ G^[i + 4] b := hG.v049081 w820765 (hG.v764192 (i := i + 1) (by norm_num))
  have w999132 : k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b := hG.v904578 (hG.up hk (by omega)) hsq
  have h1 : k * (8 * g - 8) ^ 2 + 1 ≤ G^[i + 6] b := hG.v749740 w999132
  exact ⟨hG.up w820765 (by omega), hG.up w058584 (by omega), w999132, hG.v904578 h1 (hG.up w820765 (by omega))⟩

private theorem w496506 {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K]
    {J : ℝ} {x y u v : K} {G : ℕ → ℕ} (hG : w767388 G) {m b D n : ℕ}
    (hu : w698571 F J x y (G^[m] b) u) (w573381 : w698571 F J x y (G^[m] b) v)
    (hD : D ≤ G^[m] b) (hn : n ≤ G^[m] b) (t : Fin (D + 1) × Fin n) :
    w698571 F J x y (G^[m + 2] b) (w053054 D n u v t) := by
  unfold w053054
  split_ifs
  · exact w698571.mul hG (w698571.pow hG hu ((Nat.lt_succ_iff.1 t.1.isLt).trans hD))
      (w698571.pow hG w573381 (t.2.isLt.le.trans hn))
  · exact w698571.v665726

namespace w194980

variable {g d c : ℕ} {X : w194980 g d} {J : ℝ} {e : Fin (w738265 g d) → X.K}
  {la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

theorem w854440.v096756 (hG : w767388 G) {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → X.F} {f : ι → X.K}
    (hι : Nat.card ι ≤ G^[i] b) (ht : ∀ a, (w438057 X.F J).size (t a) ≤ G^[i] b)
    (hf : ∀ a, X.w854440 J e la k (G^[i] b) (f a)) :
    X.w854440 J e la k (G^[i + 2] b) (∑ a, t a • f a) := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a).mem, ?_⟩
  rw [Finset.sum_div]
  simp only [smul_div_assoc]
  exact w698571.v096756 hG hι ht fun a => (hf a).small

variable (hG : w767388 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.v047965 J e)
  (hE : X.w889952 e la E)
include hG hg hgb hd hc he hE

theorem w889952.w959211 {la' : Fin 3 → Fin (w738265 g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (w745764 : X.w889952 e la' E') {k : ℕ} (hk : k ≤ G^[i] b) (t : w901894 g k) :
    w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 106] b)
      (w185493 e la la' E E' k t) := by
  obtain ⟨w376869, w058584, w999132, -⟩ := w495354 hG hgb hk
  rcases t with t | t
  · have hx : w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 5] b)
        (w125730 (w816767 e la)) := w698571.left hG (i := i + 4)
    have hy : w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 5] b)
        (w949413 (w816767 e la)) := w698571.right hG (i := i + 4)
    have hm := w496506 hG hx hy w999132 w376869 t
    have hP : (w438057 X.F J).w284285.size (derivative E) ≤ G^[i + 34] b :=
      (w438057 X.F J).v185148.w264976 hG (w889952.w344551 hG hg hgb hd hc he hE)
    have hq : w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 34] b)
        (aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) (derivative E)) := w698571.eval hP
    have hq' := w698571.pow hG hq (hG.up w058584 (by omega))
    have hm' : w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 34 + 1] b)
        (w053054 _ _ (w125730 (w816767 e la)) (w949413 (w816767 e la)) t) :=
      hm.mono (hG.w324033 (by omega) le_rfl)
    have w157548 := w698571.v964276 hG hm' hq'
    simp only [w185493, Sum.elim_inl]
    exact w157548.mono (hG.w324033 (by omega) le_rfl)
  · have hx := w889952.w758177 hG hg hgb hd hc he hE hc la'
    have hy := w889952.w155161 hG hg hgb hd hc he hE hc la'
    have hm := w496506 hG hx hy (hG.up w999132 (by omega)) (hG.up w376869 (by omega)) t
    have hr := w889952.w686329 hG hg hgb hd hc he hE hc la'
    have hr' := w698571.pow hG hr (hG.up hk (by omega))
    have hP : (w438057 X.F J).w284285.size (derivative E') ≤ G^[i + 74] b :=
      hG.up ((w438057 X.F J).v185148.w264976 hG (w889952.w344551 hG hg hgb hd hc he w745764)) (by omega)
    have hq := w698571.v390548 hG hx hy hP
    have hq' := w698571.pow hG hq (hG.up w058584 (by omega))
    have hm' : w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 100 + 1] b)
        (w053054 _ _ (w125730 (w816767 e la')) (w949413 (w816767 e la')) t) :=
      hm.mono (hG.w324033 (by omega) le_rfl)
    have w670618 := w698571.mul hG hm' hr'
    have hq'' : w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 101 + 1] b)
        ((Polynomial.aevalAeval (w125730 (w816767 e la')) (w949413 (w816767 e la')) (derivative E')) ^
          (k * (8 * g - 8))) := hq'.mono (hG.w324033 (by omega) le_rfl)
    have w157548 := w698571.v964276 hG w670618 hq''
    simp only [w185493, Sum.elim_inr]
    exact (w698571.v480196 w157548).mono (hG.w324033 (by omega) le_rfl)

theorem w889952.w039998 {la' : Fin 3 → Fin (w738265 g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (w745764 : X.w889952 e la' E') (hcov : X.v665085 e la la' E E') {k : ℕ} (hk₂ : 2 ≤ k) (hk : k ≤ G^[i] b) :
    ∃ f : Fin ((2 * k - 1) * (g - 1)) → X.K, (∀ a, X.w854440 J e la k (G^[i + 140] b) (f a)) ∧
      LinearIndependent X.F f ∧ Submodule.span X.F (Set.range f) = X.w404988 k := by
  obtain ⟨-, -, -, hcard⟩ := w495354 hG hgb hk
  have hf := fun t => w889952.w959211 hG hg hgb hd hc he hE w745764 hk t
  have w845739 : (w438057 X.F J).w284285.size E ≤ G^[i + 106] b :=
    hG.up (w889952.w344551 hG hg hgb hd hc he hE) (by omega)
  have w439582 : Nat.card (w901894 g k) ≤ G^[i + 106] b := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.v707039 hcard hcard) (by omega)
  obtain ⟨z, hz, hrel⟩ := w309741.w667812 hG hE.w342427 w845739
    (u := w185493 e la la' E E' k) w439582 hf
  have hα : Nat.card (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ≤ G^[i + 106 + 22] b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.up hcard (by omega)
  have hw : ∀ a, w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 106 + 22 + 2] b)
      (∑ t, z a (Sum.inl t) • w185493 e la la' E E' k (Sum.inl t)) := fun a =>
    w698571.v096756 hG hα (fun t => hz a (Sum.inl t))
      fun t => (hf (Sum.inl t)).mono (hG.w324033 (by omega) le_rfl)
  set u : w901894 g k → X.K := fun a => (∑ t, z a (Sum.inl t) • w185493 e la la' E E' k (Sum.inl t)) *
    w093574 X.F X.x (w125730 (w816767 e la)) ^ k with hu
  have w359813 : Submodule.span X.F (Set.range u) = X.w404988 k := w586628 hg hE w745764 hcov (by omega) z hrel
  obtain ⟨w353905, hli, w217862⟩ := w229648 u (r := (2 * k - 1) * (g - 1)) (by
    rw [w359813, w882353 (hx := X.transcendental) (hn := hk₂) (hg := by rw [X.w858492]; exact hg),
      X.w858492])
  have hD : w093574 X.F X.x (w125730 (w816767 e la)) ^ k ≠ 0 := pow_ne_zero _ hE.v915263.2.2
  refine ⟨u ∘ w353905, fun a => ⟨?_, ?_⟩, hli, w217862.trans w359813⟩
  · rw [← w359813, ← w217862]
    exact Submodule.subset_span ⟨a, rfl⟩
  · simp only [Function.comp_apply, hu, mul_div_cancel_right₀ _ hD]
    exact (hw (w353905 a)).mono (hG.w324033 (by omega) le_rfl)

end w194980

end w439130.w250134
