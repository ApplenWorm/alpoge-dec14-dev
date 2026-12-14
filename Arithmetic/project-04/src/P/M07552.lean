import P.M19671
import P.M28079

set_option autoImplicit false
noncomputable section
namespace w258468.w042523
open MvPolynomial E291425
open Filter hiding map
section
variable {k K ι τ τ' τ'' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {y : ι → K}
theorem w169373 {g g' : ℕ} {F : MvPolynomial τ K} {G : MvPolynomial τ' K} {H : MvPolynomial τ'' K} (h : w258468.Le k y g F G) (h' : w258468.Le k y g' G H) : w258468.Le k y (g + g') F H := by
  obtain ⟨φ, w425015, h⟩ := h
  obtain ⟨ψ, w155750, h'⟩ := h'
  refine ⟨ψ * φ, mul_ne_zero w155750 w425015, fun O o => ?_⟩
  rw [map_mul, mul_assoc, add_comm g, pow_add, ← mul_assoc (w902116 O H)]
  exact (mul_le_mul_right (h O o) _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left (h' O o) _))
theorem w013280 (w500014 : w258468.w485410) {F G : MvPolynomial τ K} (h : F ∣ G) (w400965 : G ≠ 0) (g : ℕ) : w258468.Le k y g F G := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨a, ha⟩ := support_nonempty.2 (right_ne_zero_of_mul w400965)
  refine ⟨R.coeff a, mem_support_iff.1 ha, fun O _ => ?_⟩
  rw [w500014, mul_comm]
  exact (mul_le_mul_right (Finset.le_sup (f := fun α => O.valuation (R.coeff α)) ha) _).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' (le_max_left _ _) g))
end

theorem w727134 (w833144 : w259781.w624149) (sym : w258468.w190434) (w883369 : w258468.w792789) (w879383 : w258468.w412568) (w258073 : w258468.w114079) (w500014 : w258468.w485410) : w258468.w525042 := by
  classical
  rintro k K _ _ _ _ fg ι _ _ ac ne τ y hy ν _ μ W δ x x' hX ⟨E, _, _, _, α, v, v', w573381, hv', hw⟩
  have w883369 := w883369 k K fg ι ac ne τ y hy
  have d0 (F : MvPolynomial τ K) (n : ℕ) (h : v593690 k y n F) : F ≠ 0 := (w879383 k K fg ι ac ne τ y hy F).2.2 ⟨n, h⟩
  obtain ⟨d1, d2⟩ := w258073 k K fg ι ac ne τ y hy
  obtain ⟨r1, r2, -⟩ := w833144 k E
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' k μ
  have : Finite κ := .of_injective a inj
  have := Fintype.ofFinite κ
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (sp.ge (Submodule.subset_span ⟨j, rfl⟩))
  clear sp
  generalize μ ∘ a = β at li hc
  let F : (κ → k) → MvPolynomial τ K := fun t => ∑ l, t l • β l
  let p : (ν → k) → κ → k := fun t l => ∑ j, c j l * t j
  let α' : κ → E := fun l => ∑ j, c j l • α j
  have w567507 (t) : F (p t) = ∑ j, t j • μ j := by
    simp only [F, p, ← hc, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  let w161820 (w : w877358 k E) (T : κ → k) : Prop := w503246 w α' T ∧ v593690 k y δ (F T)
  have w113447 (w) (t) (h : w503246 w α t) : w161820 w (p t) := ⟨fun l => by
    convert w877358.w961495.v078602 (s := Finset.univ) fun j _ => (h j).smul (c j l) using 1
    simp only [α', p, mul_sub, Finset.sum_sub_distrib, Algebra.smul_def, map_sum, map_mul], w567507 t ▸ hX t (hw w t h)⟩
  have w757149 : {w | ¬ ∃ T, w161820 w T}.Finite := (w949289 α).subset fun w h ⟨t, ht⟩ => h ⟨_, w113447 w t ht⟩
  have w042989 (t) (h : t ≠ 0) : F t ≠ 0 := fun e => h (funext (Fintype.linearIndependent_iff.1 li t e))
  have w744651 {w T} (h : w161820 w T) : T ≠ 0 := fun e => d0 _ _ h.2 (by simp [F, e])
  have Fs (c : k) (t) : F (c • t) = C (algebraMap k K c) * F t := by
    refine Eq.trans ?_ (Algebra.smul_def c (F t))
    simp only [F, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  have key {w T t} (h : w161820 w T) (h' : t ≠ 0 ∧ ∃ e : E, w503246 w (e • α') t) : v593690 k y δ (F t) ∧ F T ∣ F t ∧ F t ∣ F T := by
    obtain ⟨t0, e, he⟩ := h'
    obtain ⟨c, c0, rfl⟩ := w962002 h.1 he (w744651 h) t0
    refine ⟨?_, Fs c T ▸ dvd_mul_left _ _, Dvd.intro_left _ ((Fs c⁻¹ _).symm.trans (by rw [inv_smul_smul₀ c0]))⟩
    have := (d2 _ _ δ (d1 _ ((map_ne_zero (algebraMap k K)).2 c0))).1 _ h.2
    rwa [zero_add, ← Fs] at this
  have dp {I : Type} (s : Finset I) (G : I → MvPolynomial τ K) (h : ∀ i ∈ s, v593690 k y δ (G i)) : v593690 k y (s.card * δ) (∏ i ∈ s, G i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using d1 1 one_ne_zero
    | cons i s n ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm]
      exact (d2 _ _ _ (h i (Finset.mem_cons_self _ _))).1 _ (ih fun j m => h j (Finset.mem_cons_of_mem m))
  have w080424 {G : MvPolynomial τ K} (h : v593690 k y δ G) (n : ℕ) : v593690 k y (n * δ) (G ^ n) := by simpa using dp (Finset.range n) (fun _ => G) fun _ _ => h
  have α0 : α' ≠ 0 := fun e => w744651 (w113447 v x w573381) (funext fun l => w118917 ((w113447 v x w573381).1 l) (by simp [e]))
  generalize w259781.w236986 k E = g at r1 r2
  have w755921 {P S} (hP : w161820 P S) {Z : Finset (w877358 k E)} (ne : Z.Nonempty) (n : P ∉ Z) {T : w877358 k E → κ → k} (hT : ∀ w ∈ Z, w161820 w (T w)) :
      w258468.Le k y 0 (∏ w ∈ Z, F (T w)) (F S ^ (g + Z.card)) := by
    obtain ⟨χ, c1, c2, w915672, w905775⟩ := w344779 (fun D D' => (r1 D).2.2 D') P Z ne n
    obtain ⟨R, hR⟩ := sym k E χ c1 κ α' α0
    choose u t e1 e2 w694113 using hR
    have w033666 (c : k) : v081207 (algebraMap k K c) (aeval (fun o : Option κ => o.elim (X none) fun l => rename some (β l)) R) = ∏ i, F (t c i) := by
      refine (w593636 β c R).trans ((congrArg (aeval β) (e1 c)).trans ?_)
      simp only [F, map_prod, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
    have w574061 (c) : ∏ i, F (t c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => w042989 _ (w694113 c i).1
    obtain ⟨m, B, w747348, w583709, w462446⟩ := w883369 _ fun c => w033666 c ▸ w574061 c
    simp only [w033666] at w583709 w462446
    have fb (c) (i) : (u c i).w961495 (χ - algebraMap k E c) 1 := (e2 c).le ⟨i, rfl⟩
    have w810668 : ∀ᶠ c in cofinite, ∀ i, ∃ T, w161820 (u c i) T := by
      refine (w757149.biUnion (t := fun w => {c | w.w961495 (χ - algebraMap k E c) 1}) fun w _ => Set.Subsingleton.finite fun c h c' h' => w118917 h h').subset fun c h => ?_
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Set.mem_biUnion hi (fb c i)
    obtain ⟨c, w623347, w355749⟩ := (w462446.and w810668).exists
    have w331617 := ((d2 _ _ _ w623347).2 _ _ (dp Finset.univ _ fun i _ => (w355749 i).elim fun _ h => (key h (w694113 c i)).1) (w013280 w500014 dvd_rfl (w574061 c) 0)).1
    have w450000 (i) := key (w915672 _ (fb 0 i) ▸ hP : w161820 (u 0 i) S) (w694113 0 i)
    have w709898 := ((d2 _ _ _ (dp Finset.univ _ fun i _ => (w450000 i).1)).2 _ _ w747348 (w583709 0)).2
    rw [Nat.sub_eq_zero_of_le w331617] at w709898
    choose j hj using fun w : Z => (e2 1).ge (w905775 w w.2)
    have w828903 : Function.Injective j := fun w w' e => Subtype.ext ((hj w).symm.trans ((congrArg _ e).trans (hj w')))
    have v1 : ∏ w ∈ Z, F (T w) ∣ ∏ i, F (t 1 i) := by
      rw [← Finset.prod_coe_sort]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun w => F (t 1 (j w))) fun w _ => (key ((hj w).symm ▸ hT w w.2 : w161820 (u 1 (j w)) (T w)) (w694113 1 _)).2.1).trans ?_
      rw [← Finset.prod_image (f := fun i => F (t 1 i)) w828903.injOn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    have v0 : ∏ i, F (t 0 i) ∣ F S ^ (g + Z.card) := (Finset.prod_dvd_prod_of_dvd _ (fun _ => F S) fun i _ => (w450000 i).2.2).trans (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_dvd_pow _ c2)
    exact w169373 (g := 0) (g' := 0) (w169373 (g := 0) (g' := 0) (w169373 (g := 0) (g' := 0) (w013280 w500014 v1 (w574061 1) 0) (w583709 1)) w709898) (w013280 w500014 v0 (pow_ne_zero _ (d0 _ _ hP.2)) 0)
  refine ⟨0 + g * δ + (0 + g * δ), fun J => ?_⟩
  rcases J.eq_zero_or_pos with rfl | w847787
  · exact w013280 w500014 (by simp) (by simp) _
  have := (r2 v).elim fun ζ h => w080838 h.1.1
  obtain ⟨Z, w617143, rfl⟩ := ((w757149.insert v).insert v').infinite_compl.exists_subset_card_eq J
  have w020316 (w) (h : w ∈ Z) : w ≠ v' ∧ w ≠ v ∧ ∃ T, w161820 w T := by simpa only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_setOf_eq, not_not] using w617143 h
  choose! T hT using fun w h => (w020316 w h).2.2
  have ne := Finset.card_pos.1 w847787
  have s : (g + Z.card) * δ - Z.card * δ = g * δ := by rw [add_mul, Nat.add_sub_cancel]
  have g1 := w113447 v x w573381
  have g2 := w113447 v' x' hv'
  have l {P S} (h : w161820 P S) : w258468.Le k y 0 (F S ^ Z.card) (F S ^ (g + Z.card)) := w013280 w500014 (pow_dvd_pow _ (Nat.le_add_left _ _)) (pow_ne_zero _ (d0 _ _ h.2)) 0
  rw [← w567507, ← w567507]
  exact w169373 (w169373 (l g2) (s ▸ ((d2 _ _ _ (dp Z _ fun w h => (hT w h).2)).2 _ _ (w080424 g2.2 _) (w755921 g2 ne (fun h => (w020316 _ h).1 rfl) hT)).2))
    (w169373 (w755921 g1 ne (fun h => (w020316 _ h).2.1 rfl) hT) (s ▸ ((d2 _ _ _ (w080424 g1.2 _)).2 _ _ (w080424 g1.2 _) (l g1)).2))

end w258468.w042523
