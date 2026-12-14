module
public import P.M44629

@[expose] public section

noncomputable section
namespace w387988.w530595.v801307
open NumberField Height Real Module Polynomial IntermediateField w439130.V.w618655 w387988.w897473

namespace w905922

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev v045441 (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem w328959 (t : K) :
    (algebraMap k⟮t⟯ K).comp (v045441 t) = (aeval t : k[X] →ₐ[k] K).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [v045441]

theorem w471486 {t : K} (ht : Transcendental k t) : Function.Injective (v045441 (k := k) t) := by
  intro a b hab
  have h := congrArg (algebraMap k⟮t⟯ K) hab
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, w328959] at h
  exact (transcendental_iff_injective.mp ht) h

theorem w589882 (t y : K) (G : k[X][X]) :
    aeval y (G.map (v045441 t)) = G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  rw [aeval_def, eval₂_map, w328959]

theorem w526966 {t : K} (ht : Transcendental k t) (G : k[X][X]) :
    Irreducible (G.map (v045441 t)) ↔ Irreducible (G.map (algebraMap k[X] (RatFunc k))) := by
  have h : G.map (v045441 t) =
      mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv (G.map (algebraMap k[X] (RatFunc k))) := by
    rw [mapEquiv_apply, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun g => ?_
    simp [v045441]
  rw [h]
  exact MulEquiv.irreducible_iff (mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv).toMulEquiv

theorem w944159 {t y : K} (htop : k⟮t, y⟯ = ⊤) (hy : IsIntegral k⟮t⟯ y) :
    finrank k⟮t⟯ K = (minpoly k⟮t⟯ y).natDegree := by
  have h : k⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, htop]
  rw [← IntermediateField.adjoin.finrank hy, h, IntermediateField.finrank_top']

end Field

variable {K : Type} [Field K] [Algebra ℚ K]

theorem w922631 {G : ℚ[X][X]} {t y : K} (hM : w887255 G t y) (hG : G.IsPrimitive) :
    Irreducible G := by
  rw [hG.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ),
    ← w526966 hM.transcendental]
  have hn : 0 < finrank ℚ⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional ℚ⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral ℚ⟮t⟯ y := IsIntegral.of_finite ℚ⟮t⟯ y
  have w432456 : aeval y (G.map (v045441 t)) = 0 := by rw [w589882]; exact hM.root
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ⟮t⟯ y w432456
  have w795580 : (G.map (v045441 t)).natDegree = (minpoly ℚ⟮t⟯ y).natDegree := by
    rw [natDegree_map_eq_of_injective (w471486 hM.transcendental), hM.natDegree_eq,
      w944159 hM.adjoin_eq hyi]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at w795580
    exact (minpoly.natDegree_pos hyi).ne' w795580.symm
  have hr1 : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, w795580] at h
    omega
  have hu : IsUnit r := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hr1]; rfl
  rw [hr]
  exact (irreducible_mul_isUnit hu).mpr (minpoly.irreducible hyi)

theorem w573872 {G : ℚ[X][X]} {t y : K} (ht : Transcendental ℚ t) (htop : ℚ⟮t, y⟯ = ⊤)
    (hmo : G.Monic) (hG : Irreducible G) (w432456 : G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0) :
    G.natDegree = finrank ℚ⟮t⟯ K := by
  have hirr : Irreducible (G.map (v045441 t)) := (w526966 ht G).mpr
    ((hmo.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hG)
  have w312401 := hmo.map (v045441 t)
  have hr : aeval y (G.map (v045441 t)) = 0 := by rw [w589882]; exact w432456
  have hyi : IsIntegral ℚ⟮t⟯ y := ⟨_, w312401, by rwa [aeval_def] at hr⟩
  rw [w944159 htop hyi, ← minpoly.eq_of_irreducible_of_monic hirr hr w312401,
    natDegree_map_eq_of_injective (w471486 ht)]

abbrev w500505 (c : ℚ) : ℚ[X][X] := C X + C (C c) * X

def w381272 (c : ℚ) : ℚ[X][X] →+* ℚ[X][X] := eval₂RingHom (eval₂RingHom (C.comp C) (w500505 c)) X

theorem w809717 {S : Type} [CommRing S] (f : ℚ[X] →+* S) (y : S) (c : ℚ) (P : ℚ[X][X]) :
    (w381272 c P).eval₂ f y = P.eval₂ (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
  have h : (eval₂RingHom f y).comp (w381272 c) = eval₂RingHom (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
    ext <;> simp [w381272]
  exact congrArg (fun φ : ℚ[X][X] →+* S => φ P) h

theorem w307440 (c u v : ℚ) (P : ℚ[X][X]) : (w381272 c P).evalEval u v = P.evalEval (u + c * v) v := by
  rw [← eval₂_evalRingHom, ← eval₂_evalRingHom, w809717]
  have h : eval₂RingHom ((evalRingHom u).comp C) ((evalRingHom u) X + (evalRingHom u) (C c) * v) =
      evalRingHom (u + c * v) := by
    ext <;> simp
  rw [h]

theorem w232741 (c : ℚ) (t y : K) (P : ℚ[X][X]) :
    (w381272 c P).eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y =
      P.eval₂ (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  rw [w809717]
  have h : eval₂RingHom ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom.comp C)
      ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom X + (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom (C c) * y) =
      (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext <;> simp
  rw [h]

theorem w381866 (c : ℚ) (P : ℚ[X][X]) : w381272 (-c) (w381272 c P) = P := by
  have h : (w381272 (-c)).comp (w381272 c) = RingHom.id _ := by
    ext <;> simp [w381272]
  exact congrArg (fun φ : ℚ[X][X] →+* ℚ[X][X] => φ P) h

def w140825 (Q : ℚ[X][X]) (m : ℕ) : Prop := ∀ i j, (Q.coeff i).coeff j ≠ 0 → i + j ≤ m

namespace w140825

theorem mono {Q : ℚ[X][X]} {m m' : ℕ} (h : w140825 Q m) (hm : m ≤ m') : w140825 Q m' :=
  fun i j hij => (h i j hij).trans hm

theorem v665726 (m : ℕ) : w140825 0 m := fun i j h => by simp at h

theorem add {Q R : ℚ[X][X]} {m : ℕ} (hQ : w140825 Q m) (hR : w140825 R m) : w140825 (Q + R) m := by
  intro i j h
  rw [coeff_add, coeff_add] at h
  by_cases hq : (Q.coeff i).coeff j = 0
  · rw [hq, zero_add] at h; exact hR i j h
  · exact hQ i j hq

theorem v078602 {ι : Type} (s : Finset ι) (f : ι → ℚ[X][X]) {m : ℕ} (h : ∀ a ∈ s, w140825 (f a) m) :
    w140825 (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v665726 m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul {Q R : ℚ[X][X]} {a b : ℕ} (hQ : w140825 Q a) (hR : w140825 R b) : w140825 (Q * R) (a + b) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff] at h
  obtain ⟨⟨k, l⟩, w794563, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h1
  obtain ⟨⟨k', l'⟩, w171090, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 := hQ k k' (left_ne_zero_of_mul h2)
  have h4 := hR l l' (right_ne_zero_of_mul h2)
  have e1 := Finset.HasAntidiagonal.mem_antidiagonal.mp w794563
  have e2 := Finset.HasAntidiagonal.mem_antidiagonal.mp w171090
  simp only at e1 e2 h3 h4
  omega

theorem const (q : ℚ) : w140825 (C (C q)) 0 := by
  intro i j h
  rcases i with _ | i
  · rcases j with _ | j
    · exact le_rfl
    · simp [coeff_C] at h
  · simp at h

theorem pow {Q : ℚ[X][X]} {a : ℕ} (hQ : w140825 Q a) (j : ℕ) : w140825 (Q ^ j) (j * a) := by
  induction j with
  | zero => rw [pow_zero, zero_mul]; simpa using const 1
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hQ

theorem v235622 (i : ℕ) : w140825 (X ^ i) i := by
  intro k j h
  by_cases hk : k = i
  · subst hk
    rcases j with _ | j
    · exact le_rfl
    · simp [coeff_X_pow, coeff_one] at h
  · simp [coeff_X_pow, hk] at h

theorem w500505 (c : ℚ) : w140825 (w500505 c) 1 := by
  intro i j h
  rcases i with _ | _ | i
  · have : j = 1 := by
      by_contra hj
      simp [w905922.w500505, coeff_X, Ne.symm hj] at h
    omega
  · have : j = 0 := by
      by_contra hj
      simp [w905922.w500505, coeff_C, hj] at h
    omega
  · simp [w905922.w500505] at h

theorem v821012 {Q : ℚ[X][X]} {m i : ℕ} (h : w140825 Q m) (hi : m < i) : Q.coeff i = 0 := by
  ext j
  by_contra hj
  have := h i j hj
  omega

theorem v951357 {Q : ℚ[X][X]} {m : ℕ} (h : w140825 Q m) : Q.natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => h.v821012 (by exact_mod_cast hi)

theorem w568967 {Q : ℚ[X][X]} {m : ℕ} (h : w140825 Q m) (i : ℕ) : (Q.coeff i).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    by_contra w713276
    have := h i j w713276
    have : m < j := by exact_mod_cast hj
    omega

end w140825

theorem w680900 (c : ℚ) (p : ℚ[X]) : w381272 c (C p) = p.eval₂ (C.comp C) (w500505 c) := by
  simp [w381272]

theorem w561582 (c : ℚ) : w381272 c X = X := by
  simp [w381272]

theorem w347928 (c : ℚ) (P : ℚ[X][X]) : w381272 c P = ∑ i ∈ Finset.range (P.natDegree + 1),
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), C (C ((P.coeff i).coeff j)) * w500505 c ^ j * X ^ i := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, w680900, w561582, eval₂_eq_sum_range, Finset.sum_mul,
    RingHom.comp_apply]

theorem w346636 {P : ℚ[X][X]} {m : ℕ} (h : w140825 P m) (c : ℚ) : w140825 (w381272 c P) m := by
  rw [w347928]
  refine w140825.v078602 _ _ fun i _ => w140825.v078602 _ _ fun j _ => ?_
  by_cases hq : (P.coeff i).coeff j = 0
  · rw [hq]; simpa using w140825.v665726 m
  · have := h i j hq
    exact (((w140825.const _).mul ((w140825.w500505 c).pow j)).mul (w140825.v235622 i)).mono (by omega)

def w847993 (P : ℚ[X][X]) (D : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C ((P.coeff i).coeff (D - i)) * X ^ (D - i)

theorem w057868 (c : ℚ) (j : ℕ) : (w500505 c ^ j).coeff j = C (c ^ j) := by
  have h := coeff_pow_of_natDegree_le (p := w500505 c) (m := j) (w140825.w500505 c).v951357
  rw [mul_one] at h
  rw [h]
  simp [w500505, coeff_C]

theorem w921241 {P : ℚ[X][X]} {D : ℕ} (h : w140825 P D) (c : ℚ) :
    (w381272 c P).coeff D = C ((w847993 P D).eval c) := by
  rw [w347928, finsetSum_coeff, w847993, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsetSum_coeff, Finset.sum_eq_single (D - i)]
  · by_cases hi : i ≤ D
    · rw [coeff_mul_X_pow']
      simp only [hi, ↓reduceIte]
      rw [coeff_C_mul, w057868]
      simp
    · have hq : (P.coeff i).coeff (D - i) = 0 := by
        by_contra hq
        have := h i _ hq
        omega
      simp [hq]
  · intro j _ hj
    by_cases hq : (P.coeff i).coeff j = 0
    · simp [hq]
    · have hij := h i j hq
      rw [coeff_mul_X_pow']
      simp only [show i ≤ D by omega, ↓reduceIte]
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := w500505 c ^ j), mul_zero]
      calc (w500505 c ^ j).natDegree ≤ j * 1 := ((w140825.w500505 c).pow j).v951357
        _ < D - i := by omega
  · intro hj
    have hq : (P.coeff i).coeff (D - i) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega)
    simp [hq]

theorem w690113 (P : ℚ[X][X]) (D : ℕ) : (w847993 P D).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

def w762553 (P : ℚ[X][X]) : ℕ := P.support.sup fun i => i + (P.coeff i).natDegree

theorem w758069 (P : ℚ[X][X]) : w140825 P (w762553 P) := by
  intro i j h
  have hi : i ∈ P.support := mem_support_iff.mpr fun h0 => h (by simp [h0])
  exact (Nat.add_le_add_left (le_natDegree_of_ne_zero h) i).trans
    (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree) hi)

theorem w636092 {P : ℚ[X][X]} (hP : P ≠ 0) : w847993 P (w762553 P) ≠ 0 := by
  have w713276 : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup P.support w713276 fun i => i + (P.coeff i).natDegree
  have w039027 := w758069 P
  have hD : w762553 P = i₀ + (P.coeff i₀).natDegree := hmax
  intro h0
  have hc := congrArg (fun p => p.coeff (w762553 P - i₀)) h0
  simp only [w847993, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · simp only [↓reduceIte] at hc
    rw [show w762553 P - i₀ = (P.coeff i₀).natDegree by omega] at hc
    exact (mem_support_iff.mp hi₀) (leadingCoeff_eq_zero.mp hc)
  · intro i _ hne'
    split_ifs with heq
    · by_contra hq
      have := w039027 i _ hq
      omega
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i₀ hi₀))) h

theorem w060488 (h : ℚ[X]) (h0 : h ≠ 0) (N : ℕ) (hN : h.natDegree ≤ N) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ N + 1 ∧ h.eval (c : ℚ) ≠ 0 := by
  classical
  have hcard : h.roots.toFinset.card < ((Finset.Icc 1 (N + 1)).image fun c : ℕ => (c : ℚ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    calc h.roots.toFinset.card ≤ Multiset.card h.roots := Multiset.toFinset_card_le _
      _ ≤ h.natDegree := card_roots' h
      _ < N + 1 + 1 - 1 := by omega
  obtain ⟨x, hx, hxr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Icc] at hc
  refine ⟨c, hc.1, hc.2, fun he => hxr ?_⟩
  rw [Multiset.mem_toFinset, mem_roots h0]
  exact he

def w005858 (c : ℚ) : ℚ[X][X] ≃+* ℚ[X][X] :=
  RingEquiv.ofRingHom (w381272 c) (w381272 (-c))
    (RingHom.ext fun P => by simpa using w381866 (-c) P)
    (RingHom.ext fun P => w381866 c P)

theorem w012827 (a b : ℚ) (c n : ℕ) (hc : 1 ≤ c) (w621878 : c ≤ 2 * n + 1) :
    logHeight₁ (a - c * b) ≤ logHeight₁ a + logHeight₁ b + (2 * n + 1) := by
  have : NeZero c := ⟨by omega⟩
  have hw : (totalWeight ℚ : ℝ) = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]; simp
  have h1 := logHeight₁_sub_le a ((c : ℚ) * b)
  have h2 := logHeight₁_mul_le (c : ℚ) b
  rw [Rat.logHeight₁_natCast] at h2
  have h3 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < c))
  have h4 := Real.log_two_lt_d9
  have h5 : (c : ℝ) ≤ 2 * n + 1 := by exact_mod_cast w621878
  rw [hw] at h1
  linarith

theorem w160657 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : 3 * G (2 * n + 1) ≤ G' n := by
  have hg := hG.1
  have h0 : n ≤ G^[1] n := hg.w016201 1 n
  have h1 : n + 1 ≤ G^[1] n := by rw [Function.iterate_one]; exact hg.v269580 n
  have h2 : 2 * n + 1 ≤ G^[2] n := by have := hg.v707039 h0 h1; rw [two_mul, add_assoc]; exact this
  have h3 : G (2 * n + 1) ≤ G^[3] n := hg.v073861 h2
  have h4 : 3 ≤ G^[3] n := hg.up ((by norm_num : 3 ≤ 1000).trans (hg.w397981 n)) (by norm_num)
  exact hG.le (hg.v904578 h4 h3) (by norm_num)

end w905922

open w905922 in
theorem w119068 (G G' : ℕ → ℕ) (hG : Lift G G') (monic : w478429 Polynomial.Monic G) :
    w905922 G' := by
  intro n J K _ _ P x y T w513829 hK w675291 hM w795580 hprim _ hT
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have w039027 := w758069 P
  have w894765 : w762553 P ≤ 2 * n := Finset.sup_le fun i hi => by
    have := le_natDegree_of_mem_supp i hi
    have := w795580.2 i
    have := w795580.1
    omega
  have w348293 : P.natDegree ≤ w762553 P :=
    (Nat.le_add_right _ _).trans (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree)
      (natDegree_mem_support_of_nonzero hP0))
  obtain ⟨c, hc1, w009678, hc⟩ := w060488 _ (w636092 hP0) (2 * n)
    ((w690113 P _).trans w894765)
  set a := (w847993 P (w762553 P)).eval (c : ℚ)
  set P' := w381272 c P * C (C a⁻¹) with hP'
  have w133331 : w140825 P' (w762553 P) := ((w346636 w039027 c).mul (w140825.const _)).mono (by omega)
  have hcoeff : P'.coeff (w762553 P) = 1 := by
    rw [hP', coeff_mul_C, w921241 w039027, ← C_mul, mul_inv_cancel₀ hc, C_1]
  have w083233 : P'.natDegree = w762553 P :=
    le_antisymm w133331.v951357 (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hmonic : P'.Monic := by rw [Monic, leadingCoeff, w083233, hcoeff]
  have hirr : Irreducible P' := by
    have h1 : Irreducible (w381272 c P) :=
      (MulEquiv.irreducible_iff (w005858 c).toMulEquiv).mpr (w922631 hM hprim)
    exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_C.mpr (inv_ne_zero hc).isUnit))).mpr h1
  set x' := x - algebraMap ℚ K c * y with hx'
  have hx : x = x' + algebraMap ℚ K c * y := by rw [hx']; ring
  have w432456 : P'.eval₂ (aeval x' : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0 := by
    rw [hP', eval₂_mul, w232741, ← hx, hM.root, zero_mul]
  have htop : ℚ⟮x', y⟯ = ⊤ := by
    rw [eq_top_iff, ← hM.adjoin_eq, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · rw [hx]
      exact add_mem (subset_adjoin _ _ (by simp))
        (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ (by simp)))
    · exact subset_adjoin _ _ (by simp)
  have w592256 : Transcendental ℚ x' := by
    intro halg
    obtain ⟨q, hq⟩ := hK.2 x' halg
    have w745425 : IsAlgebraic ℚ y := by
      refine ⟨P'.map (evalRingHom q), (hmonic.map _).ne_zero, ?_⟩
      rw [aeval_def, eval₂_map, ← w432456]
      congr 1
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [← hq]
    apply hM.transcendental
    rw [hx, ← hq]
    exact (isAlgebraic_algebraMap q).add ((isAlgebraic_algebraMap (c : ℚ)).mul w745425)
  have hM' : w887255 P' x' y :=
    ⟨w592256, htop, w432456, by have := hM.natDegree_pos; omega, w573872 w592256 htop hmonic hirr w432456⟩
  set T' := T.image fun z : ℚ × ℚ => (z.1 - c * z.2, z.2)
  have hcard : T'.card = T.card := by
    refine Finset.card_image_of_injective _ fun z w h => ?_
    simp only [Prod.mk.injEq] at h
    ext
    · linear_combination h.1 + (c : ℚ) * h.2
    · exact h.2
  have w512847 : w756211 P' (2 * J + (2 * n + 1)) T' := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1, h2, h3⟩ := hT z hz
    refine ⟨?_, by linarith, ?_⟩
    · have := w012827 z.1 z.2 c n hc1 w009678
      linarith
    · rw [hP', evalEval_mul, w307440, sub_add_cancel, h3, zero_mul]
  have w725415 := monic (2 * n + 1) (2 * J + (2 * n + 1)) K P' x' y T' (by positivity) hK w675291 hM'
    ⟨w133331.v951357.trans (by omega), fun i => (w133331.w568967 i).trans (by omega)⟩
    hmonic.isPrimitive hmonic w512847
  rw [hcard] at w725415
  have hn : (0 : ℝ) < n + 1 := by positivity
  have w354342 : exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ 3 * exp (J / (n + 1)) := by
    have hle : (2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1) ≤ J / (n + 1) + 1 := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_eq_mul_div, mul_div_assoc]
      push_cast
      rw [show (2 * (n : ℝ) + 1 + 1) / (n + 1) = 2 by field_simp; ring]
      linarith
    calc exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.mpr hle
      _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
      _ ≤ 3 * exp (J / (n + 1)) := by
        gcongr
        have := Real.exp_one_lt_d9
        linarith
  have w626430 : (3 * G (2 * n + 1) : ℝ) ≤ G' n := by exact_mod_cast w160657 hG n
  calc (T.card : ℝ) ≤ G (2 * n + 1) * exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) := w725415
    _ ≤ G (2 * n + 1) * (3 * exp (J / (n + 1))) := by gcongr
    _ = 3 * G (2 * n + 1) * exp (J / (n + 1)) := by ring
    _ ≤ G' n * exp (J / (n + 1)) := by gcongr

end w387988.w530595.v801307
