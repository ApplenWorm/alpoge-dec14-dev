module
public import P.M54283

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem w177671 {D E : w385141 k F} (hD : D ≤ E) : D.degree - v750528 D ≤ E.degree - v750528 E := by
  have := w538817 E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [w523590 k F] in
theorem w799159 (f : F) : w269440 k f ∈ w279957 k F := Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [w523590 k F] in
theorem w731168 {D : w385141 k F} (hD : 0 < v750528 D) : ∃ f ∈ w169090 D, f ≠ 0 :=
  (w169090 D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [v750528, e, finrank_bot] at hD
    exact hD.false

theorem w916002 {D : w385141 k F} (hD : 0 < v750528 D) :
    ∃ A : w385141 k F, A.degree = 0 ∧ 0 ≤ D + A ∧ ∀ E, v750528 (E + A) = v750528 E := by
  obtain ⟨f, f1, w085608⟩ := w731168 hD
  exact ⟨w269440 k f, w559978 f, add_comm D _ ▸ (w756711 w085608).1 f1, w099364 (w799159 f)⟩

theorem w842944 (f : F) : ∃ E : w385141 k F, 0 ≤ E ∧ f ∈ w169090 E := by
  rcases eq_or_ne f 0 with rfl | w085608
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-w269440 k f ⊔ 0, le_sup_right, w916034 le_sup_left ((w756711 w085608).2 (by simp))⟩

omit [IsAlgClosed k] [w523590 k F] in
theorem w375222 {H : w385141 k F} {t : F} (hH : t ∈ w169090 H) (i : ℕ) : t ^ i ∈ w169090 (i • H) := by
  induction i with
  | zero => exact w459524.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact w491780 ih hH

omit [IsAlgClosed k] [w523590 k F] in
theorem w965847 {t : F} (h : Transcendental k t) : LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem w223243 {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ, (n • (w269440 k t)⁻).degree - v750528 (n • (w269440 k t)⁻) ≤ M := by
  have := w275895 h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ w169090 (w269440 k t)⁻ := (w756711 t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (w269440 k t))]
    exact posPart_nonneg _)
  have hd := w674317 h
  have H0 := negPart_nonneg (w269440 k t)
  generalize (w269440 k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E w465394 w926895 using fun j => w842944 (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => w465394 j
  refine ⟨(∑ j, E j).degree, fun n => (w177671 (le_add_of_nonneg_right s0)).trans ?_⟩
  have w079641 : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((w965847 h).comp _ Fin.val_injective)
  have w166225 := linearIndependent_smul w079641 e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ w169090 (n • H + ∑ j, E j) := fun q =>
    w491780 (w916034 (nsmul_le_nsmul_left H0 q.1.2.le) (w375222 hH _))
      (w916034 (Finset.single_le_sum (fun j _ => w465394 j) (Finset.mem_univ _)) (w926895 q.2))
  have w285968 := (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : w169090 _)) (w169090 _).subtype
    w166225).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at w285968
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, v750528]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (w169090 (n • H + ∑ j, E j)) := by exact_mod_cast w285968
  omega

theorem w550013 : ∃ M : ℤ, ∀ D : w385141 k F, D.degree - v750528 D ≤ M := by
  obtain ⟨t, h, _⟩ := w523590.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := w223243 h
  have hd := w674317 h
  generalize (w269440 k t)⁻ = H at hM hd
  refine ⟨M, fun D => (w177671 (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := w538817 (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := w916002 (D := n • H - D ⊔ 0) (by omega)
  have h4 := w177671 (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem w685223 : ∃ g, w541206 k F g := by
  obtain ⟨M, hM⟩ := w550013 (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : w385141 k F, D.degree - v750528 D = z) ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩
    ⟨_, 0, rfl⟩
  replace h := fun D : w385141 k F => h _ ⟨D, rfl⟩
  have w450000 := h 0
  have w456038 := w087556 (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at w450000 w456038
  refine ⟨(D₀.degree - v750528 D₀ + 1).toNat, D₀.degree + (D₀.degree - v750528 D₀ + 1), fun D hD => ?_⟩
  have w475049 := h (D - D₀)
  rw [map_sub] at w475049
  obtain ⟨A, a1, a2, a3⟩ := w916002 (D := D - D₀) (by omega)
  have w303567 := w177671 (D := D₀) (E := D + A) (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have w824431 := h D
  rw [a3, map_add, a1] at w303567
  omega

omit [IsAlgClosed k] [w523590 k F] in
theorem w000077 {P : v921748 k F} {f : F} {n : ℤ} (h : P.1 f < WithZero.exp n) :
    P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [w523590 k F] in
theorem w893083 {D : w385141 k F} {P : v921748 k F} {f : F} (h : f ∈ w169090 D) (h' : f ∉ w169090 (D - v749107 P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (w459524.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact w000077 (lt_of_le_of_ne (w459524.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact w459524.1 h v

omit [IsAlgClosed k] [w523590 k F] in
theorem w322116 {D : w385141 k F} {P : v921748 k F} {f : F} (h : P.1 f = WithZero.exp (D P)) :
    f ∉ w169090 (D - v749107 P) := fun c => by
  have := w459524.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [w523590 k F] in
theorem w251077 {A : w385141 k F} {W : Submodule k F} (hW : W ≤ w169090 A) (S : Finset (v921748 k F))
    (h : ∀ P ∈ S, ¬ W ≤ w169090 (A - v749107 P)) : ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (w169090 (A - v749107 P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => w893083 (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [w523590 k F] in
theorem w345134 {P : v921748 k F} {f : F} {n : ℤ} (h : P.1 f = WithZero.exp n) : P.v121985 f = -n := by
  rw [v921748.v121985, h, WithZero.log_exp]

theorem w394388 : w541206 k F (w236986 k F) := by
  rw [w236986, dif_pos w685223]
  exact w685223.choose_spec

theorem w541206.eq {g : ℕ} (h : w541206 k F g) : g = w236986 k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := w394388 (k := k) (F := F)
  obtain ⟨P⟩ := (w495316 (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem w199792 (D : w385141 k F) : D.degree + 1 ≤ (v750528 D : ℤ) + w236986 k F := by
  obtain ⟨N, hN⟩ := w394388 (k := k) (F := F)
  obtain ⟨P⟩ := (w495316 (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := w177671 (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem w320051 {D E : w385141 k F} (h : D ≤ E) (hD : (v750528 D : ℤ) + w236986 k F = D.degree + 1) :
    (v750528 E : ℤ) + w236986 k F = E.degree + 1 := by
  have := w177671 h
  have := w199792 E
  omega

theorem v224196 {A : w385141 k F} (L : Submodule k F) (hL : L ≤ w169090 A)
    (hb : ∀ P : v921748 k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : v921748 k F, P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (w495316 (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := w251077 hL (A + w269440 k s).support fun P _ c =>
    (hb P).elim fun j hj => w322116 hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + w269440 k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, w042603] at c
    exact .inl (by rw [P.w719894 s0, show -P.v121985 s = A P by omega])

theorem w053386 : ∃ N : ℕ, (∀ D : w385141 k F, (N : ℤ) ≤ D.degree →
    (v750528 D : ℤ) + w236986 k F = D.degree + 1) ∧ ∀ A : w385141 k F, (N : ℤ) ≤ A.degree →
      ∀ P : v921748 k F, ∃ s ∈ w169090 A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := w394388 (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - v749107 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : w169090 A ≤ w169090 (A - v749107 P) => by
    have a : v750528 _ ≤ v750528 _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, w893083 s1 s2⟩

theorem w306334 (o : v921748 k F) (f : F) : ∃ (n : ℕ) (a b : F), a ∈ w169090 (n • v749107 o) ∧
    b ∈ w169090 (n • v749107 o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, w465394, hE⟩ := w842944 (k := k) f
  let n := (E.degree + w236986 k F).toNat
  have r := w199792 (n • v749107 o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, w277002⟩ := w731168 (D := n • v749107 o - E) (by omega)
  refine ⟨n, f * b, b, ?_, w916034 (sub_le_self _ w465394) hb, w277002, (mul_div_cancel_right₀ f w277002).symm⟩
  simpa using w491780 hE hb

theorem w336966 {t : F} (ht : k⟮t⟯ = ⊤) : w236986 k F = 0 := by
  obtain ⟨e, e1, e2⟩ := w522970 ht
  obtain ⟨N, hN⟩ := w394388 (k := k) (F := F)
  have tr : Transcendental k t := w148549.2 (by
    rintro ⟨a, rfl⟩
    rw [v921748.w621130] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ w169090 (v749107 (e none)) := (w756711 t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ w169090 (N.toNat • v749107 (e none)) := fun i =>
    w916034 (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
      (w375222 hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : w169090 _)) (w169090 _).subtype
    ((w965847 tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • v749107 (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • v749107 (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [v750528] at this
  omega

end w563048.V

end
