import P.M42782
import P.M80438
import P.M19583
import P.M77392
import P.M95694
import P.M51349
import P.M69940
import P.M12260

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.M.w891315
open w581521 w581521.w397618 w581521.w397618.w534253 Matrix MvPolynomial Set w399838.K w399838.w060607
open Algebra (adjoin subset_adjoin adjoin_le)
open w581521.w934757 (w947351 v728609)
open w581521.w397618.w858269 (w558381 w265628)

variable {R r j k : ℕ} {σ κ : Type} [Fintype σ] [Fintype κ]
theorem w480044 (j R : ℕ) : R ≤ A j R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem w617383 : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem w427540 (b : w524132 R) : w524132 (A j R) := b.trans (w480044 j R)
theorem small {β : Type} [v405338 ℂ β] (b : w524132 R) (c : v811181 ℂ β ≤ A 1 R) {x : β} (h : w816339 ℂ (A 2 (A 1 R)) () x) : w436018 ℂ (A 4 R) x :=
  v783589.w761550.1 Unit β _ (w427540 (w427540 b)) (Nat.zero_le _) (c.trans (w480044 2 _)) () x nofun h
omit [Fintype σ] in
theorem lift {P : MvPolynomial σ ℂ} (h : v071449 R P) : ∃ G : MvPolynomial σ w340002, map (algebraMap w340002 ℂ) G = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c u => ?_
  obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 u
  obtain ⟨p, p0, -, -, e⟩ := h.2 μ
  exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨p, p0, e⟩)⟩, rfl⟩
omit [Fintype σ] in
theorem w681340 {G : MvPolynomial σ w340002} (h : v071449 R (map (algebraMap w340002 ℂ) G)) : v071449 R G :=
  ⟨by simpa only [totalDegree, support_map_of_injective G (algebraMap w340002 ℂ).injective] using h.1,
    fun μ => K.w891315.w661304 (algebraMap w340002 ℂ) (coeff_map (algebraMap w340002 ℂ) G μ ▸ h.2 μ)⟩
theorem v964276 (b : w524132 R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ ℂ} (p : v071449 R P) (P0 : P ≠ 0) (d : Q ∣ P) {μ} (e : Q.coeff μ = 1) :
    v071449 (A 4 R) Q := by
  classical
  have : w219439 (w407511 b) (Fintype.card σ) 0 := ⟨n⟩
  have := v921748.w130823 (s := w407511 b) p
  have q := w063568 ((totalDegree_le_of_dvd_of_isDomain d P0).trans p.1)
  obtain ⟨μ, rfl⟩ : μ ∈ range (w097175 : w463224 σ R → _) := by_contra fun z => one_ne_zero (e.symm.trans (q ▸ w137568 _ z))
  obtain ⟨Q', rfl⟩ := d
  have w379032 : {c : w463224 σ R → ℂ | (w855738 c).coeff (w097175 μ) = 1 ∧ w855738 c ∣ Q * Q'}.Finite :=
    (w652045 P0 (w097175 μ)).preimage (f := w855738) fun c _ c' _ z => funext fun m => by rw [← w873893 c, z, w873893]
  have w := (v783589.w180934 Unit (w463224 σ R → ℂ) _ (w427540 b) (Nat.zero_le _) (w294069 b _) (fun _ u => u.2 μ = 1 ∧ ∃ c : w463224 σ R → ℂ, ∀ w : σ → ℂ,
    eval w (w855738 u.2) * eval w (w855738 c) = eval w (Q * Q')) (w078961 b) () () (fun m => Q.coeff (w097175 m)) ⟨e, fun m => Q'.coeff (w097175 m), fun w => by
      rw [q, w063568 ((totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ rfl) P0).trans p.1), map_mul]⟩).2
    (by
      refine w379032.countable.mono ?_
      rintro c ⟨u, c', v⟩
      exact ⟨(w873893 c μ).trans u, w855738 c', MvPolynomial.funext fun w => by rw [← v, ← map_mul]⟩)
  exact q ▸ w584807 (fun m => small b (w294069 b _) w.1 (m, ())) ((w294069 b _).trans (w480044 3 _))
section
variable (b : w524132 R) (n : Fintype.card κ ≤ R) {V : (κ → ℂ) → Prop} (hV : w671894 R V)
include b n hV
theorem v597811 : (w671894 (A 1 R) fun p : Unit × (κ → ℂ) => V p.2) ∧ v811181 ℂ (κ → ℂ) ≤ A 1 R := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (w673381.v376620 (s := w407511 b) hV).comp
  exact ⟨w078961 b, w294069 b _⟩
variable (l : r ≤ R)
include l
theorem v560712 : (w671894 (A 1 R) fun p : Matrix (Fin r) κ ℂ × (Fin r → ℂ) => ∃ w, V w ∧ p.2 = p.1 *ᵥ w) ∧ v811181 ℂ (Matrix (Fin r) κ ℂ) ≤ A 1 R := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 b) r 0 := ⟨l⟩
  have := (w673381.v376620 (s := w407511 b) hV).comp
  exact ⟨w078961 b, w294069 b _⟩
theorem v720774 {g : (κ → ℂ) × ℂ → ℂ} (h : w704041 ℂ R g) {π : Matrix (Fin r) κ ℤ} (s : ∀ b i, |π b i| ≤ R) : (w671894 (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ p.1 = π.map (Int.cast : ℤ → ℂ) *ᵥ w ∧ g (w, p.2) = 0 ∧ ∃ t, ¬ g (w, t) = 0) ∧ v811181 ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 b) r 0 := ⟨l⟩
  have : ∀ x y, w219439 (w407511 b) (π x y).natAbs 0 := fun x y => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s x y))⟩
  have := (w673381.v376620 (s := w407511 b) hV).comp
  have := (v921748.v376620 (s := w407511 b) h).comp
  exact ⟨w078961 b, w294069 b _⟩
omit hV in
theorem v922245 {V : (κ → ℂ) × (Option (Fin r) → ℂ) → Prop} (hV : w671894 R V) : (w671894 (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ w.2 none = p.2 ∧ ∀ b, w.2 (some b) = p.1 b) ∧ v811181 ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 b) r 0 := ⟨l⟩
  have := (w673381.v376620 (s := w407511 b) hV).comp
  exact ⟨w078961 b, w294069 b _⟩
end

variable {T : w534253} (m : T.w558391) {π : Matrix (Fin r) m.κ ℤ} {x : Fin r → T.R}
theorem w001567 : w660895 := w399838.K.w415322.w001567 v783589.w735293 v783589.w397363 v783589.w761550 v783589.w303121 v783589.w180934
omit [Fintype σ] in
theorem w201548 (y : T.X) (u : σ → T.R) (G : MvPolynomial σ w340002) :
    aeval (fun i => T.ev y (u i)) (map (algebraMap w340002 ℂ) G) = T.ev y (aeval u G) :=
  (aeval_map_algebraMap ℂ _ G).trans (comp_aeval_apply u (T.ev y) G).symm
theorem w284150 (π : Matrix (Fin r) m.κ ℤ) (y : T.X) :
    (fun b => T.ev y ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ w594299 m y := funext fun b => by
  simp [mulVec, dotProduct, w594299]
theorem w995679 (f : T.R) : IsIntegral (adjoin w340002 (range m.z)) f :=
  (m.w159352 f).map_of_comp_eq (Subring.inclusion (m.w349825 (S := (adjoin w340002 (range m.z)).toSubring)
    (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => subset_adjoin ⟨i, rfl⟩)) (RingHom.id _) rfl
theorem w216839 {S : Subalgebra w340002 T.R} (h : ∀ i, IsIntegral S (m.z i)) (f : T.R) : IsIntegral S f :=
  w947351 (fun _ u => adjoin_le (S := (integralClosure _ T.R).restrictScalars w340002) (range_subset_iff.2 h) u) (w995679 m f)
include m in
theorem gen : ∃ ξ : T.X, v893965 ξ := by
  have : Countable w340002 := ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u).to_subtype
  have : Algebra.FiniteType w340002 (adjoin w340002 (range m.z)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  obtain ⟨φ, i⟩ := K.R.w744033 (k := w340002) (B := adjoin w340002 (range m.z))
  obtain ⟨y, -⟩ := w858269.w421220 m
  obtain ⟨c, u, v⟩ := ((m.w715738 _).1 ⟨y, rfl⟩).1
  let ζ : m.κ → adjoin w340002 (range m.z) := fun i => ⟨_, subset_adjoin ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial m.κ w340002, (aeval ζ P).1 = aeval m.z P := comp_aeval_apply ζ (Subalgebra.val _)
  obtain ⟨ξ, q⟩ := (m.w715738 fun i => φ (ζ i)).2 ⟨⟨c, u, fun j a z => v j a ((congrArg (fun t => T.ev y t.1)
    ((map_eq_zero_iff φ i).1 z)).trans (map_zero _))⟩, fun P z => by
      rw [← comp_aeval_apply, show aeval ζ P = 0 from Subtype.ext ((e P).trans z), map_zero]⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => by_contra fun w085608 => ?_⟩
  obtain ⟨⟨_, a⟩, a0, t, w⟩ := (w995679 m f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero w085608)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval w340002 m.z).le a
  refine a0 ((Subtype.ext (e P)).symm.trans ((map_eq_zero_iff φ i).1 ?_))
  rw [comp_aeval_apply, q, ← comp_aeval_apply, show aeval m.z P = f * t from w, map_mul, z, zero_mul]
variable {m}
theorem w728979 (a : AlgebraicIndependent w340002 x) (c : ∀ i, IsIntegral (adjoin w340002 (range x)) (m.z i)) (f : T.R) :
    (aeval (R := w340002) x).toRingHom.IsIntegralElem f :=
  letI := (aeval (R := w340002) x).toRingHom.toAlgebra
  (w216839 m c f).map_of_comp_eq a.aevalEquiv.symm.toRingEquiv.toRingHom (RingHom.id _) (RingHom.ext fun u =>
    (a.algebraMap_aevalEquiv _).symm.trans (congrArg _ (a.aevalEquiv.apply_symm_apply u)))
theorem v892529 {f : T.R} (i : (aeval (R := w340002) x).toRingHom.IsIntegralElem f) (a : Fin r → ℂ) :
    {c | ∃ y, (fun b => T.ev y (x b)) = a ∧ c = T.ev y f}.Finite := by
  obtain ⟨q, w087246, w105579⟩ := i
  refine (Polynomial.finite_setOf_isRoot (w087246.map (aeval (R := w340002) a).toRingHom).ne_zero).subset ?_
  rintro _ ⟨y, rfl, rfl⟩
  rw [← comp_aeval]
  exact (Polynomial.eval_map _ _).trans ((Polynomial.hom_eval₂ _ _ (T.ev y).toRingHom _).symm.trans
    ((congrArg (T.ev y) w105579).trans (map_zero _)))
theorem v182749 (b : w524132 R) (l : r ≤ R) (a : AlgebraicIndependent w340002 x) (i : ∀ f, (aeval (R := w340002) x).toRingHom.IsIntegralElem f) (f : T.R) {ξ}
    (G : v893965 ξ) (h : w816339 ℂ (A 2 (A 1 R)) (fun b => T.ev ξ (x b)) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) w340002), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, v071449 (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[w340002] T.R) f = 0 := by
  let := (aeval (R := w340002) x).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin r) w340002) T.R).2 a
  replace i : ∀ f : T.R, IsIntegral (MvPolynomial (Fin r) w340002) f := i
  obtain ⟨P, p, e, t, e'⟩ := h ()
  have : w219439 (w407511 b) r 0 := ⟨l⟩
  have w462446 : w524132 (A 2 (A 1 R)) := w427540 (w427540 b)
  have n1 : Fintype.card (Option (Fin r)) ≤ A 2 (A 1 R) := (w294069 b _).trans (w480044 2 _)
  have p' := w172116 (w012922 (τ := (Fin r × Unit) ⊕ Unit) n1 ((w294069 b _).trans (w480044 2 _)) (K.P.v224196 w462446)
    (f := fun j => X (j.elim (some ·.1) fun _ => none)) (fun _ => w913296 (K.P.v224196 w462446) _) p) (w461592 w462446)
  have v : ∀ t, aeval (fun o : Option _ => o.elim t fun b => T.ev ξ (x b)) (bind₁ (fun j : (Fin r × Unit) ⊕ Unit =>
      X (j.elim (some ·.1) fun _ => none)) P) = ev (fun b => T.ev ξ (x b), t) P := fun t => (aeval_bind₁ _ _ _).trans
    (congrArg (eval · P) (funext (Sum.rec (fun _ => aeval_X _ _) fun _ => aeval_X _ _)))
  obtain ⟨H, w239445⟩ := lift p'
  rw [← w239445] at p' v
  have d : minpoly (MvPolynomial (Fin r) w340002) f ∣ optionEquivLeft w340002 _ H := minpoly.isIntegrallyClosed_dvd (i f) (by
    have := (w201548 ξ (fun o : Option _ => o.elim f x) H).symm.trans ((congrArg (aeval · _)
      (funext (Option.rec rfl fun _ => rfl))).trans ((v _).trans e))
    refine Eq.trans ?_ ((map_eq_zero_iff _ G).1 this)
    exact RingHom.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom (aeval (R := w340002) x).toRingHom f).comp
      (optionEquivLeft w340002 (Fin r)).toRingEquiv.toRingHom) (g := (aeval (R := w340002) fun o : Option _ => o.elim f x).toRingHom)
      (by simp) (Option.rec (by simp) (by simp))) H)
  obtain ⟨Q, w137746⟩ := (optionEquivLeft w340002 (Fin r)).surjective (minpoly (MvPolynomial (Fin r) w340002) f)
  have s : v071449 (A 8 R) Q := w681340 (v964276 (w427540 w462446) (n1.trans (w480044 1 _)) p' (fun z => e' (by rw [← v, z, map_zero]))
    (_root_.map_dvd _ ((map_dvd_iff (optionEquivLeft w340002 (Fin r))).1 (w137746 ▸ d))) (by
      rw [coeff_map, ← optionEquivLeft_coeff_coeff w340002 Q _ 0, w137746, (minpoly.monic (i f)).coeff_natDegree]; simp))
  refine ⟨_, minpoly.monic (i f), minpoly.irreducible (i f), ?_, fun j => ?_, minpoly.aeval _ f⟩ <;> rw [← w137746]
  · exact (natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans s.1)
  · exact ⟨(totalDegree_coeff_optionEquivLeft_le _ _ Q j).trans s.1, fun μ => (optionEquivLeft_coeff_coeff w340002 Q j μ).symm ▸ s.2 _⟩
variable (b : w524132 R) (n : Fintype.card m.κ ≤ R) (hV : w671894 R (· ∈ range (w594299 m)))
include b n hV
theorem w526003 (l : r ≤ R) (N : w237649 m R π x) (f : T.R) {ξ} (G : v893965 ξ) (h : w816339 ℂ R (w594299 m ξ) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) w340002), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, v071449 (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[w340002] T.R) f = 0 := by
  have i := w728979 N.ind N.int
  have ex : ∀ y, (fun b => T.ev y (x b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ w594299 m y := fun y => by rw [N.eq]; exact w284150 m π y
  obtain ⟨P, p, e, t⟩ := h ()
  obtain ⟨c1, c2⟩ := v720774 b n hV l (g := fun a => ev a P) (fun _ => ⟨P, p, fun _ => rfl⟩) N.sz
  exact v182749 b l N.ind i f G ((v783589.w180934 _ _ _ (w427540 b) c2 (w294069 b _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
      ⟨_, ⟨ξ, rfl⟩, ex ξ, e, t⟩).2 (by
    obtain ⟨o, -, -, w802905⟩ := K.R.opt P
    obtain ⟨ρ, w538570⟩ : ∃ ρ : (m.κ → ℂ) → Polynomial ℂ, ∀ w t, (ρ w).eval t = ev (w, t) P := ⟨_, fun w t => ((Polynomial.eval_map _ _).trans
      (w802905 ℂ w t)).trans (congrArg (eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))⟩
    refine (((Finite.pi' fun j => v892529 (i (m.z j)) fun b => T.ev ξ (x b)).biUnion fun w _ => (ρ w).roots.finite_toSet).subset ?_).countable
    rintro c ⟨_, ⟨y, rfl⟩, u, v, s, v'⟩
    exact mem_biUnion (x := w594299 m y) (fun j => ⟨y, (ex y).trans u.symm, rfl⟩) ((Polynomial.mem_roots fun z =>
      v' (by rw [← w538570, z, Polynomial.eval_zero])).2 ((w538570 _ _).trans v)))).1
theorem w600536 : ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _), T.n + 1 ≤ R ∧ w237649 m (A 6 R) π x := by
  have w337609 : ∀ {r} (π : Fin r → m.κ → ℤ), (fun b => ∑ i, π b i • m.z i) = (of π).map (Int.cast : ℤ → T.R) *ᵥ m.z := fun π =>
    funext fun b => Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _
  obtain ⟨r, π, s, a, c⟩ := w011672 (k := w340002) (n := A 5 R) m.z fun r l π h => by
    obtain ⟨c1, c2⟩ := v560712 b n hV (l.trans n)
    have I := ((w001567 _ _ _ _ ((of π).map Int.cast) (w427540 b) c2 ((Fintype.card_fin r).trans_le ((l.trans n).trans (w480044 1 R))) c1).2 _
      (mem_insert _ _)).1
    rw [w337609] at h ⊢
    by_contra z
    refine h (algebraicIndependent_iff.2 fun P u => (map_eq_zero_iff _ (map_injective _ (algebraMap w340002 ℂ).injective)).1
      ((I.trans (Ideal.span_eq_bot.2 fun g v => by_contra fun w586492 => z ((w566004 T.ev T.ind w586492 fun y =>
        v.1 _ ⟨_, ⟨y, rfl⟩, w284150 m _ y⟩).imp fun _ w => ⟨w.1, w.2.1.trans v.2, w.2.2⟩))).le ?_))
    rintro w ⟨_, ⟨y, rfl⟩, e⟩
    rw [show w = _ from e.trans (w284150 m (of π) y).symm, w201548, u, map_zero]
  obtain ⟨π₀, h⟩ := w265628 m
  obtain ⟨-, a₀, c₀⟩ := h _ rfl
  obtain rfl : r = T.n + 1 := le_antisymm (v728609 a fun _ => (w216839 m c₀ _).isAlgebraic) (v728609 a₀ fun _ => (w216839 m c _).isAlgebraic)
  have w623347 : w524132 (A 5 R) := w427540 b
  have : w219439 (w407511 w623347) (Fintype.card m.κ) 0 := ⟨n.trans (w480044 5 R)⟩
  refine ⟨of π, _, le_trans (v728609 (x := m.z ∘ (Fintype.equivFin _).symm) a fun _ => ?_) n,
    fun i j => (s i j).trans (Int.ofNat_le.2 (w294069 w623347 _)), w337609 π, a, c⟩
  rw [EquivLike.range_comp]
  exact (w995679 m _).isAlgebraic
omit b n hV
variable {F : ℕ → ℕ} (g : w265480 F)
include g
theorem w341123 : w087819 (w399838.w733626 F) := fun _ _ R h _ _ _ l N f _ G t => (w526003 h.1 h.2.1 h.2.2.2.2.2 l N f G t).imp fun _ u =>
  ⟨u.1, u.2.1, u.2.2.1.trans (w349825 g (by omega) R), fun i => w172116 (u.2.2.2.1 i) (w349825 g (by omega) R), u.2.2.2.2⟩
theorem w609824 (w779923 : w447751 F) : w730034 (w399838.w733626 F) := fun T m R ⟨b, n, w456038, w475049, w303567, hV⟩ x f s a c t => by
  obtain ⟨ξ, G⟩ := gen m
  have u : ∀ R, R ≤ F R := fun R => (w480044 9 R).trans (g.le R)
  have : w219439 (w407511 b) T.n 0 := ⟨w475049⟩
  have l : Fintype.card (Option (Fin (T.n + 1))) ≤ F R := (w294069 b _).trans (w349825 g (n := 1) (by omega) R)
  have h := w779923 T m _ ⟨b.trans (u R), n.trans (u R), w456038.trans (u R), w475049.trans (u R), w303567.trans (u R), K.P.w377051 hV (u R)⟩ _
    (fun o : Option _ => o.elim f x) l fun o => (show v785579 m R (o.elim f x) from o.rec t s).imp fun _ q =>
      ⟨q.1, q.2.1.trans (u R), fun i => (q.2.2.1 i).imp fun _ p => ⟨w172116 p.1 (u R), p.2⟩, q.2.2.2⟩
  have w583709 : w524132 (F (F R)) := (b.trans (u R)).trans (u _)
  have w079641 : T.n + 1 ≤ F (F R) := ((Nat.le_succ _).trans (by simpa using l)).trans (u _)
  have i := w728979 a c
  obtain ⟨c1, c2⟩ := v922245 w583709 ((n.trans (u R)).trans (u _)) w079641 h
  have e := (w349825 g (j := 8) (n := 97) (by omega) (F (F R))).trans_eq (Function.iterate_add_apply F 97 2 R).symm
  exact (v182749 w583709 w079641 a i f G ((v783589.w180934 _ _ _ (w427540 w583709) c2 (w294069 w583709 _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
    ⟨_, ⟨ξ, rfl⟩, rfl, fun _ => rfl⟩).2 (by
      refine (v892529 (i f) fun b => T.ev ξ (x b)).countable.mono ?_
      rintro _ ⟨_, ⟨y, rfl⟩, v, w⟩
      exact ⟨y, funext w, v.symm⟩)).1).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1.trans e, fun i => w172116 (q.2.2.2.1 i) e, q.2.2.2.2⟩
theorem w401728 : w140729 (w399838.w733626 F) := fun T m R ⟨b, n, _, _, _, hV⟩ => by
  classical
  obtain ⟨π, x, l, N⟩ := w600536 b n hV
  obtain ⟨ξ, G⟩ := gen m
  have := IsIntegrallyClosed.of_equiv N.ind.aevalEquiv.toRingEquiv
  have := charZero_of_injective_algebraMap (algebraMap w340002 (adjoin w340002 (range x))).injective
  have u := w480044 6 R
  obtain ⟨s, h⟩ := v418731 (n := A 14 R) m.z N.int fun i => by
    obtain ⟨Q, w087246, -, w105579, -, w358612⟩ := w526003 (w427540 b) (n.trans u) (K.P.w377051 hV u) (l.trans u) N (m.z i) G (w621070 (R := A 5 R) (w427540 b)
      (n.trans (w480044 5 R)) (w913296 (K.P.v224196 (w427540 b)) i) (w907492 (w511838 (c := 1) (Int.ofNat_le.2 (K.P.v224196 (k := 1) (w427540 b))) (K.P.v224196 (w427540 b))))
      (by simp) (by simp [w594299]))
    refine ⟨_, (w087246.map N.ind.aevalEquiv.toRingEquiv.toRingHom).ne_zero, Polynomial.natDegree_map_le.trans w105579,
      (Polynomial.eval₂_map _ _ _).trans (Eq.trans ?_ w358612)⟩
    exact congrArg (Q.eval₂ · _) (RingHom.ext N.ind.algebraMap_aevalEquiv)
  have w623347 : w524132 (A 14 R) := w427540 b
  have : w219439 (w407511 w623347) (Fintype.card m.κ) 0 := ⟨n.trans (w480044 14 R)⟩
  exact ⟨π, x, s, ⟨fun i j => (N.sz i j).trans (Int.ofNat_le.2 (w349825 g (by omega) R)), N.eq, N.ind, N.int⟩, fun i =>
    ⟨(h i).1.trans (Int.ofNat_le.2 ((w294069 w623347 _).trans (w617383.trans_le (w349825 g (by omega) R)))), (h i).2⟩⟩
theorem w014701 : w273120 (w399838.w733626 F) := fun T m R M => by
  obtain ⟨π, x, s, ⟨p, rfl, a, c⟩, h⟩ := w401728 g T m R M
  obtain ⟨b, n, -, -, -, hV⟩ := M
  obtain ⟨c1, c2⟩ := v597811 b n hV
  obtain ⟨ξ, G⟩ := gen m
  refine ⟨le_antisymm (fun P u => K.R.w230921 (L := ℂ) ((((w001567 _ _ _ _ () (w427540 b) (Nat.zero_le _) (n.trans (w480044 1 R)) c1).2 _
    (mem_insert _ _)).2 nofun).trans_le (Ideal.span_mono fun f v => ?_) ?_)) (Ideal.span_le.2 fun _ => And.right), ⟨ξ, G⟩, ?_, π, s,
      fun i => ⟨(h i).1, fun j => p j i⟩, a, fun i => ⟨c i, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := lift v.2
    exact ⟨f, ⟨w172116 (w681340 v.2) (w617383.trans_le (w349825 g (by omega) R)), w558381 fun y => (w201548 y _ f).symm.trans (v.1 _ ⟨y, rfl⟩)⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact (w201548 y _ P).trans ((congrArg _ u).trans (map_zero _))
  · obtain ⟨_, ⟨y, rfl⟩, t⟩ := (v783589.w180934 _ _ _ (w427540 b) (Nat.zero_le _) c2 _ c1 () () _ ⟨ξ, rfl⟩).1
    exact ⟨y, fun j => w758391 (small b c2 t j) (w349825 g (by omega) R)⟩
  have k := (h i).2
  have := IsIntegrallyClosed.of_equiv a.aevalEquiv.toRingEquiv
  have i' := w216839 m c
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  generalize ∑ i, s i • m.z i = y at *
  have := charZero_of_injective_algebraMap (algebraMap w340002 (adjoin w340002 (range x))).injective
  obtain ⟨t, t1, d, d0, e⟩ := (i' _).isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero fun z =>
    (Polynomial.degree_derivative_lt (minpoly.ne_zero (i' y))).not_ge (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero
      (fun w => (minpoly.natDegree_pos (i' y)).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero w)) z))
  refine ⟨d.1, d.2, fun z => d0 (Subtype.ext z), ?_⟩
  rw [← union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin, ← show _ = d.1 from e, mul_right_comm]
  exact mul_mem k (adjoin_le (singleton_subset_iff.2 (Polynomial.aeval_mem_adjoin_singleton _ y)) t1)

end w399838.M.w891315
