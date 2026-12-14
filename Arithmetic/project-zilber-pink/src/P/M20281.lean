import P.M80438
import P.M95755
import P.M89135
import P.M51349

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.M.w182571
open w581521 w581521.w397618.w534253 w399838.K w399838.K.R w399838.K.P w060607 MvPolynomial Function
open w397618 (w534253)
variable {T : w534253} {m : T.w558391} {R n j : ℕ} {f : T.R} {F : ℕ → ℕ}
theorem w001567 : w660895 := w415322.w001567 v783589.w735293 v783589.w397363 v783589.w761550 v783589.w303121 v783589.w180934
theorem w164053 (g : w265480 F) (R j : ℕ) (h : j ≤ 891 := by omega) : A j R ≤ w733626 F R := w349825 g (n := 99) h R
theorem w804360 (x : T.X) (P : MvPolynomial m.κ w340002) : aeval (w594299 m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply ..).symm
theorem w871686 (h : w467740 m n f) (l : n ≤ R) : w467740 m R f := h.imp fun _ q => ⟨w172116 q.1 l, q.2⟩
theorem w984465 (h : v785579 m n f) (l : n ≤ R) : v785579 m R f := h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => w871686 (q.2.2.1 i) l, q.2.2.2⟩
theorem w769286 (h : v132643 m n) (l : n ≤ R) : v132643 m R :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, w377051 h.2.2.2.2.2 l⟩
theorem w348710 (h : v132643 m R) (j : ℕ) : v132643 m (A j R) := w769286 h (w480044 j le_rfl)
theorem w784564 : f ∈ T.v062926 m.Γ ↔ ∃ P : MvPolynomial m.κ w340002, aeval m.z P = f := by rw [m.full, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem w384715 {Q : Polynomial T.R} {p : MvPolynomial m.κ w340002 → Prop} (h : ∀ i, ∃ P, p P ∧ Q.coeff i = aeval m.z P) (z : p 0) :
    ∃ q : Polynomial (MvPolynomial m.κ w340002), q.natDegree ≤ Q.natDegree ∧ (∀ i, p (q.coeff i)) ∧ q.map (aeval m.z : _ →ₐ[w340002] T.R).toRingHom = Q := by
  choose P a e using h
  have : ∀ i, (∑ i ∈ Q.support, Polynomial.monomial i (P i)).coeff i = if i ∈ Q.support then P i else 0 := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (this i).trans (if_neg fun o => (Polynomial.le_natDegree_of_mem_supp i o).not_gt l),
    fun i => ?_, Polynomial.ext fun i => ?_⟩
  · rw [this]; split_ifs; exacts [a i, z]
  · rw [Polynomial.coeff_map, this]; split_ifs with o; exacts [(e i).symm, (map_zero _).trans (Polynomial.notMem_support_iff.1 o).symm]
theorem w106151 {σ : Type} (h : 1 ≤ n) : v071449 n (0 : MvPolynomial σ w340002) := C_0 (σ := σ) (R := w340002) ▸ w907492 (w031921 h)
theorem w597151 {L : Type} [CommRing L] [Nontrivial L] [Algebra w340002 L] (h : v785579 m n f) (ψ : T.R →ₐ[w340002] L) : w765278 n (ψ ∘ m.z) (ψ f) := by
  obtain ⟨Q, a, d, c, e⟩ := h
  obtain ⟨q, d', c', rfl⟩ := w384715 c (w106151 ((c 0).elim fun _ u => w008539 (u.1.2 0)))
  exact ⟨q, d'.trans d, c', ((w288109 ..).1 f).trans ((congrArg ψ ((Polynomial.eval₂_eq_eval_map _).trans e)).trans (map_zero ψ)),
    (w288109 ..).2.trans_ne (a.map _).ne_zero⟩
theorem w067910 (m : T.w558391) : ∃ ξ : T.X, v893965 ξ := by
  have : Algebra.FiniteType w340002 (aeval m.z : _ →ₐ[w340002] T.R).range := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  obtain ⟨φ, i⟩ := w744033 (k := w340002) (B := (aeval m.z : _ →ₐ[w340002] T.R).range)
  obtain ⟨w, e⟩ : ∃ w : m.κ → ℂ, ∀ P : MvPolynomial m.κ w340002, aeval w P = 0 ↔ aeval m.z P = 0 := ⟨_, fun P => by
    rw [← aeval_unique (φ.comp (aeval m.z).rangeRestrict)]; exact (map_eq_zero_iff φ i).trans Subtype.ext_iff⟩
  obtain ⟨x, -⟩ := not_forall.1 (mt w766155 T.w450665.1)
  obtain ⟨c, u, v⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  obtain ⟨ξ, rfl⟩ := (m.w715738 w).2 ⟨⟨c, u, fun l y o => v l y (by
    have := (e (X l)).1 (by rwa [aeval_X]); rw [aeval_X] at this; rw [this, map_zero])⟩, fun P => (e P).2⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => ?_⟩
  obtain ⟨Q, a, b, c⟩ := m.v294300 f
  obtain ⟨q, -, -, rfl⟩ := w384715 (p := fun _ => True) (fun i => (w784564.1 (c i).1).imp fun _ y => ⟨trivial, y.symm⟩) trivial
  simpa using w084031 (T.ev ξ) (θ := fun _ : Unit => f) (fun P => (e P).1) (fun _ => ⟨q, (Polynomial.eval₂_eq_eval_map _).trans b,
    (w288109 ..).2.trans_ne (a.map _).ne_zero⟩) (X (.inr ())) (by simpa using z)
theorem w777971 {P : MvPolynomial m.κ w340002} (h : P.IsHomogeneous j) : T.v593690 j (aeval m.z P) := fun s x => by
  simp only [← w804360, show w594299 m (s • x) = s.1 • w594299 m x from funext fun i => (m.w617143 i s x).trans (by rw [pow_one]; rfl)]
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 y), Finsupp.weight_eq_sum,
    Pi.one_apply, mul_one, mul_left_comm]
theorem w091797 (P : MvPolynomial m.κ w340002) (j : ℕ) : (T.w868153 (aeval m.z P)).coeff j = aeval m.z (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, w929262 (w777971 (homogeneousComponent_isHomogeneous _ P)), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with o
  exacts [rfl, by rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]]
theorem w159508 (h : w765278 n m.z f) : (T.w868153 f).natDegree ≤ n := by
  obtain ⟨p, -, c, e, o⟩ := (w976964 (ψ := T.w868153) (LeftInverse.injective w858263)).2 h
  refine w076410 o (fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l y => ?_) ((Polynomial.eval₂_eq_eval_map _).symm.trans e)
  rw [Polynomial.coeff_map, show (aeval (T.w868153 ∘ m.z) : _ →ₐ[w340002] _).toRingHom (p.coeff i) = _ from (comp_aeval_apply ..).symm, w091797,
    homogeneousComponent_eq_zero _ _ ((c i).1.trans_lt y), map_zero]
theorem w113633 (h : w467740 m R f) : Ab R fun _ V => f ∈ m.A V ⊤ := fun p a b V v => by
  obtain ⟨P, s, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (m.w320738 ((v783589.w085240 R _ (w174985 (algebraMap w340002 ℂ) (s.2 d))).2.2.2.2.2.1 p a b V v))
    (prod_mem fun i _ => pow_mem (m.w643224 V i) _)
theorem w115540 (h : v785579 m R f) : Ab R fun _ V => f ∈ m.B V ⊥ := fun p a b V v => let ⟨_, q, _, c, e⟩ := h
  m.w708764.2 ⟨fun g y => by rw [Subgroup.mem_bot.1 y, map_one]; rfl, v974137.T.w568820 _ q (fun i => w113633 (c i) p a b V v) e⟩
theorem w025910 (h : w765278 n m.z f) : ∃ s : Finset T.R, f ∈ s ∧ s.card ≤ n ∧ (∀ r ∈ s, w765278 n m.z r) ∧ ∀ g ∈ m.Γ, ∀ r, T.ρ g r ∈ s ↔ r ∈ s := by
  classical
  obtain ⟨p, d, c, e, o⟩ := h
  have u : ∀ r, r ∈ (p.map (aeval m.z : _ →ₐ[w340002] T.R).toRingHom).roots.toFinset ↔ p.eval₂ (aeval m.z : _ →ₐ[w340002] T.R) r = 0 := fun r => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots o, Polynomial.eval₂_eq_eval_map]; rfl
  refine ⟨_, (u f).2 e, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans d)),
    fun r y => ⟨p, d, c, (u r).1 y, o⟩, fun g y r => ?_⟩
  have := (w288109 (T.ρ g).toAlgHom m.z p).1 r
  rw [show (T.ρ g).toAlgHom ∘ m.z = m.z from funext fun i => m.w053239 i g y] at this
  rw [u, u]
  exact (Eq.congr_left this).trans (map_eq_zero_iff _ (T.ρ g).injective)
theorem w441847 (h : w765278 n m.z f) : ∃ A, w243304.v080436 m A ∧ f ∈ T.v062926 A ∧ A.relIndex m.Γ ∣ n.factorial := by
  classical
  obtain ⟨s, a, d, -, e⟩ := w025910 h
  let φ : m.Γ →* Equiv.Perm s := MonoidHom.toHomPerm ⟨⟨fun g r => ⟨T.ρ g r, (e g g.2 r).2 r.2⟩, funext fun r => Subtype.ext (by simp; rfl)⟩,
    fun g g' => funext fun r => Subtype.ext (w735624 ..)⟩
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective _
  obtain ⟨B, l, fx⟩ := m.w668241 fun r : s => r.1
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up B l.op).1 _ fun g y => ⟨⟨g, l.le y⟩, Equiv.ext fun r => Subtype.ext (fx r g y), rfl⟩,
    Subgroup.map_subtype_le _, k.symm ▸ φ.normal_ker⟩, ?_, ?_⟩
  · rintro _ ⟨g, y, rfl⟩
    exact congrArg Subtype.val (Equiv.congr_fun y ⟨f, a⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker]
    exact (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]; exact Nat.factorial_dvd_factorial d)
theorem w168202 {σ τ : Type} [Fintype σ] [Fintype τ] (b : w524132 R) (s : Fintype.card σ ≤ R) (t : Fintype.card τ ≤ R) {a : σ → ℂ} {c : τ → ℂ}
    (h : ∀ x, w816339 ℂ R a (c x)) (k : ℕ) : w765278 (A 18 R) a (∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -c x) := by
  have : w219439 (w975141 b) _ 0 := ⟨s⟩
  have : w219439 (w975141 b) _ 0 := ⟨t⟩
  have : w219439 (w975141 b) (Fintype.card (Finset τ)) 1 := ⟨Fintype.card_finset.trans_le (o097893 (w975141 b) _ 1)⟩
  exact w797135 (w787532 b (v534279 s) (v534279 t) (o097893 (w975141 b) _ 0) (f := fun w => ∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -w.2 x) (v132842 (w975141 b) 8)
    fun x => h x.1 ()) ()
variable (h : v132643 m R)
include h
section
variable {ι : Type} [Fintype ι] {u : ι → T.R} (c : Fintype.card ι ≤ R) (r : ∀ i, w765278 R m.z (u i))
include c r
theorem rel (P : MvPolynomial (m.κ ⊕ ι) w340002) (z : aeval (Sum.elim m.z u) P = 0) :
    P ∈ Ideal.span {Q | v071449 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} := by
  obtain ⟨ξ, g⟩ := w067910 m
  have e : ∀ P : MvPolynomial _ w340002, aeval (Sum.elim (w594299 m ξ) (T.ev ξ ∘ u)) P = 0 ↔ aeval (Sum.elim m.z u) P = 0 := fun P => by
    rw [← map_eq_zero_iff _ g, comp_aeval_apply]; exact Eq.congr_left (congrArg (aeval · P) (Sum.comp_elim ..).symm)
  have := v807956 h.1 h.2.1 w001567 c h.2.2.2.2.2 (a := w594299 m ξ) (c := T.ev ξ ∘ u) ⟨ξ, rfl⟩ (by
    rintro _ ⟨x, rfl⟩ P y; rw [w804360, map_eq_zero_iff _ g] at y; rw [w804360, y, map_zero]) (fun i => (w976964 g).2 (r i)) P ((e P).2 z)
  exact Ideal.span_mono (fun Q q => And.intro q.1 ((e Q).1 q.2)) this
theorem w952024 : w671894 (A 25 R) (· ∈ Set.range fun x => (w594299 m x, fun i => T.ev x (u i))) := by
  have b := h.1
  have : w219439 (w975141 b) _ 0 := ⟨h.2.1⟩
  have : w219439 (w975141 b) _ 0 := ⟨c⟩
  have := (w673381.v376620 (s := w975141 b) h.2.2.2.2.2).comp
  have := fun Q : {Q : MvPolynomial _ w340002 // v071449 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} => (v921748.v376620 (s := w975141 b) (w144515 Q.2.1)).comp
  have : w671894 (A 25 R) fun w : (m.κ → ℂ) × (ι → ℂ) => w.1 ∈ Set.range (w594299 m) ∧
    ∀ Q : {Q : MvPolynomial _ w340002 // v071449 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0}, aeval (Sum.elim w.1 w.2) Q.1 = 0 := w946645 (w975141 b) 25
  refine (congrArg _ (funext fun w => propext ⟨?_, fun ⟨⟨x, y⟩, v⟩ => ?_⟩)).mpr this
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, fun Q => (congrArg (aeval · Q.1) (Sum.comp_elim (T.ev x) ..).symm).trans ((comp_aeval_apply ..).symm.trans
      ((congrArg _ Q.2.2).trans (map_zero _)))⟩
  obtain ⟨B, l, fx⟩ := m.w668241 u
  obtain ⟨x', e⟩ := m.w809121 (aeval (Sum.elim m.z u)) (aeval (Sum.elim w.1 w.2)) l.op (fun P => (Algebra.adjoin_le (S := w409063 B) (by
    rintro _ ⟨i | i, rfl⟩; exacts [fun g a => m.w053239 i g (l.le a), fx i])) ((Algebra.adjoin_range_eq_range_aeval w340002 (Sum.elim m.z u)).ge ⟨P, rfl⟩))
      (fun P z => (Ideal.span_le (I := RingHom.ker (aeval (Sum.elim w.1 w.2) : _ →ₐ[w340002] ℂ))).2 (fun Q q => v ⟨Q, q⟩) (rel h c r P z)) (X ∘ .inl)
      (fun k => aeval_X _ _) (by simpa using ((m.w715738 _).1 ⟨x, y.symm⟩).1)
  exact ⟨x', Prod.ext (funext fun i => by simpa [w594299] using (e (X (.inl i))).symm) (funext fun i => by simpa using (e (X (.inr i))).symm)⟩
end
theorem w319156 (r : w765278 R m.z f) (a : f ∈ T.v062926 m.Γ) :
    ∃ P : MvPolynomial m.κ w340002, v071449 (A 46 R) P ∧ f = aeval m.z P ∧ ∀ j, T.v593690 j f → P.IsHomogeneous j := by
  have b := h.1
  have : w219439 (w975141 b) _ 0 := ⟨h.2.1⟩
  obtain ⟨P, e⟩ := w784564.1 a
  have e1 : f = aeval m.z (∑ j ∈ (T.w868153 f).support, homogeneousComponent j P) := by
    refine (w858263 f).symm.trans ?_
    rw [map_sum, Polynomial.eval_eq_sum]; simp only [one_pow, mul_one, ← w091797, e]; rfl
  have D := (w673381.v376620 (s := w975141 b) (w952024 h (u := fun _ : Unit => f) (o097893 (w975141 b) _ 0) fun _ => r)).comp _
    (fun w : (m.κ → ℂ) × ℂ => (w.1, fun _ => w.2)) _ (h' := .mk' (h' := .v361912))
  obtain ⟨Q, s, t, v⟩ := rep (w427540 b 27) (w480044 _ h.2.1) (w946645 (w975141 b) 27 (h := D)) (P := map (algebraMap w340002 ℂ) _) (w480044 _ ((Finset.sup_mono (support_map_subset ..)).trans
    ((totalDegree_finset_sum ..).trans (Finset.sup_le fun j y => (homogeneousComponent_isHomogeneous j P).totalDegree_le.trans
      ((Polynomial.le_natDegree_of_mem_supp j y).trans (w159508 r)))))) fun w ⟨x, y⟩ => by
        rw [← (Prod.ext_iff.1 y).1, eval_map, ← aeval_def, w804360, ← e1]; exact (congrFun (Prod.ext_iff.1 y).2 ()).symm
  refine ⟨Q, w172116 s (w617383 19 27 R).le, w652441 fun x => (v (_, _) ⟨x, rfl⟩).trans (w804360 ..), fun j d l y => IsHomogeneous.sum _ _ j (fun i o => ?_)
    (mem_support_iff.1 (support_map_subset _ _ (t (mem_support_iff.2 y))))⟩
  rw [w929262 d] at o
  exact Finset.mem_singleton.1 (Polynomial.support_monomial' _ _ o) ▸ homogeneousComponent_isHomogeneous _ P
theorem w482964 (r : w765278 R m.z f) : v785579 m (A 75 R) f := by
  classical
  obtain ⟨s, a, d, q, e⟩ := w025910 r
  obtain ⟨ξ, g⟩ := w067910 m
  replace d := (Fintype.card_coe s).trans_le d
  obtain ⟨Q, c⟩ : ∃ Q : Polynomial T.R, Q = ∏ x : s, (.X + .C (-x.1)) := ⟨_, rfl⟩
  have dg : Q.natDegree = Fintype.card s := by
    simp only [c, map_neg, ← sub_eq_add_neg]; exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card ..
  have fx : ∀ γ ∈ m.Γ, Q.map (T.ρ γ : T.R →+* T.R) = Q := fun γ y => by
    rw [c, Polynomial.map_prod]
    exact Fintype.prod_equiv ((T.ρ γ).toEquiv.subtypeEquiv fun x => (e γ y x).symm) _ _ fun x => by simp
  refine ⟨Q, c ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _, dg.trans_le (w480044 _ d),
    fun i => ?_, by rw [c, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨f, a⟩) (by simp)⟩
  obtain l | l := lt_or_ge (Fintype.card s) i
  · exact ⟨0, w106151 (v224196 (w427540 h.1 75)), (Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt l)).trans (map_zero _).symm⟩
  have k : w765278 (A 18 (A 11 R)) (T.ev ξ ∘ m.z) (T.ev ξ (Q.coeff i)) := by
    rw [c, Finset.prod_X_add_C_coeff _ _ l]
    simp only [map_sum, map_prod, map_neg]
    exact w168202 (w427540 h.1 11) (w480044 11 h.2.1) (w480044 11 d) (c := fun x : s => T.ev ξ x) (fun x => w294307 h.1 h.2.1 ((w976964 g).2 (q _ x.2))) _
  rw [w976964 g, w617383] at k
  obtain ⟨P, u, v, -⟩ := w319156 (w348710 h _) k fun γ y => (Polynomial.coeff_map (T.ρ γ : T.R →+* T.R) i).symm.trans (by rw [fx γ y])
  rw [w617383] at u
  exact ⟨P, u, v⟩
omit h
variable (g : w265480 F)
include g
theorem w236154 : w758404 (w733626 F) := fun _ _ _ _ R b p q _ _ _ u v => w595906 (K.R.w236154 b p q (o097893 (w975141 b) _ 0) u v) (w164053 g R 18)
theorem v017346 : v003300 F := fun _ _ _ _ _ R _ b s t h p a l V v L k => K.R.v017346 b s v783589.flat t h p a (((w842420 (j := 9)).trans (g.le R)).trans_lt l) V v L
  fun _ z => k (IntermediateField.subset_adjoin _ _ z)
theorem w279251 : w447751 (w733626 F) := fun _ _ R h _ _ _ c r => w377051 (w952024 h c fun i => w597151 (r i) (.id _ _)) (w164053 g R 25)
theorem w536605 : w530540 (w733626 F) := fun _ _ R h _ => ⟨fun _ a r => w984465 (w482964 h ((w976964 a).1 (w797135 r ()))) (w164053 g R 75), fun s =>
  ⟨fun _ => w595906 (w294307 h.1 h.2.1 (w597151 s _)) (w164053 g R 11), w115540 s, fun _ _ _ a => (w319156 h (w597151 s (.id _ _)) a).imp fun _ u =>
    ⟨w172116 u.1 (w164053 g R 46), u.2.1⟩, w441847 (w597151 s (.id _ _))⟩⟩

end w399838.M.w182571
