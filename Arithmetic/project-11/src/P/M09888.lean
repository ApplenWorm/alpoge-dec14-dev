import P.M39105

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

section Degrees
variable {F : Type} [Field F]

private def w047238 (x : w387038 F) (d : ℤ) : Prop := ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma w266091 (d : ℤ) : w047238 (0 : w387038 F) d := by simp [w047238]

private lemma w047238.mono {x : w387038 F} {d e : ℤ} (h : w047238 x d) (hde : d ≤ e) : w047238 x e :=
  fun m hm => (h m hm).trans hde

private lemma w047238.add {x y : w387038 F} {d : ℤ} (hx : w047238 x d) (hy : w047238 y d) : w047238 (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma w047238.v480196 {x : w387038 F} {d : ℤ} (hx : w047238 x d) : w047238 (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma w659320 {ι : Type*} (s : Finset ι) (f : ι → w387038 F) {d : ℤ}
    (h : ∀ k ∈ s, w047238 (f k) d) :
    w047238 (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => w047238 x d) (fun _ _ hx hy => hx.add hy) (w266091 d) h

private lemma w047238.mul {x y : w387038 F} {d e : ℤ} (hx : w047238 x d) (hy : w047238 y e) :
    w047238 (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma w576389 : w047238 (1 : w387038 F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma w557230 {ι : Type*} (s : Finset ι) (f : ι → w387038 F) (d : ι → ℤ)
    (h : ∀ k ∈ s, w047238 (f k) (d k)) : w047238 (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w576389
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma w877314 {x : w387038 F} {n : ℕ} (h : x.IsHomogeneous n) : w047238 x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma w030466 {x : w387038 F} {n : ℕ} (h : w047238 x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section w406757
variable {F : Type} [Field F] {n : ℕ}

private lemma w866607 (c : F) : w047238 (MvPolynomial.C c : w387038 F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def w815405 (a : ℕ) (w : ℤ) (E : Matrix (Fin n) (Fin n) (w387038 F)) : Prop :=
  ∀ i j : Fin n, w047238 (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma w581884 (a : ℕ) : w815405 a 0 (1 : Matrix (Fin n) (Fin n) (w387038 F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact w576389.mono (le_of_eq (by ring))
  · exact w266091 _

private lemma w815405.mul {a : ℕ} {w v : ℤ} {E E' : Matrix (Fin n) (Fin n) (w387038 F)} (hE : w815405 a w E)
    (w745764 : w815405 a v E') : w815405 a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact w659320 _ _ fun k _ => ((hE i k).mul (w745764 k j)).mono (le_of_eq (by ring))

private lemma w815405.pow {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (w387038 F)} (hE : w815405 a w E)
    (k : ℕ) :
    w815405 a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using w581884 (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma w815405.smul {a : ℕ} {w v : ℤ} {c : w387038 F} {E : Matrix (Fin n) (Fin n) (w387038 F)}
    (hc : w047238 c v)
    (hE : w815405 a w E) : w815405 a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma w883183 {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (w387038 F))
    {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, w815405 a w (f k)) : w815405 a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact w659320 _ _ fun k hk => h k hk i j

private lemma w991545 {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (w387038 F)} (hE : w815405 a a E)
    (H : (w387038 F)[X])
    (hH : ∀ k, w047238 (H.coeff k) (w - a * k)) : w815405 a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine w883183 _ _ fun k _ => ?_
  have := w815405.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma w682207 {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (w387038 F)} (hE : w815405 a w E) :
    w047238 E.det (n * w) := by
  rw [Matrix.det_apply]
  refine w659320 _ _ fun σ _ => ?_
  have w728137 : w047238 (∏ i, E (σ i) i) (n * w) := by
    have := w557230 Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact w728137.v480196

private def w573047 {R : Type*} [CommRing R] (G : R[X]) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma w147533 {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) =
        w573047 G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
      (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma w117153 {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (w573047 G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq,
      ← aeval_algHom_apply,
    w147533 hG]
  rfl

end w406757

section Resultant
variable {F : Type} [Field F]

private lemma w211288 {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]}
    (hG : G.Monic) :
    X ^ G.natDegree %ₘ G = X ^ G.natDegree - G := by
  have hX : (X ^ G.natDegree : R[X]).degree = G.degree := by
    rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
  have hlt := degree_sub_lt_left hX (monic_X_pow _).ne_zero
      (by rw [leadingCoeff_X_pow, hG.leadingCoeff])
  rw [hX] at hlt
  calc X ^ G.natDegree %ₘ G = (X ^ G.natDegree - G) %ₘ G := by
        rw [sub_modByMonic, modByMonic_self hG, sub_zero]
    _ = X ^ G.natDegree - G := (modByMonic_eq_self_iff hG).2 hlt

private lemma w691507 {G : (w387038 F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
        w815405 a a (w573047 G) := by
  intro i j
  simp only [w573047, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2
        (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact w576389.mono (le_of_eq (by rw [e]; ring))
    · exact w266091 _
  · have w525050 : (j : ℕ) + 1 = G.natDegree := by omega
    rw [w525050, w211288 hG, coeff_sub,             coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi),
        zero_sub]
    refine (w877314 (hom i hi.le)).v480196.mono     (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ)   = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ)     + 1 := by exact_mod_cast w525050.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma w385199 {G : (w387038 F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (v163401 G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, w047238 ((derivative G).coeff k)
      (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : w387038 F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((w877314 (hom (k + 1) hk)).mul (w866607 _)).mono              (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ)     - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 :=    by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact w266091 _
  have := w682207 (w991545 (w691507 hG hom) _ hD)
  rw [v163401, w117153 hG]
  exact w030466 (by rw [Nat.cast_mul]; exact this)

private lemma w377474 {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S
        (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [w117153 hG, w117153 (hG.map φ), RingHom.map_det]
  have w795580 : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr w795580
  have w672386 : φ.mapMatrix (w573047 G) = Matrix.reindex e e (w573047 (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, w573047,
      Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have w428092 : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [w428092, w672386, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.det_reindex_self]

end Resultant

section w569116
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra w340002 Ω]

private lemma w138876 (C : w569116 Ω) (i : K →+* w340002) (P : w387038 K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t] (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.w503969]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul,
      map_add, map_mul, map_mul, hX]

private lemma w324167 (C : w569116 Ω) (i : K →+* w340002) (s : Ω) (P : (w387038 K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t]) s) =
      (w269440 1 P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t]) s +
        (derivative P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t])
            s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (w269440 1 P).eval₂ ψ s = ∑ j ∈ P.support,
      ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [w269440, eval₂_finsetSum, eval₂_monomial]
  have w694113 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, w694113, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, w138876]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma w097711 (i : K →+* w340002) (P : w387038 K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X] P).natDegree ≤ P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, RingHom.coe_comp,
      Function.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

end w569116

theorem w762389 : w462383 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF w082701 hs hR
  have : FiniteDimensional w340002⟮C.t⟯ Ω := C.finite
  let w358817 : w387038 K →+* w340002⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap w340002 w340002⟮C.t⟯).comp i) ![1, AdjoinSimple.gen w340002 C.t]
  set ψ : w387038 K →+* Ω := MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t] with w712321
  have hψ : (algebraMap w340002⟮C.t⟯ Ω).comp w358817 = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [w358817, ψ]
    · fin_cases n <;> simp [w358817, ψ]
  have w000881 : ∀ P : (w387038 K)[X], aeval s (P.map w358817) = P.eval₂ ψ s := fun P => by
    rw [aeval_def, eval₂_map, hψ]
  have htop : w340002⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact w082701)
  have hsi : IsIntegral w340002⟮C.t⟯ s := .of_finite _ s
  have w159613 : G.map w358817 = minpoly w340002⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map w358817)
      (minpoly.dvd _ s (by rw [w000881]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : w340002⟮C.t⟯[X], Algebra.norm w340002⟮C.t⟯ (AdjoinRoot.mk (minpoly w340002⟮C.t⟯ s) p) =
      Algebra.norm w340002⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly w340002⟮C.t⟯ s) ≃ₐ[w340002⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (w387038 K)[X], w358817 (v163401 G H) = Algebra.norm w340002⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [v163401, w377474 w358817 hF.monic, w159613, hnorm, w000881]
  have hd := w324167 C i s G
  rw [← w712321, hs, map_zero] at hd
  have hf : (w900527 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
      (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [w900527, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow, map_zero, map_neg, map_one,
        zero_mul,
      zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [w712321]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [w712321]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← w000881, ← derivative_map, w159613]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm w340002⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : w358817 (v163401 G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ : w358817 (v163401 G (w900527 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
      w358817 (v163401 G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : w387038 K →+* w340002[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((w358817 P : w340002⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap w340002⟮C.t⟯ Ω).comp w358817 = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul
        (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K w340002 := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] w340002 := IsAlgClosed.lift
    let w979515 : w387038 (AlgebraicClosure K) →+* w340002⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap w340002 w340002⟮C.t⟯).comp j.toRingHom) ![1, AdjoinSimple.gen w340002 C.t]
    have hcomp : w979515.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = w358817 := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [w979515, w358817, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [w979515, w358817]
    have w075897 : (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic :=
        hF.monic.map _
    have hirr : Irreducible (G.map w358817) := w159613 ▸ minpoly.irreducible hsi
    have key : ∀ P : (w387038 (AlgebraicClosure K))[X], IsUnit P.leadingCoeff → IsUnit (P.map w979515) →
        IsUnit P := by
      intro P hu w952903
      have h0 : w979515 P.leadingCoeff ≠ 0 := (hu.map w979515).ne_zero
      have hP := natDegree_eq_zero_of_isUnit w952903
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hPQ, w075897.leadingCoeff]
      have w428092 : G.map w358817 = P.map w979515 * Q.map w979515 := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit w428092 with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h w661420 w863031
    obtain ⟨k, hk⟩ := w661420
    obtain ⟨m, hm⟩ := w863031
    have w870431 := hΔ
    rw [hk, map_mul] at w870431
    have w767044 : w358817 h ≠ 0 := left_ne_zero_of_mul w870431
    have w532320 : w358817 k ≠ 0 := right_ne_zero_of_mul w870431
    have w062960 : w358817 m = w358817 k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ w767044 this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply w532320
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have w287166 := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, w062960]; push_cast; ring)
    have w795580 : (ρ k).natDegree ≤ k.totalDegree := w097711 i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have w446516 := w385199 hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => w767044 (by rw [h0, map_zero]))
      (fun h0 => w532320 (by rw [h0, map_zero])), hF.deg] at w446516
    have e : C.v838020 * (a * (C.v838020 - 1)) = a * C.v838020 * (C.v838020 - 1) := by ring
    omega

end w403962.w578840
