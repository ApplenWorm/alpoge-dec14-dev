import P.M41134
import P.M44118
import P.M14500
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem w272435 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f
    : A →+* B)
    (z : w300491 p ι A) : w300491.map g (w300491.map f z) = w300491.map (g.comp f) z := by
  funext l
  ext j
  simp only [w300491.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem w171339 {A B : Type} [CommRing A] [CommRing B] (f : v129527 A dep →+* v129527 B dep)
    (hf : ∀ v, f (X v) = X v) : w300491.map f (w317477 p dep A) = w317477 p dep B := by
  funext l
  ext1 j
  rw [w300491.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [w711854.w181528 hj, w711854.w181528 hj, hf]
  · simp [w317477, hj]

private theorem w408555 (x : w300491 p ι S) (I : v174850 dep) (Q : v129527 K dep) :
    (ev K dep (w300491.map (C : S →+* v129527 S dep) x + w317477 p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (w073250 p dep K Q) =
      ev K dep (w300491.map (C : S →+* v129527 S dep) x + w317477 p dep S) Q := by
    rw [w073250, w968919, w300491.v984210, w272435,
      w171339 (A := v129527 K dep) (B := S) _ fun v => by
          rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (w480998 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine w711854.w763967.2 fun j hj => ?_
    rw [w300491.map, w300491.map, WittVector.map_coeff, WittVector.map_coeff, w711854.w181528 hj]
    exact (map_C _ _).trans (congrArg C (w695311 x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor

section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N :
    ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

private def w895069 : w300491 p (Fin N) (v129527 S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then w317477 p (fun _ : Fin N => m + 1) S l else 0

private def w145317 (z : w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m + 1) S)) :
    w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 S fun _ : Fin N => m + 1)) :=
  w300491.map ((mapAlgHom (IsScalarTower.toAlgHom K S (v129527 S fun _ : Fin N => m + 1)) :
      MvPolynomial (v973332 fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 S fun _ : Fin N => m + 1)) : _ →+* _) z +
    w300491.map ((IsScalarTower.toAlgHom K (v129527 S fun _ : Fin N => m + 1)
      (MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 S fun _ : Fin N => m + 1)) :
      (v129527 S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 S fun _ :
          Fin N => m + 1)) :
        _ →+* _) (w895069 p S m j₁ j₂)

private def w550914 (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (v129527 S fun _ : Fin N => m +
    1) :=
  fun i => WittVector.map (C : S →+* v129527 S fun _ : Fin N => m + 1) (u
      i) + w895069 p S m j₁ j₂ (![j₁, j₂] i)
end Shift

section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

omit [Fact (Nat.Prime p)] in
private theorem w863148 (a : v174850 fun _ : Fin N => m + 1) :
    w516728 m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = w516728 m j₁ j₂ p a :=
        by
  have h0 : w516728 m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [w516728, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v w573381 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at w573381
    rw [w476266, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold w516728 at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem w105908 {f : v174850 fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : w516728 m j₁ j₂ p f = 0) : f = 0 := by
  rw [w516728, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra w713276
  obtain ⟨v, w573381⟩ := Finsupp.ne_iff.1 w713276
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 w573381
  have h := h0 v hmem
  rw [w476266, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact w573381 ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact (Nat.Prime p)] in
private theorem w890992 {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m + 1) S))
    (hz : ∀ v : v973332 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : v174850 fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * w516728 m j₁
        j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v w573381
    rw [hz v (ha v w573381).1 (ha v w573381).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, w516728, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v w573381 => ?_
  rw [w476266, if_neg (not_or.2 (ha v w573381)), smul_eq_mul]
  ring

private theorem w358313 (a : v174850 fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    w795895 m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [w795895, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v w573381 => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v w573381).1, if_neg (ha v w573381).2]

private theorem w631089 {S : Type} [CommRing S] [Algebra K S] (w713276 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (a : v174850 fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : v129527 K fun _ : Fin 2 => m + 1, w795895 m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial
          a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : v973332 fun _ : Fin 2 => m
      + 1) ^ a v,
    ?_, ?_⟩
  · rw [w795895, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v w573381 => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v w573381)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff
      v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v w573381 => ?_).trans
        (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (w695311 u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v w573381; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => w713276 (e.symm.trans h)
      rw [if_neg h', h, h2]

private theorem w857045 {S : Type} [CommRing S] [Algebra K S] (w713276 : j₁ ≠ j₂)
    (P : v129527 K fun _ : Fin N => m + 1) (b : v174850 fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (w159613 : ∀ a ∈ P.support, w516728 m j₁ j₂ p b ≤ w516728 m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m +
        1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (hz : ∀ v : v973332 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * w516728 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (w808983 m j₁ j₂
          K b P) := by
  rw [w808983]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have w387345 : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [w387345, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂
      := by
    intro v w573381
    rw [Finsupp.support_filter, Finset.mem_filter] at w573381
    exact w573381.2
  have w660186 : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠
      j₂) := by
    intro v w573381
    rw [Finsupp.support_filter, Finset.mem_filter] at w573381
    exact w573381.2
  obtain ⟨q, w094685, w423175⟩ := w631089 (K := K) w713276 u z h1 h2 _ w660186
  have hw : w516728 m j₁ j₂ p b ≤ w516728 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1
      ≠ j₂) := by
    rw [w863148]
    exact w159613 α hα
  rw [hsplit, map_mul, map_mul, w890992 t z hz _ hout, w358313 _
      hout, w094685,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine w105908 (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v w573381 => hb v (Finsupp.support_tsub w573381)) ?_
      have h4 : w516728 m j₁ j₂ p b = w516728 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧
          v.1.1 ≠ j₂) +
          w516728 m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (w476266 m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, w423175]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]

private theorem w082738 {S : Type} [CommRing S] (v : v973332 fun _ : Fin N => m + 1) :
    (w895069 p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [w895069]
  split_ifs
  · exact w711854.w995281 v
  · exact WittVector.zero_coeff _ _ _

private theorem w658305 {S : Type} [CommRing S] [Algebra K S]
    (J : v174850 fun _ : Fin N => m + 1) (I : v174850 fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (w895069 p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (w235108 m j₁ j₂) I) =
      if J = Finsupp.mapDomain (w235108 m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [w082738]
  by_cases w513829 : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (v973332 fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v w573381 => by rw [if_pos (w513829 v w573381)]
    rw [e, coeff_monomial]
  · push_neg at w513829
    obtain ⟨v, w573381, hv'⟩ := w513829
    have hrange : v ∉ Set.range (w235108 m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (v973332 fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero w573381 (by
          rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 w573381)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 w573381 (by
        rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem w423968 (w713276 : j₁ ≠ j₂) :
    Function.Injective (w235108 m j₁ j₂ : v973332 (fun _ : Fin 2 => m + 1) → v973332 fun _ : Fin N =>
        m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [w235108, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact w713276 e | exact w713276 e.symm
  exact key _ _ h'.1

private theorem w450437 {S : Type} [CommRing S] [Algebra K S]
    (z : w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m + 1) S)) (P : v129527 K fun _ : Fin N => m +
        1)
    (b : v174850 fun _ : Fin N => m + 1) (I : v174850 fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (w145317 p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (w235108 m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (w235108 m j₁ j₂) I)
          P)).coeff b := by
  have key : ∀ (F : MvPolynomial (v973332 fun _ : Fin N => m + 1) S) (c : v129527 S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (v129527 S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (v129527 S fun _ : Fin N => m + 1)
          (MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (w235108 m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (w235108 m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply,
        coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [w145317, v393700 _ _ P (s := insert (Finsupp.mapDomain (w235108 m j₁ j₂) I) (w073250 p _ K
      P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← w968919, ← w968919, key, w658305, if_pos rfl, mul_one]
  · intro J _ w513829
    rw [← w968919, ← w968919, key, w658305, if_neg w513829, mul_zero]

private theorem w245564 {S : Type} [CommRing S] [Algebra K S] (w713276 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : v174850 fun _ : Fin 2 => m + 1) (Q : v129527 K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (w550914 p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (w235108 m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← w408555 u I Q, ← coeff_rename_mapDomain _ (w423968 w713276)]
  refine congrArg (fun F : v129527 S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (w235108
      m j₁ j₂) I)) ?_
  have h := w968919 ((rename (w235108 m j₁ j₂)).restrictScalars K :
    (v129527 S fun _ : Fin 2 => m + 1) →ₐ[K] v129527 S fun _ : Fin N => m + 1)
    (w300491.map (C : S →+* v129527 S fun _ : Fin 2 => m + 1) u + w317477 p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (w480998 (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := v129527 S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [w550914, w300491.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine w711854.w763967.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine w711854.w763967.2 fun k hk => ?_
    have hσ : w895069 p S m j₁ j₂ (![j₁, j₂] i) = w317477 p (fun _ : Fin N => m + 1) S (![j₁, j₂]
        i) := by
      simp only [w895069]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, w711854.w181528 (dep := fun _ : Fin N => m + 1) (l :=
        ![j₁, j₂] i) hk,
      w711854.w181528 (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem w265207 {S : Type} [CommRing S] [Algebra K S]
    (z : w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (w145317 p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* v129527 S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        w895069 p S m j₁ j₂ l := by
  simp only [w145317, Pi.add_apply, w300491.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]

private theorem w609882 {S : Type} [CommRing S] [Algebra K S]
    (z : w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : v973332 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : v973332 fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (w145317 p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : v129527 S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : w895069 p S m j₁ j₂ v.1.1 = 0 := by
    simp only [w895069]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [w145317, Pi.add_apply, w300491.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract

theorem w238976 : w992931 := by
  intro p _ K _ S _ _ N m j₁ j₂ w713276 P b hb w159613 u t z w922698 hz2 hz I
  have w382720 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := w857045 (S := v129527 S fun _ : Fin N => m + 1) w713276 P b hb w159613
    (w550914 p S m j₁ j₂ u) (C t) (w145317 p K S m j₁ j₂ z)
    (by rw [w265207, w922698]; simp [w550914])
    (by rw [w265207, w382720]; simp [w550914])
    (fun v h1 h2 => w609882 z t hz v h1 h2)
  rw [← w450437 z P b I, hE, ← map_pow, coeff_C_mul, w245564 w713276 u I]

end w403962.w560503
