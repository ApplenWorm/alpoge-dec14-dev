module
public import P.M28860

@[expose] public section

noncomputable section
namespace w439130.V.v817492.w840006
open MvPolynomial w439130.V.w618655 w439130.V.v878938 System

theorem w498248 {ι : Type} (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  have hQ : ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs =
      ∑ a ∈ Q.support, (Q.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by rw [Finset.sum_add_distrib, hP, hQ]

theorem w353815 {ι κ : Type} (s : Finset κ)
    (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ k ∈ s, P k).support, ((∑ k ∈ s, P k).coeff a).natAbs ≤
      ∑ k ∈ s, ∑ a ∈ (P k).support, ((P k).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (w498248 _ _).trans (Nat.add_le_add_left ih _)

theorem w143759 {ι : Type} (s : ι →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem w522420 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (c : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (hc : c.natAbs ≤ 2 ^ g) : v992012 g (monomial s c) :=
  ⟨(totalDegree_monomial_le s c).trans hs, by rwa [w143759]⟩

theorem w413603 {ι : Type} {g : ℕ} (s t : ι →₀ ℕ) (c d : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (ht : (t.sum fun _ e => e) ≤ g)
    (hcd : c.natAbs + d.natAbs ≤ 2 ^ g) : v992012 g (monomial s c + monomial t d) := by
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · exact (totalDegree_monomial_le s c).trans hs
  · exact (totalDegree_monomial_le t d).trans ht
  · refine (w498248 _ _).trans ?_
    rwa [w143759, w143759]

theorem w370511 {ι τ : Type} {f : ι → τ} (hf : Function.Injective f)
    (P : MvPolynomial ι ℤ) :
    ∑ b ∈ (rename f P).support, ((rename f P).coeff b).natAbs =
      ∑ b ∈ P.support, (P.coeff b).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem w903527 {ι τ : Type} {g : ℕ} {f : ι → τ} (hf : Function.Injective f)
    {P : MvPolynomial ι ℤ} (hP : v992012 g P) : v992012 g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (w370511 hf P).le.trans hP.2⟩

theorem w586498 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (hP : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w228569 {ι : Type} {g : ℕ} (hg : 2 ≤ g) (a b : ι) {c : ℕ}
    (hc : c ≤ 2) : v992012 g (X a + C (c : ℤ) * X b) := by
  have h : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [C_mul_X_eq_monomial]
  exact w413603 _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)

theorem w793092 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    v992012 g (X a - 1 : MvPolynomial ι ℤ) := by
  have h : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [sub_eq_add_neg, ← C_1, ← C_neg, C_apply]
  exact w413603 _ _ _ _ (by simp; omega) (by simp) (by simp; omega)

theorem w721313 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    v992012 g (X a : MvPolynomial ι ℤ) :=
  w522420 _ _ (by simp; omega) (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)

theorem w191211 {ι : Type} {g : ℕ} {c : ℕ} (hc : c ≤ 2 ^ g) :
    v992012 g (C (c : ℤ) : MvPolynomial ι ℤ) := by
  rw [C_apply]
  exact w522420 _ _ (by simp) (by simpa using hc)

theorem w207920 {V F : Type} [Fintype V] [Field F]
    (w y : V → F) (a : V) : ∑ l, w l * aeval y (pderiv l (X a : MvPolynomial V ℤ)) = w a := by
  classical
  rw [Finset.sum_eq_single a (fun l _ hl => by rw [pderiv_X_of_ne hl.symm, map_zero, mul_zero])
    fun h => absurd (Finset.mem_univ a) h, pderiv_X_self, map_one, mul_one]

theorem w465852 {ι : Type} {φ : MvPolynomial ι ℤ} {D : ℕ}
    (hφ : φ.IsHomogeneous D) (t : ℚ) (z : ι → ℚ) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

def w456546 {σ : Type} (s₀ : σ) (p : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  ∑ α ∈ p.support, monomial (α + Finsupp.single s₀ (p.totalDegree - Finsupp.degree α)) (p.coeff α)

theorem w395220 {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) : (w456546 s₀ p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_
  have h : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  rw [map_add, Finsupp.degree_single]
  omega

theorem w238464 {σ A : Type} [CommRing A] (s₀ : σ)
    (p : MvPolynomial σ ℤ) (f : σ → A) (hf : f s₀ = 1) :
    aeval f (w456546 s₀ p) = aeval f p := by
  conv_rhs => rw [p.as_sum]
  simp only [w456546, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), hf, one_pow, mul_one]

theorem w370656 {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) :
    ∑ a ∈ (w456546 s₀ p).support, ((w456546 s₀ p).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs :=
  (w353815 _ _).trans
    (Finset.sum_le_sum fun _ _ => (w143759 _ _).le)

theorem w488378 {σ : Type} (s₀ : σ) {P : σ → Prop}
    (hP : ∀ s, P s → s ≠ s₀) {H : MvPolynomial (Subtype P) ℤ} (hH : H ≠ 0) :
    w456546 s₀ (rename Subtype.val H) ≠ 0 := by
  classical
  intro h0
  have key := w238464 s₀ (rename Subtype.val H)
    (fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) (by simp)
  have w107972 : ((fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) ∘ Subtype.val :
      Subtype P → _) = X ∘ Subtype.val := funext fun t => by simp [hP t.1 t.2]
  rw [h0, map_zero, aeval_rename, w107972] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

abbrev w757482 (S : System) (lead : S.B → S.σ) : Type :=
  {s : S.σ // ¬lead (S.β (.inl s)) ≠ s}

def w547824 (S : System) (lead : S.B → S.σ) :
    S.σ ⊕ S.ν ≃ S.v810589 lead ⊕ (w757482 S lead ⊕ S.ν) :=
  (Equiv.sumCongr (Equiv.sumCompl fun s => lead (S.β (.inl s)) ≠ s).symm (Equiv.refl S.ν)).trans
    (Equiv.sumAssoc _ _ _)

theorem w591993 (S : System) (lead : S.B → S.σ) (t : S.v810589 lead) :
    (w547824 S lead).symm (.inl t) = .inl t.1 := by
  simp [w547824]

theorem w575497 (S : System) (lead : S.B → S.σ) (s : w757482 S lead) :
    (w547824 S lead).symm (.inr (.inl s)) = .inl s.1 := by
  simp [w547824]

theorem w531919 (S : System) (lead : S.B → S.σ) (j : S.ν) :
    w547824 S lead (.inr j) = .inr (.inr j) := by
  simp [w547824]

def w297194 (S : System) (lead : S.B → S.σ) :
    w757482 S lead ⊕ S.ν → MvPolynomial (S.v810589 lead ⊕ (w757482 S lead ⊕ S.ν)) ℤ :=
  Sum.elim (fun s => X (.inr (.inl s)) - 1) fun i => rename (w547824 S lead) (S.ρ i)

theorem w476602 (S : System) (lead : S.B → S.σ) {F : Type} [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.v724991 x v) (hN : S.w192684 lead x) :
    v732650 (w297194 S lead) (x ∘ (w547824 S lead).symm)
      fun s => v s.1 ∘ (w547824 S lead).symm := by
  classical
  obtain ⟨h0, w557112, w573381, hsum⟩ := h
  set e := w547824 S lead with he
  have heval : ∀ P : MvPolynomial (S.σ ⊕ S.ν) ℤ, aeval (x ∘ e.symm) (rename e P) = aeval x P :=
    fun P => by rw [aeval_rename]; simp [Function.comp_def]
  have w349004 : ∀ (l : S.σ ⊕ S.ν) (P : MvPolynomial (S.σ ⊕ S.ν) ℤ),
      aeval (x ∘ e.symm) (pderiv (e l) (rename e P)) = aeval x (pderiv l P) :=
    fun l P => by rw [pderiv_rename e.injective, heval]
  have hlead : ∀ s : w757482 S lead, x (.inl s.1) = 1 := fun s => by
    have h1 := hN.2 s.1
    rwa [not_not.mp s.2] at h1
  refine ⟨?_, ?_, fun s t => ?_, ?_⟩
  · rintro (s | i)
    · simp [w297194, he, w575497, hlead]
    · simp only [w297194, Sum.elim_inr, ← he, heval, h0]
  · set M := Matrix.of fun i j : w757482 S lead ⊕ S.ν =>
      aeval (x ∘ e.symm) (pderiv (.inr j) (w297194 S lead i))
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s j
      simp [M, Matrix.toBlocks₁₂, w297194, pderiv_X]
    have w206190 : M.toBlocks₁₁ = 1 := by
      ext s s'
      by_cases hs : s = s'
      · subst hs
        simp [M, Matrix.toBlocks₁₁, w297194]
      · simp [M, Matrix.toBlocks₁₁, w297194, hs]
    have w209487 : M.toBlocks₂₂ = Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, w297194, Sum.elim_inr]
      rw [← w531919 S lead j, w349004]
    change M.det ≠ 0
    rw [← Matrix.fromBlocks_toBlocks M, h12, w206190, w209487, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact w557112
  · change v s.1 (e.symm (.inl t)) = _
    rw [he, w591993, w573381]
    by_cases hst : s = t
    · simp [hst]
    · have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hst']
  · rintro s (s' | i)
    · simp only [w297194, Sum.elim_inl, map_sub, pderiv_one, sub_zero, Function.comp_apply]
      rw [w207920 (fun l => v s.1 (e.symm l)), he, w575497, w573381]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hss
      have h2 := s.2
      rw [hss] at h2
      exact h2 (not_not.mp s'.2)
    · simp only [w297194, Sum.elim_inr]
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, ← he, w349004]
      exact hsum s.1 i

open Classical in
def w911957 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then 1 else X (e m.2.1)

open Classical in
def w924234 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then C ((m.2.2 : ℕ) : ℤ) else X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1)

def w988086 {ι F : Type} [Field F] (x : ι → F) (m : ι × ι × Fin 3) : F :=
  x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F)

def w019427 {σ ι F : Type} [Field F] (x : ι → F) (v : σ → ι → F) (s : σ)
    (m : ι × ι × Fin 3) : F :=
  (v s m.1 * x m.2.1 - x m.1 * v s m.2.1) / x m.2.1 ^ 2

theorem w078165 {ι V F : Type} [Field F] {g : ℕ} (hg : 2 ≤ g) (e : ι ≃ V)
    (x : ι → F) (m : ι × ι × Fin 3) : v992012 g (w924234 e x m) ∧ v992012 g (w911957 e x m) := by
  have hc : (m.2.2 : ℕ) ≤ 2 := Nat.le_of_lt_succ m.2.2.isLt
  have h2 : 2 ≤ 2 ^ g := hg.trans Nat.lt_two_pow_self.le
  unfold w924234 w911957
  split_ifs
  · refine ⟨w191211 (hc.trans h2), ?_⟩
    simpa using w191211 (ι := V) (c := 1) (h2.trans' (by norm_num))
  · exact ⟨w228569 hg _ _ hc, w721313 (by omega) _⟩

theorem w330971 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F)
    (m : ι × ι × Fin 3) : aeval (x ∘ e.symm) (w911957 e x m) ≠ 0 ∧
      aeval (x ∘ e.symm) (w911957 e x m) * w988086 x m =
        aeval (x ∘ e.symm) (w924234 e x m) := by
  unfold w911957 w924234 w988086
  split_ifs with h
  · simp [h]
  · refine ⟨by simpa using h, ?_⟩
    simp
    field_simp

theorem w290366 {σ ι V F : Type} [Fintype V] [Field F] (e : ι ≃ V) (x : ι → F)
    (v : σ → ι → F) (s : σ) (m : ι × ι × Fin 3) :
    aeval (x ∘ e.symm) (w911957 e x m) * w019427 x v s m =
      ∑ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm) (pderiv l (w924234 e x m)) -
        aeval (x ∘ e.symm) (pderiv l (w911957 e x m)) * w988086 x m) := by
  unfold w911957 w924234 w988086 w019427
  split_ifs with h
  · simp [h]
  · have key : ∀ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm)
          (pderiv l (X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1))) -
          aeval (x ∘ e.symm) (pderiv l (X (e m.2.1))) * (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) =
        (v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.1))) +
          (((m.2.2 : ℕ) : F) - (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) *
            ((v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.2.1)))) := fun l => by
      rw [map_add, pderiv_C_mul, map_add, map_mul, aeval_C]
      simp only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast]
      ring
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, ← Finset.mul_sum,
      w207920, w207920]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, aeval_X]
    field_simp
    ring

end w439130.V.v817492.w840006
