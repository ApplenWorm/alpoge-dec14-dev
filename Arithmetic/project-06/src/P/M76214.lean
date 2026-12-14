module
public import P.M09459

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial

namespace w159231

variable {κ : Type} [Field κ]

private theorem w239760 (b g n : ℕ) : (b + g) ^ (n + 1) ≤ b ^ (n + 1) + (n + 1) * g * (b + g) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ^ (n + 1) ≤ (b + g) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_add_right b g) _
    calc (b + g) ^ (n + 1 + 1) = (b + g) * (b + g) ^ (n + 1) := by ring
      _ ≤ (b + g) * (b ^ (n + 1) + (n + 1) * g * (b + g) ^ n) := Nat.mul_le_mul_left _ ih
      _ = b ^ (n + 1 + 1) + g * b ^ (n + 1) + (n + 1) * g * (b + g) ^ (n + 1) := by ring
      _ ≤ b ^ (n + 1 + 1) + g * (b + g) ^ (n + 1) + (n + 1) * g * (b + g) ^ (n + 1) := by gcongr
      _ = b ^ (n + 1 + 1) + (n + 1 + 1) * g * (b + g) ^ (n + 1) := by ring

private def w655348 (σ : Type) [Fintype σ] (M : ℕ) : {n : σ →₀ ℕ | ∀ i, n i ≤ M} ≃ (σ → Fin (M + 1)) where
  toFun n i := ⟨n.1 i, Nat.lt_succ_of_le (n.2 i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ), fun i => by simpa using Fin.is_le (f i)⟩
  left_inv n := by ext; simp
  right_inv f := by ext; simp

private instance (σ : Type) [Fintype σ] (M : ℕ) : FiniteDimensional κ (restrictDegree σ κ M) :=
  have : Finite {n : σ →₀ ℕ | ∀ i, n i ≤ M} := Finite.of_equiv _ (w655348 σ M).symm
  Module.Finite.of_basis (basisRestrictSupport κ _)

private theorem w368722 (σ : Type) [Fintype σ] (M : ℕ) :
    Module.finrank κ (restrictDegree σ κ M) = (M + 1) ^ Fintype.card σ := by
  rw [restrictDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport κ _), Nat.card_congr (w655348 σ M),
    Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (M + 1)), Fintype.card_fin, Nat.card_eq_fintype_card]

private theorem w589163 {σ : Type} {p : MvPolynomial σ κ} {M : ℕ} (hp : p.totalDegree ≤ M) :
    p ∈ restrictDegree σ κ M :=
  (mem_restrictDegree _ _ _).2 fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree p i).trans hp)

private theorem w901262 {K : Type} [Field K] [Algebra κ K] {s g M : ℕ} (t : Option (Fin s) → K)
    {W : MvPolynomial (Option (Fin s)) κ} (hW : W ≠ 0) (w948687 : W.totalDegree ≤ g) (w448513 : aeval t W = 0)
    (w998494 : g ≤ M) :
    Module.finrank κ (LinearMap.range ((aeval t).toLinearMap.domRestrict (restrictDegree _ κ M))) ≤
      (s + 1) * g * (M + 1) ^ s := by
  set ev := (aeval t).toLinearMap.domRestrict (restrictDegree (Option (Fin s)) κ M)
  have hmem : ∀ p : restrictDegree (Option (Fin s)) κ (M - g), W * (p : MvPolynomial _ κ) ∈ restrictDegree _ κ M := by
    intro p
    rw [mem_restrictDegree]
    intro m hm i
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul W _ hm)
    have h1 := (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree W i).trans w948687)
    have h2 := (mem_restrictDegree _ _ _).1 p.2 b hb i
    simp only [Finsupp.add_apply]
    omega
  let w257518 : restrictDegree (Option (Fin s)) κ (M - g) →ₗ[κ] LinearMap.ker ev :=
    { toFun := fun p => ⟨⟨W * p, hmem p⟩, by simp [ev, w448513]⟩
      map_add' := fun p q => by ext; simp [mul_add]
      map_smul' := fun c p => by ext; simp }
  have hinj : Function.Injective w257518 := fun p q hpq => by
    have := congrArg (fun x : LinearMap.ker ev => (x.1.1 : MvPolynomial (Option (Fin s)) κ)) hpq
    exact Subtype.ext (mul_left_cancel₀ hW this)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := LinearMap.finrank_range_add_finrank_ker ev
  rw [w368722] at h1 h2
  simp only [Fintype.card_option, Fintype.card_fin] at h1 h2
  have h3 := w239760 (M - g + 1) g s
  rw [show M - g + 1 + g = M + 1 by omega] at h3
  linarith

private theorem w131308 {K : Type} [Field K] [Algebra κ K] {s g h : ℕ} {E : Type} [Fintype E]
    (t : Option (Fin s) → K) {W den : MvPolynomial (Option (Fin s)) κ} (e : E → K)
    (N : E → MvPolynomial (Option (Fin s)) κ) (hW : W ≠ 0) (w948687 : W.totalDegree ≤ g) (w448513 : aeval t W = 0)
    (hden : aeval t den ≠ 0) (hh : 0 < h) (w954294 : den.totalDegree ≤ h)
    (hN : ∀ i, (N i).totalDegree ≤ h ∧ aeval t den * e i = aeval t (N i)) (hE : s + 1 ≤ Fintype.card E) :
    ∃ P : MvPolynomial E κ, P ≠ 0 ∧
      P ∈ restrictDegree E κ ((s + 1) * g * (Fintype.card E * h + 1) ^ s) ∧ aeval e P = 0 := by
  have hg : 0 < g := by
    by_contra h0
    have w783849 : W.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at w783849
    rw [w783849, aeval_C] at w448513
    exact hW (by rw [w783849, (map_eq_zero_iff _ (algebraMap κ K).injective).1 w448513, C_0])
  set k := Fintype.card E
  set D := (s + 1) * g * (k * h + 1) ^ s with w134855
  set d := aeval t den
  have hD : g ≤ D := by
    have : 1 ≤ (s + 1) * (k * h + 1) ^ s := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc g = 1 * g := (one_mul g).symm
      _ ≤ (s + 1) * (k * h + 1) ^ s * g := Nat.mul_le_mul_right _ this
      _ = D := by rw [w134855]; ring
  have hk : 1 ≤ k := by omega
  have w998494 : g ≤ k * D * h := le_trans hD (by
    calc D = 1 * D * 1 := by ring
      _ ≤ k * D * h := Nat.mul_le_mul (Nat.mul_le_mul hk le_rfl) hh)
  set V := LinearMap.range ((aeval t).toLinearMap.domRestrict (restrictDegree (Option (Fin s)) κ (k * D * h)))
  have hV : ∀ m : E →₀ ℕ, (∀ i, m i ≤ D) → d ^ (k * D) * aeval e (monomial m (1 : κ)) ∈ V := by
    intro m hm
    have hsum : ∑ i, m i ≤ k * D := by
      calc ∑ i, m i ≤ ∑ _i : E, D := Finset.sum_le_sum fun i _ => hm i
        _ = k * D := by simp [k]
    refine ⟨⟨den ^ (k * D - ∑ i, m i) * ∏ i, N i ^ m i, w589163 ?_⟩, ?_⟩
    · calc (den ^ (k * D - ∑ i, m i) * ∏ i, N i ^ m i).totalDegree
            ≤ (k * D - ∑ i, m i) * h + ∑ i, m i * h := by
              refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans ?_) ?_)
              · exact Nat.mul_le_mul_left _ w954294
              · refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hN i).1)
        _ = k * D * h := by rw [← Finset.sum_mul, ← add_mul, Nat.sub_add_cancel hsum]
    · simp only [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, map_mul, map_pow, map_prod, aeval_monomial,
        map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [← (hN _).2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hsum, d]
  let Φ : restrictDegree E κ D →ₗ[κ] V := LinearMap.codRestrict V
    ((LinearMap.mulLeft κ (d ^ (k * D))) ∘ₗ (aeval e).toLinearMap ∘ₗ (restrictDegree E κ D).subtype) (fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply]
      rw [(p : MvPolynomial E κ).as_sum, map_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [show monomial m ((p : MvPolynomial E κ).coeff m) = (p : MvPolynomial E κ).coeff m • monomial m (1 : κ) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
      exact Submodule.smul_mem _ _ (hV m ((mem_restrictDegree _ _ _).1 p.2 m hm)))
  have hlt : Module.finrank κ V < Module.finrank κ (restrictDegree E κ D) := by
    rw [w368722]
    have hM : k * D * h + 1 ≤ D * (k * h + 1) := by nlinarith
    calc Module.finrank κ V ≤ (s + 1) * g * (k * D * h + 1) ^ s := w901262 t hW w948687 w448513 w998494
      _ ≤ (s + 1) * g * (D * (k * h + 1)) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
      _ = (s + 1) * g * (k * h + 1) ^ s * D ^ s := by rw [mul_pow]; ring
      _ = D ^ (s + 1) := by rw [← w134855, pow_succ']
      _ < (D + 1) ^ (s + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _)
      _ ≤ (D + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos _) hE
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  have hΦ : d ^ (k * D) * aeval e (p : MvPolynomial E κ) = 0 := by
    exact congrArg Subtype.val (LinearMap.mem_ker.1 hp)
  refine ⟨p, fun h0 => hp0 (Subtype.ext h0), p.2, ?_⟩
  exact (mul_eq_zero.1 hΦ).resolve_left (pow_ne_zero _ hden)

private theorem w226178 {K ι : Type} [Field K] [Algebra κ K] {s g : ℕ} (t : Option (Fin s) → K)
    (den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ) (f : Option ι → K)
    (hnum : ∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) {x : K}
    (hx : x ∈ Submodule.span κ (Set.range (f ∘ some))) :
    ∃ L : MvPolynomial ι κ, L.totalDegree ≤ 1 ∧ aeval (R := κ) (f ∘ Option.some) L = x ∧
      ∃ N : MvPolynomial (Option (Fin s)) κ, N.totalDegree ≤ g ∧ aeval t den * x = aeval t N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, (totalDegree_X _).le, by simp, num (some i), (hnum _).1, (hnum _).2⟩
  | zero => exact ⟨0, by simp, by simp, 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L, hL, w328808, N, hN, w374197⟩ := hx
    obtain ⟨L', hL', w946270, N', hN', w451763⟩ := hy
    exact ⟨L + L', (totalDegree_add _ _).trans (max_le hL hL'), by simp [w328808, w946270], N + N',
      (totalDegree_add _ _).trans (max_le hN hN'), by simp [mul_add, w374197, w451763]⟩
  | smul c x _ hx =>
    obtain ⟨L, hL, w328808, N, hN, w374197⟩ := hx
    exact ⟨c • L, (totalDegree_smul_le _ _).trans hL, by simp [w328808], c • N, (totalDegree_smul_le _ _).trans hN,
      by rw [map_smul, ← w374197, mul_smul_comm]⟩

private theorem w317598 {σ τ : Type} (v : σ → MvPolynomial τ κ) (w573381 : ∀ i, (v i).totalDegree ≤ 1)
    (p : MvPolynomial σ κ) : (eval₂ C v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, eval₂_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [eval₂_monomial, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have h2 := le_totalDegree hm
  rw [Finsupp.sum] at h2
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) h2)
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (w573381 i)).trans (mul_one _).le)

private theorem w084019 {σ : Type} [Fintype σ] {p : MvPolynomial σ κ} {D : ℕ}
    (hp : p ∈ restrictDegree σ κ D) : p.totalDegree ≤ Fintype.card σ * D := by
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, m i ≤ ∑ _i : σ, D := Finset.sum_le_sum fun i _ => (mem_restrictDegree _ _ _).1 hp m hm i
    _ = Fintype.card σ * D := by simp

private theorem w756892 {K : Type} [Field K] [Algebra κ K] {S T : Subalgebra κ K} (hST : S ≤ T) {x : K}
    (hx : IsIntegral S x) : IsIntegral T x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion hST).toRingHom (RingHom.id K) (RingHom.ext fun _ => rfl) hx

private theorem w014367 {a s g : ℕ} {G G' : ℕ → ℕ} (w424931 : v155653 a G G') (hs : s ≤ a) :
    (s + 1) * ((s + 1) * g * ((s + 1) * (g + 1) + 1) ^ s) ≤ G' g := by
  obtain ⟨⟨-, w350180⟩, w004267⟩ := w424931
  have h1 : s + 1 ≤ a + g + 2 := by omega
  have h2 : g ≤ a + g + 2 := by omega
  have h3 : (s + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by nlinarith
  have hG : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega : x ≤ a + x + 2) (Nat.le_self_pow (by positivity) _)) (w350180 x)
  have w571671 : ∀ m y, y ≤ G^[m] y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hG _)
  calc (s + 1) * ((s + 1) * g * ((s + 1) * (g + 1) + 1) ^ s)
      ≤ (a + g + 2) * ((a + g + 2) * (a + g + 2) * ((a + g + 2) ^ 2) ^ s) := by gcongr
    _ = (a + g + 2) ^ (2 * s + 3) := by rw [← pow_mul]; ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ ≤ G g := w350180 g
    _ ≤ G^[8] (G g) := w571671 8 (G g)
    _ = G^[9] g := (Function.iterate_succ_apply G 8 g).symm
    _ ≤ G' g := w004267 g

end w159231

open w159231 in
theorem w176881 : w287755 := by
  intro w745081 w159613 a G G' w424931 g s κ K ι _ _ _ _ _ t W den num f hs hW w948687 w448513 w375690 hden hnum ht hint
  classical
  set A := Algebra.adjoin κ (Set.range (f ∘ some))
  let z : ι → A := fun i => ⟨f (some i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hz : Algebra.adjoin κ (Set.range z) = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    rfl
  obtain ⟨n, ψ, hψ, w304473, w303617⟩ := w745081 κ A ι z hz
  set w306793 : Fin n → K := A.val ∘ ψ
  have w404947 : AlgebraicIndependent κ w306793 := hψ.map' Subtype.val_injective
  have w876950 : ∀ i, ∃ L : MvPolynomial ι κ, L.totalDegree ≤ 1 ∧ aeval (R := κ) (f ∘ Option.some) L = w306793 i ∧
      ∃ N : MvPolynomial (Option (Fin s)) κ, N.totalDegree ≤ g ∧ aeval t den * w306793 i = aeval t N := by
    intro i
    refine w226178 t den num f hnum ?_
    have := Submodule.mem_map_of_mem (f := A.val.toLinearMap) (w304473 i)
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  choose w075134 w840138 using w876950
  set R := Algebra.adjoin κ (Set.range w306793)
  have hRA : R ≤ A := Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (ψ i).2)
  have w390758 : (Algebra.adjoin κ (Set.range ψ)).map A.val = R := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
  have hyR : IsIntegral R (f none) := by
    let _ : Algebra R A := (Subalgebra.inclusion hRA).toRingHom.toAlgebra
    have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsIntegral R A := ⟨fun x => by
      let φ : Algebra.adjoin κ (Set.range ψ) →+* R := ((Subalgebra.equivOfEq _ _ w390758).toAlgHom.comp
        (Subalgebra.equivMapOfInjective _ A.val Subtype.val_injective).toAlgHom).toRingHom
      exact IsIntegral.map_of_comp_eq φ (RingHom.id A) (RingHom.ext fun _ => rfl) (w303617.isIntegral x)⟩
    exact isIntegral_trans _ hint
  let w427199 := AlgebraicIndependent.matroid κ K
  have hI : w427199.Indep (Set.range w306793) := AlgebraicIndependent.matroid_indep_iff.2 w404947.to_subtype_range
  obtain ⟨J, w513829, w181546⟩ := hI.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range (t ∘ some)))
    (by simp [w427199])
  have hJX : J ⊆ Set.range w306793 ∪ Set.range (t ∘ some) := w513829.subset
  have w621630 : J.Finite := ((Set.finite_range _).union (Set.finite_range _)).subset hJX
  let _ := w621630.fintype
  have w435797 : AlgebraicIndependent κ ((↑) : J → K) := AlgebraicIndependent.matroid_indep_iff.1 w513829.indep
  have w340300 : s ≤ Fintype.card J := by
    have h1 := (AlgebraicIndependent.matroid_indep_iff.2 ht.to_subtype_range).encard_le_eRk_of_subset
      (M := w427199) (X := Set.range w306793 ∪ Set.range (t ∘ some)) Set.subset_union_right
    rw [← w513829.encard_eq_eRk, ht.injective.encard_range, Set.encard_eq_coe_toFinset_card, Set.toFinset_card,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
    exact_mod_cast h1
  have w442441 : ∀ x ∈ Set.range w306793 ∪ Set.range (t ∘ some), ∃ N : MvPolynomial (Option (Fin s)) κ,
      N.totalDegree ≤ g + 1 ∧ aeval t den * x = aeval t N := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨-, -, N, hN, w374197⟩ := w840138 i
      exact ⟨N, hN.trans (Nat.le_succ g), w374197⟩
    · refine ⟨X (some i) * den, (totalDegree_mul _ _).trans ?_, by simp [mul_comm]⟩
      rw [totalDegree_X]
      omega
  choose w386528 w333736 using fun x : J => w442441 x (hJX x.2)
  have hJs : Fintype.card J ≤ s := by
    by_contra hlt
    obtain ⟨P, hP0, -, hP⟩ := w131308 t ((↑) : J → K) w386528 hW w948687 w448513 hden (Nat.succ_pos g)
      (w375690.trans (Nat.le_succ g)) w333736 (by convert Nat.succ_le_of_lt (not_le.1 hlt) using 1)
    exact hP0 (w435797.eq_zero_of_aeval_eq_zero P hP)
  have w108903 : Nat.card J = s := by rw [← Fintype.card_eq_nat_card]; omega
  have hcard : Fintype.card (Option J) = s + 1 := by rw [Fintype.card_option, Fintype.card_eq_nat_card, w108903]
  obtain ⟨P, hP0, hPdeg, hP⟩ := w131308 (E := Option J) t (fun o => o.elim (f none) (↑))
    (fun o => o.elim (num none) w386528) hW w948687 w448513 hden (Nat.succ_pos g) (w375690.trans (Nat.le_succ g))
    (fun o => by
      cases o with
      | none => exact ⟨(hnum none).1.trans (Nat.le_succ g), (hnum none).2⟩
      | some x => exact w333736 x) (by omega)
  rw [hcard] at hPdeg
  have w083907 := w084019 hPdeg
  rw [hcard] at w083907
  have hbound := w014367 (g := g) w424931 hs
  have w100784 : IsIntegral (Algebra.adjoin κ (Set.range ((↑) : J → K))) (f none) :=
    w756892 (Algebra.adjoin_mono (by rw [Subtype.range_coe]; exact w181546)) hyR
  obtain ⟨w492572, w876099, w896335, w779376, w547309⟩ := w159613 κ K J (↑) (f none) _ P w435797 w100784 hP0 w083907 hP
  set w718683 : Set K := J \ Set.range w306793
  let S := Algebra.adjoin R {f none}
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin (by simpa using hyR)
  have hT : AlgebraicIndependent S ((↑) : w718683 → K) := by
    have hinj : Function.Injective
        (fun o : w718683 ⊕ Fin n => (o.elim (fun x => ⟨x.1, Set.sdiff_subset x.2⟩) (fun i => ⟨w306793 i, w181546 ⟨i, rfl⟩⟩) : J)) := by
      intro o o' h
      rcases o with x | i <;> rcases o' with y | j
      · have h' : (x : K) = y := congrArg (fun u : J => (u : K)) h
        exact congrArg Sum.inl (Subtype.ext h')
      · have h' : (x : K) = w306793 j := congrArg (fun u : J => (u : K)) h
        exact absurd ⟨j, h'.symm⟩ ((Set.mem_sdiff _).1 x.2).2
      · have h' : w306793 i = y := congrArg (fun u : J => (u : K)) h
        exact absurd ⟨i, h'⟩ ((Set.mem_sdiff _).1 y.2).2
      · have h' : w306793 i = w306793 j := congrArg (fun u : J => (u : K)) h
        exact congrArg Sum.inr (w404947.injective h')
    have hsum : AlgebraicIndependent κ (Sum.elim ((↑) : w718683 → K) w306793) := by
      convert w435797.comp _ hinj using 1
      funext o
      cases o <;> rfl
    exact (AlgebraicIndependent.sumElim_iff.1 hsum).2.extendScalars_of_isIntegral S
  have w903681 : ∀ x ∈ Set.range w306793, x ∈ S := fun x hx =>
    Subalgebra.algebraMap_mem S (⟨x, Algebra.subset_adjoin hx⟩ : R)
  let v : J → MvPolynomial w718683 S := fun x =>
    if hx : (x : K) ∈ Set.range w306793 then C ⟨x, w903681 x hx⟩ else X ⟨x, Set.mem_sdiff_of_mem x.2 hx⟩
  let φ : MvPolynomial J κ →+* MvPolynomial w718683 S :=
    eval₂Hom ((C : S →+* MvPolynomial w718683 S).comp ((algebraMap R S).comp (algebraMap κ R))) v
  have w593734 : (aeval ((↑) : w718683 → K) : MvPolynomial w718683 S →ₐ[S] K).toRingHom.comp φ =
      (aeval ((↑) : J → K)).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun x => ?_)
    · simp [φ]
    · simp only [φ, v, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      split_ifs with hx
      · rw [aeval_C]; rfl
      · rw [aeval_X]
  set w253539 : S := ⟨f none, Algebra.self_mem_adjoin_singleton R _⟩
  have w307765 : w492572.eval₂ φ (C w253539) = 0 := by
    refine hT.eq_zero_of_aeval_eq_zero _ ?_
    have := Polynomial.hom_eval₂ w492572 φ (aeval ((↑) : w718683 → K) : MvPolynomial w718683 S →ₐ[S] K).toRingHom (C w253539)
    have hC : (aeval ((↑) : w718683 → K) : MvPolynomial w718683 S →ₐ[S] K).toRingHom (C w253539) = f none := aeval_C _ _
    rw [w593734, hC] at this
    exact this.trans w547309
  let ρ : MvPolynomial w718683 S →+* K := (algebraMap S K).comp constantCoeff
  have h0 : w492572.eval₂ (ρ.comp φ) (f none) = 0 := by
    have := Polynomial.hom_eval₂ w492572 φ ρ (C w253539)
    rw [w307765, map_zero] at this
    convert this.symm using 2
    simp [ρ, w253539]
  let ℓ : J → MvPolynomial ι κ := fun x => if hx : (x : K) ∈ Set.range w306793 then w075134 hx.choose else 0
  have hℓ : ∀ x, (ℓ x).totalDegree ≤ 1 := fun x => by
    simp only [ℓ]
    split_ifs with hx
    · exact (w840138 _).1
    · simp
  have w362322 : (aeval (f ∘ some)).toRingHom.comp (eval₂Hom C ℓ) = ρ.comp φ := by
    refine ringHom_ext (fun r => ?_) (fun x => ?_)
    · simp [ρ, φ]
    · simp only [ℓ, ρ, φ, v, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      split_ifs with hx
      · rw [(w840138 _).2.1, hx.choose_spec, constantCoeff_C]; rfl
      · rw [map_zero, constantCoeff_X, map_zero]
  refine ⟨w492572.map (eval₂Hom C ℓ), w876099.map _, Polynomial.natDegree_map_le.trans (w896335.trans hbound),
    fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (w317598 ℓ hℓ _).trans ((w779376 k).trans hbound)
  · rw [Polynomial.eval₂_map, w362322]
    exact h0

end w439130.V.v817492
