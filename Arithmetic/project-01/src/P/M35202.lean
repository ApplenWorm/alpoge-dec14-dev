import Mathlib
import P.M34023
import P.M22531

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

open MvPolynomial Finset

noncomputable section

namespace R

theorem w822656 {K F σ : Type} [Field K] [CommRing F] [Algebra K F] (N : ℕ → Submodule K F) (h0 : 1 ∈ N 0) (h1 : 1 ∈ N 1)
    (hm : ∀ a b x y, x ∈ N a → y ∈ N b → x * y ∈ N (a + b)) (y : σ → F) (hy : ∀ i, y i ∈ N 1) {e : ℕ}
    {G : MvPolynomial σ K} (h : G.totalDegree ≤ e) : aeval y G ∈ N e := by
  classical
  have w857491 : ∀ x ∈ N 1, ∀ k, x ^ k ∈ N k := fun x hx k => by
    induction k with
    | zero => rwa [pow_zero]
    | succ k ih => rw [pow_succ]; exact hm _ _ _ _ ih hx
  have pr : ∀ (α : σ → ℕ) (s : Finset σ), ∏ i ∈ s, y i ^ α i ∈ N (∑ i ∈ s, α i) := fun α s => by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi]; exact hm _ _ _ _ (w857491 _ (hy i) _) ih
  rw [G.as_sum, map_sum]
  refine sum_mem fun α hα => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((le_totalDegree hα).trans h)
  rw [aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (by simpa [Finsupp.sum, Finsupp.prod] using hm _ _ _ _ (pr α α.support) (w857491 _ h1 r))

def w236054 {K F : Type} [Field K] [Field F] [Algebra K F] (U : ℕ → Submodule K F) (b : F) (c e : ℕ) : Submodule K F where
  carrier := {x | ∀ B, ∀ u ∈ U B, b ^ e * x * u ∈ U (B + c * e)}
  add_mem' := fun hx hy B u hu => by rw [mul_add, add_mul]; exact add_mem (hx B u hu) (hy B u hu)
  zero_mem' := fun B u _ => by simp
  smul_mem' := fun a x hx B u hu => by rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ (hx B u hu)

theorem w937959 {K F σ : Type} [Field K] [Field F] [Algebra K F] {U : ℕ → Submodule K F} {b : F} {c : ℕ} {y : σ → F}
    (h1 : ∀ B, ∀ u ∈ U B, b * u ∈ U (B + c)) (hy : ∀ i B, ∀ u ∈ U B, b * y i * u ∈ U (B + c)) {e : ℕ}
    {G : MvPolynomial σ K} (h : G.totalDegree ≤ e) (B : ℕ) : ∀ u ∈ U B, b ^ e * aeval y G * u ∈ U (B + c * e) :=
  w822656 (w236054 U b c) (fun B u hu => by simpa using hu) (fun B u hu => by simpa using h1 B u hu)
    (fun a a' x x' hx hx' B u hu => by convert hx' _ _ (hx B u hu) using 1 <;> ring_nf) y
    (fun i B u hu => by simpa using hy i B u hu) h B

theorem spec {A₀ E L : Type} [CommRing A₀] [Field E] [Field L] [IsAlgClosed L] (α : A₀ →+* E)
    (β : A₀ →+* L) (hα : Function.Injective α) {b : A₀} (hb : β b ≠ 0) :
    ∃ (S : Subring E) (χ : A₀ →+* S) (ψ : S →+* L), (∀ a, (χ a : E) = α a) ∧ (∀ a, ψ (χ a) = β a) ∧
      ∀ (m : Polynomial A₀) (u : E), m.leadingCoeff ∣ b → m.eval₂ α u = 0 → u ∈ S := by
  have w277002 : α b ≠ 0 := fun h => hb (by rw [hα (h.trans α.map_zero.symm), map_zero])
  let A := Localization.Away b
  let _ : Algebra A E := (IsLocalization.Away.lift b w277002.isUnit).toAlgebra
  let _ : Algebra A₀ E := α.toAlgebra
  have hA : ∀ a, algebraMap A E (algebraMap _ A a) = α a := IsLocalization.Away.lift_eq b w277002.isUnit
  have : IsScalarTower A₀ A E := .of_algebraMap_eq fun a => (hA a).symm
  have hi : Function.Injective (algebraMap A E) := (injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨⟨c, s⟩, e⟩ := IsLocalization.surj (Submonoid.powers b) a
    have h1 := congrArg (algebraMap A E) e
    rw [map_mul, ha, zero_mul, hA, eq_comm, map_eq_zero_iff _ hα] at h1
    rw [h1, map_zero] at e
    exact (IsLocalization.map_units A s).mul_left_eq_zero.1 e
  obtain ⟨ψ, hψ⟩ := w598703.w034071.w605463 A (integralClosure A E) L (fun a a' h => hi (congrArg Subtype.val h))
    (IsLocalization.Away.lift b hb.isUnit)
  refine ⟨(integralClosure A E).toSubring, (algebraMap A (integralClosure A E)).comp (algebraMap _ A), ψ, hA,
    fun a => (hψ _).trans (IsLocalization.Away.lift_eq b hb.isUnit a), fun m u ⟨c, hc⟩ h => ?_⟩
  have h1 : IsIntegral A (α m.leadingCoeff * u) := (isIntegral_leadingCoeff_smul m u h).tower_top
  have h2 := congrArg (algebraMap A E) (IsLocalization.Away.mul_invSelf (S := A) b)
  rw [map_mul, hA, map_one] at h2
  have h3 := (isIntegral_algebraMap (x := IsLocalization.Away.invSelf (S := A) b * algebraMap _ A c)).mul h1
  rwa [map_mul, hA, ← mul_assoc, mul_assoc _ (α c), ← map_mul, mul_comm c, ← hc, mul_comm _ (α b), h2,
    one_mul] at h3

end R

open R

theorem w175995 : w243048 := by
  classical
  intro K F I ι _ _ _ _ _ M δ t η m G hI hι hM h2 hm hG w400965
  let gen : (I → ℕ) → (ι → ℕ) → F := fun β γ => (∏ i, t i ^ β i) * ∏ j, η j ^ γ j
  let U : ℕ → Submodule K F := fun B => Submodule.span K
    (Set.range fun p : (I → Fin (B + 1)) × (ι → Fin δ) => gen (fun i => p.1 i) fun j => p.2 j)
  have mem : ∀ B β γ, (∀ i, β i ≤ B) → (∀ j, γ j < δ) → gen β γ ∈ U B := fun B β γ h h' =>
    Submodule.subset_span ⟨(fun i => ⟨β i, Nat.lt_succ_of_le (h i)⟩, fun j => ⟨γ j, h' j⟩), rfl⟩
  have ind : ∀ x B B', (∀ β γ, (∀ i, β i ≤ B) → (∀ j, γ j < δ) → x * gen β γ ∈ U B') → ∀ u ∈ U B, x * u ∈ U B' :=
    fun x B B' h u hu => (Submodule.span_le (p := (U B').comap (LinearMap.mulLeft K x))).2
      (by rintro _ ⟨p, rfl⟩; exact h _ _ (fun i => Nat.le_of_lt_succ (p.1 i).2) fun j => (p.2 j).2) hu
  have mt : ∀ {e} {a : MvPolynomial I K}, a.totalDegree ≤ e → ∀ B, ∀ u ∈ U B, aeval t a * u ∈ U (B + e) := fun ha B u hu => by
    simpa using w937959 (U := U) (b := 1) (c := 1) (y := t) (fun B => ind _ _ _ fun β γ h h' => by
      rw [one_mul]; exact mem _ _ _ (fun i => (h i).trans B.le_succ) h') (fun i B => ind _ _ _ fun β γ h h' => by
        convert mem (B + 1) (β + Pi.single i 1) γ (fun k => add_le_add (h k) (by
          rw [Pi.single_apply]; split_ifs <;> simp)) h' using 1
        simp only [gen, Pi.add_apply, pow_add, prod_mul_distrib]
        simp [Pi.single_apply]; ring) ha B u hu
  have st : ∀ j B, ∀ u ∈ U B, aeval t (m j).leadingCoeff * η j * u ∈ U (B + δ) := fun j B => ind _ _ _ fun β γ h h' => by
    have e : ∀ r, gen β (Function.update γ j r) = η j ^ r * ((∏ i, t i ^ β i) * ∏ k ∈ univ.erase j, η k ^ γ k) := fun r => by
      simp only [gen]
      rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self, mul_left_comm]
      congr 2
      exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    have e' := fun r (hr : r < δ) k => mt ((hm j).2.1 k) B _ (e r ▸ mem B β (Function.update γ j r) h fun k => by
      rw [Function.update_apply]; split_ifs; exacts [hr, h' k])
    rw [← Function.update_eq_self j γ, e, mul_assoc, ← mul_assoc (η j), ← pow_succ']
    rcases (Nat.succ_le_of_lt (h' j)).lt_or_eq with l | l
    · exact e' _ l _
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hm j).1
      have z := (hm j).2.2.2
      rw [w369815, Polynomial.eval₂_eq_sum_range, sum_range_succ] at z
      rw [show γ j + 1 = _ from l.trans hr, pow_add, mul_assoc, ← mul_assoc (aeval t _),
        show aeval t (m j).leadingCoeff * η j ^ (m j).natDegree = _ from eq_neg_of_add_eq_zero_right z, neg_mul, sum_mul]
      exact neg_mem (sum_mem fun k hk => by
        convert e' (k + r) (by have := mem_range.1 hk; omega) k using 1
        simp [pow_add, mul_assoc])
  have dl : ∀ s : Finset ι, (∏ j ∈ s, (m j).leadingCoeff).totalDegree ≤ s.card * δ := fun s =>
    (totalDegree_finsetProd _ _).trans (sum_le_card_nsmul _ _ δ fun j _ => (hm j).2.1 _)
  have w277002 : aeval t (∏ j, (m j).leadingCoeff) ≠ 0 := by rw [map_prod]; exact prod_ne_zero_iff.2 fun j _ => (hm j).2.2.1
  have w894435 := fun e (H : MvPolynomial ι K) => w937959 (U := U) (c := M * δ) (y := η) (e := e) (G := H)
    (mt ((dl univ).trans (Nat.mul_le_mul_right _ hι))) fun j B u hu => by
      obtain ⟨M', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := M) (by have := Fintype.card_pos_iff.2 ⟨j⟩; omega)
      convert mt (e := M' * δ) ((dl (univ.erase j)).trans (Nat.mul_le_mul_right _ (by simp; omega))) _ _ (st j B u hu) using 1
      · ring_nf
      · rw [← mul_prod_erase _ _ (mem_univ j), map_mul]; ring
  generalize aeval t (∏ j, (m j).leadingCoeff) = b at w277002 w894435
  obtain ⟨L, hL⟩ : ∃ L, L = (2 * δ) ^ M := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = M * δ * (L * δ) := ⟨_, rfl⟩
  have : FiniteDimensional K (U (B + B)) := FiniteDimensional.span_of_finite K (Set.finite_range _)
  obtain ⟨c, hc, p0, hp⟩ := Fintype.not_linearIndependent_iff.1 (fun li => by
    have h1 := li.fintype_card_le_finrank.trans (finrank_range_le_card _)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h1
    have h3 : (B + B + 1) ^ Fintype.card I ≤ 2 ^ M * (B + 1) ^ Fintype.card I :=
      (Nat.pow_le_pow_left (by omega : _ ≤ 2 * (B + 1)) _).trans (by
        rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hI))
    have h4 := h1.trans (Nat.mul_le_mul h3 (Nat.pow_le_pow_right (by omega) hι))
    rw [mul_right_comm, ← mul_pow, ← hL] at h4
    exact (Nat.le_of_mul_le_mul_right h4 (by positivity)).not_gt L.lt_succ_self :
      ¬ LinearIndependent K fun p : Fin (L + 1) × (I → Fin (B + 1)) => (⟨_, by
        have := w894435 (L * δ) (G ^ (p.1 : ℕ)) ((totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.le_of_lt_succ p.1.2) hG)) B _
          (mem B (fun i => p.2 i) 0 (fun i => Nat.le_of_lt_succ (p.2 i).2) fun _ => lt_of_lt_of_le two_pos h2)
        rwa [← hB] at this⟩ : U (B + B)))
  let ex : (I → Fin (B + 1)) → I →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun i => β i
  let w669257 : Polynomial (MvPolynomial I K) := ∑ p, Polynomial.monomial (p.1 : ℕ) (monomial (ex p.2) (c p))
  have w588463 : w669257 ≠ 0 := fun z => hp (by
    have := congrArg (fun R => (Polynomial.coeff R p0.1).coeff (ex p0.2)) z
    simp only [w669257, Polynomial.finsetSum_coeff, coeff_sum, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rwa [sum_eq_single p0 (fun p _ ne => by
      rw [Polynomial.coeff_monomial]
      split_ifs with e
      · exact (coeff_monomial _ _ _).trans (if_neg fun e' => ne (Prod.ext (Fin.ext e)
          (funext fun i => Fin.ext (DFunLike.congr_fun e' i))))
      · rfl) (by simp), Polynomial.coeff_monomial_same, coeff_monomial, if_pos rfl] at this)
  obtain ⟨R, e, nd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd w669257 w588463 0
  rw [map_zero, sub_zero] at e nd
  refine ⟨R, fun z => nd (Polynomial.X_dvd_iff.2 z), ?_, ?_⟩
  · rw [← Polynomial.coeff_X_pow_mul R (w669257.rootMultiplicity 0) 0, ← e, Polynomial.finsetSum_coeff]
    refine totalDegree_finsetSum_le fun p _ => ?_
    rw [Polynomial.coeff_monomial]
    split_ifs
    · refine (totalDegree_monomial_le _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => Nat.le_of_lt_succ (p.2 i).2).trans ?_)
      calc _ ≤ δ * B := Nat.mul_le_mul_right _ ((card_le_univ _).trans (hI.trans hM))
        _ ≤ δ * (δ * δ * ((δ * δ) ^ M * δ)) := by rw [hB, hL]; gcongr
        _ = _ := by ring
    · simp
  · have z : b ^ (L * δ) * w369815 t (aeval η G) w669257 = 0 := by
      have := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at this
      rw [← this, w369815, Polynomial.eval₂_finsetSum, mul_sum]
      exact sum_congr rfl fun p _ => by
        simp [gen, ex, aeval_monomial, Finsupp.prod_fintype, Algebra.smul_def]; ring
    rw [e, w369815, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at z
    exact (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_left (pow_ne_zero _ w277002))).resolve_left (pow_ne_zero _ w400965)

theorem w452618 : w976268 := by
  intro K Ω F I ι _ _ _ _ _ _ _ t z y m ht hm
  let w := algebraMap F (AlgebraicClosure F)
  have hα : Function.Injective (aeval t : _ →ₐ[K] Ω).toRingHom := ht
  have lc : ∀ j, (w.comp (aeval z : _ →ₐ[K] F).toRingHom) (m j).leadingCoeff ≠ 0 := fun j => (map_ne_zero w).2 (hm j).1
  obtain ⟨S, χ, ψ, h1, h2, h3⟩ := spec _ (w.comp (aeval z : _ →ₐ[K] F).toRingHom) hα
    (b := ∏ j, (m j).leadingCoeff) (by rw [map_prod]; exact prod_ne_zero_iff.2 fun j _ => lc j)
  have e1 := RingHom.ext (f := S.subtype.comp χ) h1
  have e2 := RingHom.ext (f := ψ.comp χ) h2
  have key : ∀ j, ∃ r : S, w369815 t r (m j) = 0 ∧ ψ r = w (y j) := fun j => by
    have h4 := (IsAlgClosed.splits (((m j).map χ).map S.subtype)).eq_prod_roots
    have h5 : ∀ r ∈ (((m j).map χ).map S.subtype).roots, w369815 t r (m j) = 0 := fun r hr => by
      rw [w369815, ← e1, ← Polynomial.eval_map, ← Polynomial.map_map]; exact (Polynomial.mem_roots'.1 hr).2
    generalize (((m j).map χ).map S.subtype).roots = s at h4 h5
    lift s to Multiset S using fun r hr => h3 _ r (dvd_prod_of_mem _ (mem_univ j)) (h5 r hr)
    have w911673 : (m j).map χ = Polynomial.C (χ (m j).leadingCoeff) *
        (s.map fun r => Polynomial.X - Polynomial.C r).prod := Polynomial.map_injective S.subtype
      Subtype.val_injective (h4.trans (by
        rw [Polynomial.map_map, Polynomial.leadingCoeff_map_of_injective (e1 ▸ hα)]
        simp [Polynomial.map_multiset_prod]))
    have h7 := congrArg w (hm j).2
    rw [w369815, Polynomial.hom_eval₂, map_zero, ← e2, ← Polynomial.eval₂_map, w911673, Polynomial.eval₂_mul, Polynomial.eval₂_C, h2,
      mul_eq_zero_iff_left (lc j), Polynomial.eval₂_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h7
    obtain ⟨r, hr, w376869⟩ := Multiset.mem_map.1 h7
    exact ⟨r, h5 _ (Multiset.mem_map_of_mem _ hr), (sub_eq_zero.1 (by simpa using w376869)).symm⟩
  choose r hr hr' using key
  refine ⟨fun j => r j, hr, fun G hG => w.injective ?_⟩
  let ev := eval₂Hom (χ.comp C) (Sum.elim (fun i => χ (X i)) r)
  have a1 : S.subtype.comp ev = (aeval (Sum.elim t fun j => (r j : Ω)) : _ →ₐ[K] Ω) :=
    ringHom_ext (fun a => by simp [ev, h1]) (by rintro (i | i) <;> simp [ev, h1])
  have a2 : ψ.comp ev = w.comp (aeval (Sum.elim z y) : _ →ₐ[K] F) :=
    ringHom_ext (fun a => by simp [ev, h2]) (by rintro (i | i) <;> simp [ev, h2, hr'])
  have a3 : ev G = 0 := Subtype.ext ((RingHom.congr_fun a1 G).trans hG)
  exact (RingHom.congr_fun a2 G).symm.trans (by simp [a3])

end

end w510821
