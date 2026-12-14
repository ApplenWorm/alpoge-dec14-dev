module
public import P.M89751
public import P.M36751
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.w056610.w637777 w439130.w329409.v864631
open Fintype (card)

namespace w983540

variable {M γ : Type} [Field M] [CharZero M]

theorem w667719 (x : M) (y : γ → M) (H : MvPolynomial (Option γ) ℤ) :
    aeval (fun o : Option γ => o.elim x y) H = ((optionEquivLeft ℤ γ H).map (aeval y).toRingHom).eval x := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w731817 {y : γ → M} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aeval y : MvPolynomial γ ℤ →ₐ[ℤ] M) :=
  hy.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int

theorem w611022 {σ : Type} {g h c : ℕ} {F : MvPolynomial σ ℤ} (hF : v992012 g F) (hc : c ≤ 2 ^ h) :
    v992012 (h + g) (c • F) := by
  have hC : v992012 h (C (c : ℤ) : MvPolynomial σ ℤ) :=
    (w951798 σ σ h h 0 0).2.2.2.1 c (by simpa using hc)
  have e : c • F = C (c : ℤ) * F := by rw [map_natCast, nsmul_eq_mul]
  rw [e]
  exact (w951798 σ σ h g (C (c : ℤ)) F).2.2.2.2.2.2.1 hC hF

theorem w322671 {g : ℕ} {Q : Polynomial (MvPolynomial γ ℤ)} (hQ : w596923 g Q)
    (j n : ℕ) : v992012 (g * g + g) ((Polynomial.derivative^[j] Q).coeff n) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases h0 : Q.coeff (n + j) = 0
  · rw [h0, smul_zero]
    exact (w951798 γ γ _ 0 0 0).2.1
  have hle : n + j ≤ g := (Polynomial.le_natDegree_of_ne_zero h0).trans hQ.1
  refine w611022 (hQ.2 _) ?_
  calc (n + j).descFactorial j ≤ (n + j) ^ j := Nat.descFactorial_le_pow _ _
    _ ≤ (2 ^ g) ^ j := Nat.pow_le_pow_left (hle.trans Nat.lt_two_pow_self.le) j
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem w129875 {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : w854558 g y x) :
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ g ∧
      (∀ j n, v992012 (g * g + g) ((Polynomial.derivative^[j] P).coeff n)) ∧ aeval y P.leadingCoeff ≠ 0 ∧
        (P.map (aeval y).toRingHom).eval x = 0 ∧ (P.map (aeval y).toRingHom).derivative.eval x ≠ 0 := by
  classical
  obtain ⟨H, w152520, w954584, w708344⟩ := hx
  set Q := optionEquivLeft ℤ γ H with w282223
  have hQ : w596923 g Q := (w951798 γ γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H w954584
  set f : MvPolynomial γ ℤ →+* M := (aeval y).toRingHom with w059655
  have hf : Function.Injective f := w731817 hy
  have w307765 : Q ≠ 0 := fun h => w152520 ((optionEquivLeft ℤ γ).injective (h.trans (map_zero _).symm))
  set w437522 := Q.map f with w287516
  have w780358 : w437522 ≠ 0 := by rw [Ne, w287516, Polynomial.map_eq_zero_iff hf]; exact w307765
  have w331584 : w437522.eval x = 0 := by rw [w287516, w059655, ← w667719]; exact w708344
  have ex : ∃ j, (Polynomial.derivative^[j] w437522).eval x ≠ 0 := by
    refine ⟨w437522.natDegree, ?_⟩
    have w795580 : (Polynomial.derivative^[w437522.natDegree] w437522).natDegree ≤ 0 :=
      (Polynomial.natDegree_iterate_derivative w437522 w437522.natDegree).trans (by omega)
    rw [Polynomial.eq_C_of_natDegree_le_zero w795580, Polynomial.eval_C, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.leadingCoeff_ne_zero.2 w780358)
  have hm0 : Nat.find ex ≠ 0 := fun h => (h ▸ Nat.find_spec ex) w331584
  set k := Nat.find ex - 1
  have hk : (Polynomial.derivative^[k] w437522).eval x = 0 := not_not.1 (Nat.find_min ex (by omega))
  have w578897 : (Polynomial.derivative (Polynomial.derivative^[k] w437522)).eval x ≠ 0 := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative k w437522]
    have hk' : k.succ = Nat.find ex := by omega
    rw [hk']
    exact Nat.find_spec ex
  have w022361 : (Polynomial.derivative^[k] Q).map f = Polynomial.derivative^[k] w437522 :=
    (Polynomial.iterate_derivative_map Q f k).symm
  have hP0 : Polynomial.derivative^[k] Q ≠ 0 := by
    rintro h
    rw [h, Polynomial.map_zero] at w022361
    rw [← w022361, Polynomial.derivative_zero, Polynomial.eval_zero] at w578897
    exact w578897 rfl
  refine ⟨Polynomial.derivative^[k] Q, (Polynomial.natDegree_iterate_derivative Q k).trans (by have := hQ.1; omega),
    fun j n => ?_, ?_, by rw [w022361]; exact hk, by rw [w022361]; exact w578897⟩
  · rw [← Function.iterate_add_apply]
    exact w322671 hQ _ n
  · have := hf.ne (Polynomial.leadingCoeff_ne_zero.2 hP0)
    rwa [map_zero] at this

theorem w436073 {y : γ → M} {P : Polynomial (MvPolynomial γ ℤ)} (hl : aeval y P.leadingCoeff ≠ 0) :
    (P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).Monic := by
  have e : (P.map (aeval y).toRingHom).leadingCoeff = aeval y P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  rw [← e]
  exact Polynomial.monic_mul_leadingCoeff_inv fun h => hl (by rw [← e, h, Polynomial.leadingCoeff_zero])

theorem w454122 {y : γ → M} {s : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (hb : ∀ n, v992012 s (P.coeff n))
    (hl : aeval y P.leadingCoeff ≠ 0) (n : ℕ) :
    w913216 s y ((P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).coeff n) := by
  refine ⟨P.coeff n, P.leadingCoeff, hb n, hb _, hl, ?_⟩
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  field_simp

theorem w592472 {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : w854558 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, w152520, -, w708344⟩ := hx
  by_contra h
  have hind := (hy.option_iff_transcendental x).2 h
  have w428092 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind (by rw [MvPolynomial.aeval_map_algebraMap, map_zero]; exact w708344)
  exact w152520 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (w428092.trans (map_zero _).symm))

theorem w439887 {y : γ → M} {x : M} (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x)
    (F : MvPolynomial (Option γ) ℤ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (aeval (fun o : Option γ => o.elim x y) F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simpa using isAlgebraic_algebraMap (A := M) (r : Algebra.adjoin ℚ (Set.range y))
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p o hp =>
    rw [map_mul]
    refine hp.mul ?_
    cases o with
    | none => simpa using hx
    | some i =>
      simpa using isAlgebraic_algebraMap (A := M)
        (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range y))

theorem v022012 {a : ℕ} {G : ℕ → ℕ} (hT : w733139 a G) (g : ℕ) : 2 * (g * g + g) + 2 ≤ G g := by
  refine le_trans ?_ ((Nat.pow_le_pow_left (by omega : g + 2 ≤ a + g + 2) 4).trans (hT.w609506 g))
  have h : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
  have h2 : 2 ≤ (g + 2) ^ 2 := le_trans (by omega : 2 ≤ g + 2) (Nat.le_self_pow (by norm_num) _)
  have h3 : 2 * (g * g + g) + 2 ≤ (g + 2) ^ 2 * 2 := by
    rw [show (g + 2) ^ 2 = (g + 2) * (g + 2) by ring]
    nlinarith
  rw [h]
  exact h3.trans (Nat.mul_le_mul_left _ h2)

end w983540

open w983540 in
theorem w859628 : w983540 := by
  intro w937357 w810432 a G G' w424931 M γ ι _ _ _ O n g t e ξ R hO ht hn he hR
  have hT := w424931.1
  set y : γ → M := t ∘ e with w964859
  have hy : AlgebraicIndependent ℚ y := ht.1.comp e he
  have w727006 := hT.field M n t ht hn
  have hγ : card γ ≤ a := (Fintype.card_le_of_injective e he).trans (by rw [Fintype.card_fin]; exact hn)
  have coef : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {s : ℕ} {c : M}, s ≤ G' g → c ≠ 0 →
      w913216 s y c → (c ∈ R ∨ c⁻¹ ∈ R) ∧ IsIntegral R (D c / c) := by
    rintro D hD s c hs hc ⟨u, v, hu, w573381, w961853, huv⟩
    have hu0 : aeval y u ≠ 0 := fun h => hc ((mul_eq_zero.1 (huv.trans h)).resolve_left w961853)
    have hq : w913216 (G' g) y c := ⟨u, v, w586498 hs hu, w586498 hs w573381, w961853, huv⟩
    have w751579 : w913216 (G' g) y c⁻¹ :=
      ⟨v, u, w586498 hs w573381, w586498 hs hu, hu0, by rw [← huv, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    refine ⟨?_, (hR.2.2.2 D hD).2 c hq⟩
    rcases O.mem_or_inv_mem c with h | h
    · exact Or.inl (hR.2.2.1 c hq h)
    · exact Or.inr (hR.2.2.1 c⁻¹ w751579 h)
  have w463900 : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : M, w854558 g y x →
      IsIntegral R (D x / x) := by
    intro D hD x hx
    by_cases hx0 : x = 0
    · rw [hx0, div_zero]
      exact isIntegral_zero
    obtain ⟨P, hPdeg, hPb, hPl, hPx, w513159⟩ := w129875 hy hx
    set p := P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹ with w008784
    have w527694 : p.Monic := w436073 hPl
    have hpx : p.eval x = 0 := by rw [w008784, Polynomial.eval_mul, hPx, zero_mul]
    have hpd : p.derivative.eval x = (P.map (aeval y).toRingHom).derivative.eval x * (aeval y P.leadingCoeff)⁻¹ := by
      rw [w008784, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul,
        Polynomial.eval_C]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact mul_ne_zero w513159 (inv_ne_zero hPl)
    set A : MvPolynomial (Option γ) ℤ := rename some P.leadingCoeff with w880115
    set B : MvPolynomial (Option γ) ℤ := X none * (optionEquivLeft ℤ γ).symm (Polynomial.derivative P) with w575850
    have w088162 : aeval (fun o : Option γ => o.elim x y) A = aeval y P.leadingCoeff := by
      rw [w880115, aeval_rename]
      rfl
    have w573568 : aeval (fun o : Option γ => o.elim x y) B = x * (P.map (aeval y).toRingHom).derivative.eval x := by
      rw [w575850, map_mul, aeval_X, w667719, AlgEquiv.apply_symm_apply, ← Polynomial.derivative_map]
      rfl
    have hB0 : aeval (fun o : Option γ => o.elim x y) B ≠ 0 := by
      rw [w573568]
      exact mul_ne_zero hx0 w513159
    have hBA : aeval (fun o : Option γ => o.elim x y) B * (x * p.derivative.eval x)⁻¹ =
        aeval (fun o : Option γ => o.elim x y) A := by
      rw [w573568, w088162, hpd]
      field_simp
    have hsA : v992012 (g * g + g) A :=
      (w951798 γ (Option γ) (g * g + g) 0 P.leadingCoeff 0).2.2.2.2.2.2.2.2.2.1 (hPb 0 P.natDegree) some
    have hsB : v992012 (2 * (g * g + g) + 2) B := by
      have hB' : v992012 (2 * (g * g + g) + 1) ((optionEquivLeft ℤ γ).symm (Polynomial.derivative P)) := by
        refine (w951798 γ γ (g * g + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_
        rw [AlgEquiv.apply_symm_apply]
        exact ⟨(Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans (hPdeg.trans (Nat.le_add_left _ _))),
          fun k => hPb 1 k⟩
      have hX1 : v992012 1 (X none : MvPolynomial (Option γ) ℤ) := (w951798 (Option γ) (Option γ) 1 1 0 0).2.2.1 none
      have := (w951798 (Option γ) (Option γ) 1 (2 * (g * g + g) + 1) (X none) _).2.2.2.2.2.2.1 hX1 hB'
      rwa [show 1 + (2 * (g * g + g) + 1) = 2 * (g * g + g) + 2 by ring] at this
    have w240261 := v022012 hT g
    have hquot : w913216 (G g) (fun o : Option γ => o.elim x y) (x * p.derivative.eval x)⁻¹ :=
      ⟨A, B, w586498 (by linarith) hsA, w586498 w240261 hsB, hB0, hBA⟩
    have hxt : w854558 g t x := by
      obtain ⟨H, w152520, w954584, w708344⟩ := hx
      refine ⟨rename (Option.map e) H, fun h => w152520 (rename_injective _ (Option.map_injective he)
        (h.trans (map_zero _).symm)), (w951798 (Option γ) (Option (Fin n)) g 0 H 0).2.2.2.2.2.2.2.2.2.1 w954584 _, ?_⟩
      have hcomp : (fun o : Option (Fin n) => o.elim x t) ∘ Option.map e = fun o : Option γ => o.elim x y := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, hcomp]
      exact w708344
    have am := hT.w496484 ⟨M, Fin n, t, ht.1⟩ g x x hxt hxt
    have hwt : ∀ l, w854558 (G g) t ((fun o : Option γ => o.elim x y) l) := by
      rintro (_ | i)
      · exact w968506 (hT.w016201 1 g) hxt
      · exact am.2.2.2.2.1 (e i)
    have hcard : card (Option γ) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_option]
      nlinarith
    have w034343 := w727006.quot (G g) (Option γ) _ _ hcard hwt hquot
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (x * p.derivative.eval x)⁻¹ := by
      have hxa := w592472 hy hx
      have w168702 : (x * p.derivative.eval x)⁻¹ =
          aeval (fun o : Option γ => o.elim x y) A / aeval (fun o : Option γ => o.elim x y) B :=
        eq_div_of_mul_eq hB0 (by rw [mul_comm]; exact hBA)
      rw [w168702, div_eq_mul_inv]
      exact (w439887 hxa A).mul (IsAlgebraic.inv_iff.2 (w439887 hxa B))
    have w185832 := w727006.base (G (G g)) γ y _ hy (fun l => w968506 (hT.w016201 1 _) (hwt (some l))) w034343 halg
    obtain ⟨Q, -, hQb, hQl, hQx, -⟩ := w129875 hy w185832
    set q := Q.map (aeval y).toRingHom * Polynomial.C (aeval y Q.leadingCoeff)⁻¹ with w603913
    have hqm : q.Monic := w436073 hQl
    have w255491 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by rw [w603913, Polynomial.eval_mul, hQx, zero_mul]
    have hs1 : g * g + g ≤ G' g := by
      have h1 : G g ≤ G' g := w424931.le (i := 1) (b := g) (b' := g) (by norm_num) le_rfl
      linarith
    have w344415 : G (G (G g)) * G (G (G g)) + G (G (G g)) ≤ G' g := by
      have h4 : G (G (G (G g))) ≤ G' g := w424931.le (i := 4) (b := g) (b' := g) (by norm_num) le_rfl
      have := v022012 hT (G (G (G g)))
      linarith
    refine w386923 D w937357 hR.1 (hR.2.2.2 D hD).1 w527694 hqm ?_ hx0 hpx hd w255491
    rintro c (hc | hc) <;> obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    · exact coef D hD hs1 (Polynomial.mem_support_iff.1 hk) (w454122 (fun n => hPb 0 n) hPl k)
    · exact coef D hD w344415 (Polynomial.mem_support_iff.1 hk) (w454122 (fun n => hQb 0 n) hQl k)
  have hfin : {x | w854558 g y x ∧ x ∈ O}.Finite := (w810432 M γ g y hy).1.subset fun x hx => hx.1
  set T := hfin.toFinset
  have w467158 : ∀ x, x ∈ (T : Set M) ↔ w854558 g y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set M) = Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set M), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs w290170 => le_sup_right (a := R) (Algebra.subset_adjoin ((w467158 s).2 ⟨hs, w290170⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs => w622437 le_sup_left (w463900 D hD s hs)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun z hz => ((w467158 z).1 hz).2) :
      R ⊔ Algebra.adjoin ℚ (T : Set M) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact w622437 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hrs, -⟩ := (w467158 r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (w924115 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (w622437 le_sup_left (w463900 D hD r hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu w573381 =>
      rw [map_add]
      exact hu.add w573381
    | mul u v hu' hv' hu w573381 =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((w924115 hu').mul w573381).add ((w924115 hv').mul hu)

end w439130.w777336
