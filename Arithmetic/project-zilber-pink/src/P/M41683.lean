module
public import P.M62172

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w557608
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem v501987 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  nontriviality S
  haveI := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  exact WittVector.coeff_frobenius_charP p x k

theorem w686955 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih, v501987 hp, ← pow_mul, pow_succ']

theorem w763474 (hp : (p : S) = 0) (i : ι → ℕ) (z : w300491 p ι S) (l : ι) (k : ℕ) :
    (w300491.v254319 i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  w686955 hp (i l) (z l) k

theorem w388720 (i : ι → ℕ) (x y : w300491 p ι S) : w300491.v254319 i (x + y) = w300491.v254319 i x + w300491.v254319 i y := by
  funext l
  simp only [w300491.v254319, Pi.add_apply, iterate_map_add]

omit [Fact p.Prime] in
theorem v650062 {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S]
    [Algebra A S] : (p : S) = 0 := by
  simpa using congrArg (algebraMap A S) hp

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem w588342 (v : v973332 dep) : (w317477 p dep A v.1.1).coeff v.1.2 = X v := by
  exact (congrFun (WittVector.coeff_mk p _) _).trans (dif_pos v.2)

theorem w360041 (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : w300491 p ι S)
    (Q : v129527 A dep) : ev A dep (w300491.v254319 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  show _ = ((ev A dep z).comp (expand p)) Q
  congr 1
  refine algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, expand_X, map_pow, w695311, w695311, w763474 (v650062 hp S), pow_one]

variable (p dep A) in
def w833319 (b : Bool) : w300491 p ι (MvPolynomial (Bool × v973332 dep) A) :=
  w300491.map ((rename (Prod.mk b) : v129527 A dep →ₐ[A] _) : v129527 A dep →+* MvPolynomial (Bool × v973332 dep) A)
    (w317477 p dep A)

theorem w041320 (hp : (p : A) = 0) (b : Bool) :
    w300491.map ((expand p (σ := Bool × v973332 dep) (R := A) :) : _ →+* _) (w833319 p dep A b) =
      w300491.v254319 (fun _ => 1) (w833319 p dep A b) := by
  funext l
  ext1 k
  rw [w763474 (v650062 hp _), pow_one]
  simp only [w300491.map, w833319, WittVector.map_coeff, w317477, WittVector.coeff_mk, RingHom.coe_coe]
  split_ifs
  · exact (congrArg (expand p) (rename_X _ _)).trans
      ((expand_X p _).trans (congrArg (· ^ p) (rename_X _ _).symm))
  · rw [map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

theorem w263481 {T : v129527 A dep}
    (h : ev A dep (w833319 p dep A false + w833319 p dep A true) T =
      ev A dep (w833319 p dep A false) T * ev A dep (w833319 p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : w300491 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × v973332 dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have ht : ∀ b l, WittVector.truncate (dep l) (w300491.map (ψ : _ →+* S) (w833319 p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, w300491.map, WittVector.map_coeff]
    change ψ (rename (Prod.mk b) ((w317477 p dep A l).coeff k)) = _
    rw [w588342 (⟨(l, k), k.2⟩ : v973332 dep)]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have h' := congrArg ψ h
  rwa [map_mul, w968919, w968919, w968919, w300491.v984210, w480998 (K := A) (ht false),
    w480998 (K := A) (ht true), w480998 (K := A) (z' := x + y) fun l => by
      simp only [Pi.add_apply, map_add, ht, cond_false, cond_true]] at h'

theorem w311458 {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A}
    (h : ∀ v, pderiv v T = 0) : ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := by
    intro a ha v
    by_contra w573381
    have h1 : 1 ≤ a v := Nat.one_le_iff_ne_zero.2 fun h0 => w573381 (h0 ▸ dvd_zero p)
    have e := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel h1] at e
    have hc := Nat.Coprime.cast (R := A) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 w573381)
    rw [hp, isCoprime_zero_left] at hc
    exact mem_support_iff.1 ha (hc.mul_left_eq_zero.1 e.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  conv_rhs => rw [T.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem w732893 (hp : (p : A) = 0) {T : v129527 A dep} (h : w190906 p (expand p T)) : w190906 p T where
  zero := by
    simpa only [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] using h.zero
  add := by
    refine w263481 (expand_injective (Fact.out : p.Prime).pos ?_)
    rw [map_mul, w968919, w968919, w968919, w300491.v984210, w041320 hp, w041320 hp,
      ← w388720, w360041 hp, w360041 hp, w360041 hp]
    exact h.add _ _ _

theorem w713245 [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : v129527 A dep}
    (h : w190906 p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : v129527 A dep, w190906 p T' ∧ expand p T' = T := by
  obtain ⟨T', rfl⟩ := w311458 hp fun v =>
    w279293 (p := p) (fun u _ => by rw [h.w445809, h1, C_0, zero_mul]) v rfl
  exact ⟨T', w732893 hp h, rfl⟩

end w357961.w560388.w846893.w557608
