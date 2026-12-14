module
public import P.M63737
public import P.M25666
public import P.M72242
import P.M91905
import P.M76427

@[expose] public section

namespace w387988

open UpperHalfPlane

section w975521

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private lemma w067856 {S : Type} [CommRing S] (φ : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map φ (w072594 E y) = w072594 E (φ ∘ y) := by
  simp [w072594, map_prod, map_sub, map_sum, map_mul]

private lemma w805072 {E : Finset (Equiv.Perm ι)} {e : Equiv.Perm ι} (he : e ∉ E)
    (y : ι → R) : w072594 (insert e E) y =
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) *
        w072594 E y := by
  unfold w072594
  rw [Finset.prod_insert he]

private lemma w015789 (y : ι → R) (e : Equiv.Perm ι)
    (Q : MvPolynomial (Option ι) R) (m : Option ι →₀ ℕ) :
    ((MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) * Q).coeff m =
      (if none ∈ m.support then Q.coeff (m - Finsupp.single none 1) else 0) -
        ∑ a, y (e a) * (if some a ∈ m.support then Q.coeff (m - Finsupp.single (some a) 1)
          else 0) := by
  rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', Finset.sum_mul,
    MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (MvPolynomial.X _) (MvPolynomial.C _), mul_assoc, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X_mul']

private lemma w725633 (E : Finset (Equiv.Perm ι)) (y : ι → R)
    (m : Option ι →₀ ℕ) (hm : E.card < m none) : (w072594 E y).coeff m = 0 := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm
    simp [w072594, MvPolynomial.coeff_one, Ne.symm hm0]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he] at hm
    rw [w805072 he, w015789]
    have h1 : (if none ∈ m.support then (w072594 s y).coeff (m - Finsupp.single none 1)
        else 0) = 0 := by
      split_ifs
      · exact ih _ (by simp; omega)
      · rfl
    rw [h1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · rw [ih _ (by simp; omega), mul_zero]
    · rw [mul_zero]

private lemma w586036 (E : Finset (Equiv.Perm ι)) (t : R) (y : ι → R)
    (m : Option ι →₀ ℕ) :
    (w072594 E fun i => t * y i).coeff m =
      t ^ (E.card - m none) * (w072594 E y).coeff m := by
  induction E using Finset.induction_on generalizing m with
  | empty => simp [w072594]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hL := w015789 (fun i => t * y i) e (w072594 s fun i => t * y i) m
    rw [w805072 he, w805072 he, hL, w015789]
    have hA : (if none ∈ m.support then
          (w072594 s fun i => t * y i).coeff (m - Finsupp.single none 1) else 0) =
        t ^ (s.card + 1 - m none) * (if none ∈ m.support then
          (w072594 s y).coeff (m - Finsupp.single none 1) else 0) := by
      split_ifs with h
      · rw [ih]
        have hn : m none ≠ 0 := Finsupp.mem_support_iff.1 h
        have hδ : (m - Finsupp.single none 1 : Option ι →₀ ℕ) none = m none - 1 := by simp
        rw [hδ]
        by_cases hle : m none - 1 ≤ s.card
        · rw [show s.card - (m none - 1) = s.card + 1 - m none by omega]
        · rw [w725633 s y _ (by rw [hδ]; omega), mul_zero, mul_zero]
      · rw [mul_zero]
    have hB : ∀ a, t * y (e a) * (if some a ∈ m.support then
          (w072594 s fun i => t * y i).coeff (m - Finsupp.single (some a) 1) else 0) =
        t ^ (s.card + 1 - m none) * (y (e a) * (if some a ∈ m.support then
          (w072594 s y).coeff (m - Finsupp.single (some a) 1) else 0)) := by
      intro a
      split_ifs
      · rw [ih]
        have hδ : (m - Finsupp.single (some a) 1 : Option ι →₀ ℕ) none = m none := by simp
        rw [hδ]
        by_cases hle : m none ≤ s.card
        · rw [show s.card + 1 - m none = s.card - m none + 1 by omega, pow_succ]
          ring
        · rw [w725633 s y _ (by rw [hδ]; omega)]
          ring
      · ring
    rw [hA, Finset.sum_congr rfl fun a _ => hB a, ← Finset.mul_sum, ← mul_sub]

end w975521

section Series

private lemma w437414 {p A : ℕ} {α : Type} (s : Finset α) {f : α → ℍ → ℂ}
    {φ : α → PowerSeries ℂ} (h : ∀ i ∈ s, w166815 p A (f i) (φ i)) :
    w166815 p A (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, φ i) := by
  intro τ
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact hasSum_sum fun i hi => h i hi τ

private lemma w183763 (p : ℕ) : w166815 p 0 (fun _ => 1) 1 := by
  intro τ
  simp only [pow_zero, mul_one, PowerSeries.coeff_one]
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext n
  split_ifs <;> simp_all

private lemma w166815.w317244 {p : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hf : w166815 p 0 f φ) (hg : w166815 p 0 g φ) : f = g := by
  funext τ
  have h1 := hf τ
  have h2 := hg τ
  simp only [pow_zero, one_mul] at h1 h2
  exact h1.unique h2

private def w338673 (p : ℕ) (hp : 0 < p) : Subring (PowerSeries ℂ) where
  carrier := {φ | ∃ f : ℍ → ℂ, w166815 p 0 f φ}
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.mul hp hg⟩
  one_mem' := ⟨_, w183763 p⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  zero_mem' := ⟨fun _ => 0, fun τ => by simp⟩
  neg_mem' := by
    rintro φ ⟨f, hf⟩
    have e : PowerSeries.C (-1 : ℂ) * φ = -φ := by simp
    exact ⟨_, e ▸ hf.v305283 (-1)⟩

private lemma w334109 {p : ℕ} {hp : 0 < p} {φ : PowerSeries ℂ} :
    φ ∈ w338673 p hp ↔ ∃ f : ℍ → ℂ, w166815 p 0 f φ := Iff.rfl

private noncomputable def w357469 {p : ℕ} {hp : 0 < p} (φ : w338673 p hp) : ℍ → ℂ :=
  (w334109.1 φ.2).choose

private lemma w534954 {p : ℕ} {hp : 0 < p} (φ : w338673 p hp) : w166815 p 0 (w357469 φ) φ :=
  (w334109.1 φ.2).choose_spec

private noncomputable def w033706 (p : ℕ) (hp : 0 < p) : w338673 p hp →+* (ℍ → ℂ) where
  toFun := w357469
  map_one' := (w534954 1).w317244 (w183763 p)
  map_mul' φ ψ := (w534954 (φ * ψ)).w317244 ((w534954 φ).mul hp (w534954 ψ))
  map_zero' := (w534954 0).w317244 fun τ => by simp
  map_add' φ ψ := (w534954 (φ + ψ)).w317244 ((w534954 φ).add (w534954 ψ))

private lemma w804745 {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : w935909 1 1 w949631 fun n => (c n : ℂ)) :
    w166815 p p w949631 (w940432 ℂ p c) := by
  intro τ
  set T := Function.Periodic.qParam p (τ : ℂ)
  have hq : Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) = T ^ p := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [T, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h := hc.2 τ
  rw [hq, pow_one] at h
  have hinj : Function.Injective fun n : ℕ => p * n := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hp hab
  refine (hinj.hasSum_iff fun r hr => ?_).1 ?_
  · have hd : ¬ p ∣ r := fun ⟨k, hk⟩ => hr ⟨k, hk.symm⟩
    simp [w940432, PowerSeries.coeff_mk, hd]
  · convert h using 2 with n
    simp [w940432, PowerSeries.coeff_mk, pow_mul, Nat.mul_div_cancel_left n hp]

end Series

theorem w260765 {p : ℕ} (hp : 0 < p) {A : Subring ℂ} {ι : Type}
    [Fintype ι] (E : Finset (Equiv.Perm ι)) (f : ι → ℍ → ℂ) (S : ι → PowerSeries A)
    (hS : ∀ i, w166815 p p (f i) ((S i).map A.subtype))
    (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, w072594 E (fun i => f i τ) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (w949631 τ)) H)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc : w935909 1 1 w949631 fun n => (c n : ℂ))
    (m : Option ι →₀ ℕ) :
    (H.coeff m).natDegree ≤ E.card - m none ∧
      (w072594 E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          w940432 A p c ^ i := by
  classical
  set h := H.coeff m with hh
  set N := h.natDegree with hN
  set d := E.card - m none with hd
  set Φ := (w072594 E S).coeff m with hΦ
  set J := w940432 ℂ p c with w094489
  let g : ι → ℍ → ℂ := fun i τ => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
  have hg : ∀ i, w166815 p 0 (g i) ((S i).map A.subtype) := fun i τ => by
    simpa only [g, pow_zero, one_mul] using hS i τ
  let S₀ : ι → w338673 p hp := fun i => ⟨(S i).map A.subtype, g i, hg i⟩
  have w569101 : ∀ i, w033706 p hp (S₀ i) = g i := fun i => (w534954 (S₀ i)).w317244 (hg i)
  set P := w072594 E S₀ with hP
  have w950382 : ((P.coeff m : w338673 p hp) : PowerSeries ℂ) = Φ.map A.subtype := by
    have e := congrArg (fun Q : MvPolynomial (Option ι) (PowerSeries ℂ) => Q.coeff m)
      ((w067856 (w338673 p hp).subtype E S₀).trans
        (w067856 (PowerSeries.map A.subtype) E S).symm)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at e
    exact e
  have w107972 : ∀ τ, (w072594 E fun i => g i τ).coeff m = w033706 p hp (P.coeff m) τ := by
    intro τ
    have e : w072594 E (fun i => g i τ) =
        MvPolynomial.map ((Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (w033706 p hp)) P := by
      rw [hP, w067856]
      congr 1
      funext i
      show g i τ = w033706 p hp (S₀ i) τ
      rw [w569101]
    rw [e, MvPolynomial.coeff_map]
    rfl
  have w036682 : w166815 p 0 (fun τ => (w072594 E fun i => g i τ).coeff m)
      (Φ.map A.subtype) := by
    have e := w534954 (P.coeff m)
    rw [w950382] at e
    convert e using 1
    funext τ
    exact w107972 τ
  let F : ℍ → ℂ := fun τ => Polynomial.eval₂ A.subtype (w949631 τ) h
  have hF : w166815 p (p * d) F (Φ.map A.subtype) := by
    intro τ
    have e2 : (w072594 E fun i => g i τ).coeff m =
        (Function.Periodic.qParam p (τ : ℂ) ^ p) ^ d * F τ := by
      rw [show (fun i => g i τ) = fun i => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
        from rfl, w586036, hH τ, MvPolynomial.coeff_map]
      rfl
    rw [pow_mul, ← e2]
    simpa only [pow_zero, one_mul] using w036682 τ
  have w777637 : ∀ K, d ≤ K →
      w166815 p (p * K) F (PowerSeries.X ^ (p * (K - d)) * Φ.map A.subtype) := by
    intro K hK
    have e := hF.w226038 (p * (K - d))
    rwa [← mul_add, Nat.add_sub_cancel' hK] at e
  have w513829 := w804745 hp hc
  have hji : ∀ K i, i ≤ K →
      w166815 p (p * K) (fun τ => w949631 τ ^ i) (PowerSeries.X ^ (p * (K - i)) * J ^ i) := by
    intro K i hi
    have e := (w513829.pow hp i).w226038 (p * (K - i))
    rwa [mul_comm i p, ← mul_add, Nat.add_sub_cancel' hi] at e
  have w715850 : ∀ K, N ≤ K → w166815 p (p * K) F (∑ i ∈ Finset.range (N + 1),
      PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (K - i)) * J ^ i)) := by
    intro K hK
    have e := w437414 (Finset.range (N + 1)) fun i hi =>
      (hji K i (by rw [Finset.mem_range] at hi; omega)).v305283 (A.subtype (h.coeff i))
    convert e using 1
    funext τ
    exact Polynomial.eval₂_eq_sum_range _ _
  have w632629 : PowerSeries.constantCoeff J = 1 := by
    simp [w094489, w940432, PowerSeries.constantCoeff_mk, hc0]
  have w070265 : N ≤ d := by
    by_contra hlt'
    have hlt : d < N := not_le.1 hlt'
    have e := congrArg PowerSeries.constantCoeff
      (w166815.v633342 hp (w777637 N hlt.le) (w715850 N le_rfl))
    have hpos : p * (N - d) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
    have w220495 : ∀ i ∈ Finset.range N, PowerSeries.constantCoeff
        (PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (N - i)) * J ^ i)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : p * (N - i) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
      simp [hi']
    rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero w220495] at e
    simp [hpos, w632629] at e
    have e' : h.coeff N = 0 := by exact_mod_cast e.symm
    have w767044 : h = 0 := Polynomial.leadingCoeff_eq_zero.1 e'
    have : N = 0 := by rw [hN, w767044, Polynomial.natDegree_zero]
    omega
  refine ⟨w070265, ?_⟩
  have w214820 := w166815.v633342 hp (w777637 d le_rfl) (w715850 d w070265)
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul] at w214820
  have w082429 : PowerSeries.map A.subtype (w940432 A p c) = J := by
    ext r
    simp only [w094489, w940432, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  apply PowerSeries.map_injective A.subtype Subtype.val_injective
  rw [w214820]
  simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, w082429, mul_assoc]

end w387988
