module
public import P.M62172
public import P.M61187
import P.M41683
import P.M99666

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial w557608

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def v236714 (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : v129527 A dep :=
  w360443 c (dep l) (w300491.v254319 (fun _ => i) (w317477 p dep A) l) (C ν)

section w360443
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem w621345 (h : ∀ k < n, ξ.coeff k = η.coeff k) : w360443 c n ξ ν = w360443 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem w607681 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) :
    w360443 c n ξ ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [h k, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (Fact.out : p.Prime).pos n))]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

private theorem w627168 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) :
    w360443 c n ξ ν ^ p ^ n = 1 := by
  nontriviality S
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have : ExpChar S p := ExpChar.prime Fact.out
  have e := w401133 c n (iterateFrobenius S p n) ξ ν
  rw [iterateFrobenius_def, iterateFrobenius_def, hν] at e
  rw [e]
  exact w607681 hc fun k => by simp [(Fact.out : p.Prime).ne_zero]

end w360443

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fintype ι] [DecidableEq ι] in
private theorem w129107 (hp : (p : A) = 0) (l : ι) (i k : ℕ) (h : k < dep l) :
    (w300491.v254319 (fun _ => i) (w317477 p dep A) l).coeff k = X (v910903 l k h) ^ p ^ i := by
  rw [w763474 (v650062 hp _), w588342 (p := p) ⟨(l, k), h⟩]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem w565426 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S]
    [Algebra A S] (z : w300491 p ι S) :
    ev A dep z (v236714 p dep c l i ν) =
      w360443 c (dep l) (w300491.v254319 (fun _ => i) z l) (algebraMap A S ν) := by
  refine (w401133 c (dep l) (ev A dep z : v129527 A dep →+* S) _ (C ν)).trans ?_
  rw [RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine w621345 fun k hk => ?_
  rw [WittVector.map_coeff, w129107 hp l i k hk, w763474 (v650062 hp S), map_pow,
    RingHom.coe_coe, w695311]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem w255917 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    v236714 p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (v910903 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [v236714, w360443, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [w129107 hp l i k k.2, monomial_eq, Finsupp.prod_single_index (by simp)]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem w600279 {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ Φ (Pi.single l (p ^ i))) : v236714 p dep c l i ν ∈ w557608.v463352 p dep Φ := by
  rw [w255917 hp]
  refine prod_mem fun k _ => sum_mem fun j _ => w646861 ?_
  rw [w306171, ← nsmul_eq_mul, ← pow_mul]
  convert nsmul_mem (SetLike.pow_mem_graded (p ^ (k : ℕ) * j) hν) (c j) using 2
  rw [← Pi.single_smul', smul_eq_mul]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
private theorem w215981 (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : v236714 p dep c l i ν ^ p ^ dep l = 1 :=
  w627168 hc (v650062 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem w060886 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (v236714 p dep c l i ν) = v236714 p dep c l (i + 1) ν := by
  refine (w401133 c (dep l) (expand p : v129527 A dep →ₐ[A] v129527 A dep).toRingHom _ (C ν)).trans ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C]
  refine w621345 fun k hk => ?_
  rw [WittVector.map_coeff, w129107 hp l i k hk, w129107 hp l (i + 1) k hk,
    RingHom.coe_coe, map_pow, expand_X]
  ring

omit [Fintype ι] in
private theorem w888851 (hc : w653020 p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : v973332 dep) :
    (v236714 p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [w255917 hp, w327219]
  · have key : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
        monomial (Finsupp.single (v910903 l k k.2) (p ^ 0 * j)) ((c j : A) * (ν ^ p ^ (k : ℕ)) ^ j) :
          v129527 A dep).coeff (Finsupp.single v 1) = if v910903 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 :=
      fun k => by
      rw [coeff_sum, Finset.sum_eq_single_of_mem 1]
      · by_cases w573381 : v910903 l k k.2 = v
        · subst w573381
          simp [hc.one]
        · rw [if_neg w573381, coeff_monomial, if_neg]
          rwa [pow_zero, one_mul, Finsupp.single_left_inj one_ne_zero]
      · exact Finset.mem_range.2 (one_lt_pow₀ hp1 (by have := k.2; omega))
      · intro j _ hj
        rw [coeff_monomial, if_neg]
        rw [pow_zero, one_mul, Finsupp.single_eq_single_iff]
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega
    simp only [key]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨v.1.2, h ▸ v.2⟩, if_pos]
      · exact Subtype.ext (Prod.ext h.symm rfl)
      · intro k hk
        rw [if_neg]
        rintro rfl
        exact hk rfl
    · refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro rfl
      exact h rfl
  · intro k _
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (by omega) _))]
    · simp [hc.zero]
    · intro j _ hj
      rw [constantCoeff_monomial, if_neg]
      simpa using hj

end fac

theorem w103947 {c : ℕ → ℕ} (hc : w653020 p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι)
    (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) : w190906 p (v236714 p dep c l i ν) where
  zero := by
    rw [← w558381 (p := p), w565426 hp]
    refine w607681 hc.zero fun k => ?_
    simp [w763474 hp, (Fact.out : p.Prime).ne_zero]
  add S _ _ x y := by
    rw [w565426 hp, w565426 hp, w565426 hp, w388720]
    exact hc.add S (v650062 hp S) (dep l) _ (by rw [← map_pow, hν, map_zero]) _ _

theorem w922275 (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A)
    (I : v174850 dep) (hI : (v236714 p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, w731930 p I = Pi.single l (p ^ i * s) ∧ (v236714 p dep c l i ν).coeff I = z * ν ^ s := by
  have h₀ : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 := fun h =>
    pow_ne_zero i (Fact.out : p.Prime).ne_zero (by simpa using congrFun h l)
  have hν : ν ∈ w621815 (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one ν).symm⟩
  obtain ⟨s, z, hs, hz⟩ := w549754 h₀ (w600279 (c := c) hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul', smul_eq_mul, mul_comm], hz⟩

theorem w190906.w713245 {A : Type} [CommRing A] (hp : (p : A) = 0) {T : v129527 A dep} (h : w190906 p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : v129527 A dep, w190906 p T' ∧ expand p T' = T :=
  w557608.w713245 hp h h1

private theorem w190906.w056559 {c : ℕ → ℕ} (hc : w653020 p c) (K : Type) [CommRing K] {A : Type}
    [CommRing A] [Algebra K A] (hp : (p : A) = 0) {T : v129527 A dep} (h : w190906 p T) :
    ∃ (ν : ι → A) (T' : v129527 A dep), (∀ l, ν l ∈ w322549 p K T (Pi.single l (p ^ 0))) ∧
      (∀ l, ν l ^ p ^ dep l = 0) ∧ w190906 p T' ∧ (∀ I, T'.coeff I ∈ w322549 p K T (p • w731930 p I)) ∧
      T = expand p T' * ∏ l, v236714 p dep c l 0 (ν l) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := w706110 (p := p) K h
  set ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (v910903 l 0 h0) 1) else 0
    with hν
  have w563615 : ∀ l, ν l ∈ w322549 p K T (Pi.single l (p ^ 0)) := fun l => by
    by_cases h0 : 0 < dep l
    · have hm := w235538 (p := p) K T (Finsupp.single (v910903 l 0 h0) 1)
      rw [w306171, one_mul] at hm
      simpa only [hν, dif_pos h0] using hm
    · simpa only [hν, dif_neg h0] using zero_mem _
  have w678936 : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    by_cases h0 : 0 < dep l
    · simpa only [hν, dif_pos h0] using w223392 hp h l h0
    · simp [hν, dif_neg h0, hp0]
  set F := ∏ l, v236714 p dep c l 0 (ν l) with w408452
  have hfac : ∀ l, w190906 p (v236714 p dep c l 0 (ν l)) := fun l => w103947 hc hp l 0 (w678936 l)
  have hF : w190906 p F := (w383535).1 (prod_mem fun l _ => (w383535).2 (hfac l))
  set e := p ^ ∑ l, dep l
  have w826622 : F ^ e = 1 := by
    rw [w408452, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun l _ => ?_
    obtain ⟨m, hm⟩ : p ^ dep l ∣ e :=
      pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [hm, pow_mul, w215981 hc.zero hp l 0 (w678936 l), one_pow]
  set U := T * F ^ (e - 1) with w632162
  have hU : w190906 p U :=
    (w383535).1 (MulMemClass.mul_mem ((w383535).2 h) (pow_mem ((w383535).2 hF) _))
  have w732912 : U * F = T := by
    rw [w632162, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp0)), w826622, mul_one]
  have w721042 : ∀ v, U.coeff (Finsupp.single v 1) = 0 := fun v => by
    have h0 : 0 < dep v.1.1 := by have := v.2; omega
    have w573381 := congrArg (fun Q => Q.coeff (Finsupp.single v 1)) w732912
    rw [w419090, hF.zero, hU.zero, mul_one, one_mul, w408452,
      w327219 v _ fun l _ => (hfac l).zero] at w573381
    simp only [w888851 hc hp, Finset.sum_ite_eq, Finset.mem_univ, if_true, hν, dif_pos h0,
      ← w955768 hp h v.1.1 h0 v.1.2 v.2] at w573381
    change U.coeff (Finsupp.single v 1) + T.coeff (Finsupp.single v 1) = _ at w573381
    linear_combination w573381
  obtain ⟨T', hT', w354342⟩ := w557608.w713245 hp hU w721042
  have w788074 : T ∈ v463352 p dep (w322549 p K T) := fun I => w235538 K T I
  have w349073 : F ∈ v463352 p dep (w322549 p K T) := prod_mem fun l _ => w600279 hp (w563615 l)
  refine ⟨ν, T', w563615, w678936, hT', fun I => ?_, by rw [w354342, w732912]⟩
  rw [← coeff_expand_smul (p := p) (hp := hp0), w354342, ← w087714]
  exact MulMemClass.mul_mem w788074 (pow_mem w349073 _) (p • I)

theorem w190906.w211147 {c : ℕ → ℕ} (hc : w653020 p c) (K : Type) [Field K] [CharP K p] {A : Type}
    [CommRing A] [Algebra K A] {T : v129527 A dep} (h : w190906 p T) (M : ℕ)
    (hM : ∀ I l, p ^ M ≤ w731930 p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ w322549 p K T (Pi.single l (p ^ i))) ∧
      (∀ l i, ν l i ^ p ^ dep l = 0) ∧ T = ∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction M generalizing T with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ => zero_pow (pow_ne_zero _ hp0), ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := w733312 (Fact.out : p.Prime).pos (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨w366876, T', w430840, w480683, hT', hcoeff, w971312⟩ := h.w056559 hc K hp
    have hcp : ∀ w, w322549 p K T' w ≤ w322549 p K T (p • w) := fun w =>
      Submodule.span_le.2 fun x ⟨I, hI, hx⟩ => hx ▸ hI ▸ hcoeff I
    have hM' : ∀ I l, p ^ M ≤ w731930 p I l → T'.coeff I = 0 := fun I l hl => by
      have hbot : w322549 p K T (p • w731930 p I) = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨J, w513829, rfl⟩
        refine hM J l ?_
        rw [w513829, Pi.smul_apply, smul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left p hl
      exact (Submodule.mem_bot K).1 (hbot ▸ hcoeff I)
    obtain ⟨ν', hν', w165505, w129234⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn (motive := fun _ => A) i (w366876 l) (ν' l), fun l i => ?_,
      fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact w430840 l
      | succ i =>
        have hm := hcp _ (hν' l i)
        rwa [← Pi.single_smul', smul_eq_mul, ← pow_succ'] at hm
    · cases i with
      | zero => exact w480683 l
      | succ i => exact w165505 l i
    · rw [w971312, w129234, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_prod, Finset.prod_range_succ']
      simp only [w060886 hp]
      rfl

variable (p dep) in
def w888348 (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : v129527 K dep :=
  ∏ β : v973332 dep, w360443 c (dep β.1.1) (w664217 p (v129527 K dep) z β.1.1) (X β)

end w357961.w560388.w846893
