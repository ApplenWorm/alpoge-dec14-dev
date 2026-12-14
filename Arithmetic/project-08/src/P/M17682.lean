module
public import P.M62172
public import P.M61187
import P.M41683
import P.M99666

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def v236714 (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : v129527 A dep :=
  w360443 c (dep l) (w300491.v254319 (fun _ => i) (w317477 p dep A) l) (C ν)

section w360443
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem w621345 (h : ∀ k < n, ξ.coeff k = η.coeff k) : w360443 c n ξ ν = w360443 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem w031410 (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem w607681 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : w360443 c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, w031410 hc]

private theorem w627168 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : w360443 c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ w360443 c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, w401133,
      w607681 hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end w360443

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem w503742 (l : ι) (k : ℕ) (h : k < dep l) : (w317477 p dep A l).coeff k = X (w557608.v910903 l k h) :=
  w557608.w588342 (w557608.v910903 l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem w565426 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : w300491 p ι S) :
    ev A dep z (v236714 p dep c l i ν) = w360443 c (dep l) (w300491.v254319 (fun _ => i) z l) (algebraMap A S ν) := by
  have h := w401133 c (dep l) (ev A dep z : v129527 A dep →+* S) (w300491.v254319 (fun _ => i) (w317477 p dep A) l) (C ν)
  have hC : (ev A dep z : v129527 A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (w621345 fun k hk => ?_)
  rw [WittVector.map_coeff, w557608.w763474 (w557608.v650062 hp _), w557608.w763474 (w557608.v650062 hp _),
    map_pow, w503742 l k hk, RingHom.coe_coe, w695311]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem w255917 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    v236714 p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (w557608.v910903 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [v236714, w360443, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [w557608.w763474 (w557608.v650062 hp _), w503742 l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem w600279 {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    v236714 p dep c l i ν ∈ w557608.v463352 p dep Φ := by
  rw [w255917 hp]
  refine prod_mem fun k _ => sum_mem fun j _ => w557608.w646861 ?_
  have e : w731930 p (Finsupp.single (w557608.v910903 l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [w557608.w306171, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem w215981 (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    v236714 p dep c l i ν ^ p ^ dep l = 1 :=
  w627168 hc (w557608.v650062 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem w060886 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (v236714 p dep c l i ν) = v236714 p dep c l (i + 1) ν := by
  rw [← w323136 (p := p) (expand p _), ← w557608.w360041 hp, w565426 hp]
  rfl

omit [Fintype ι] in
private theorem w888851 (hc : w653020 p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : v973332 dep) :
    (v236714 p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (w557608.v910903 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← w031410 (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have w745081 : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (w557608.v910903 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : v129527 A dep).coeff
        (Finsupp.single v 1) = if w557608.v910903 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [w255917 hp, w557608.w327219 v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => w745081 k]
  obtain ⟨⟨l', k'⟩, w573381⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', w573381⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : v973332 dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : v973332 dep => u.1.1) e).symm

end fac

theorem w103947 {c : ℕ → ℕ} (hc : w653020 p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : w190906 p (v236714 p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← w558381 (p := p), w565426 hp]
    refine w607681 hc.zero fun k => ?_
    rw [w557608.w763474 hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [w565426 hp, w565426 hp, w565426 hp, w557608.w388720, Pi.add_apply]
    exact hc.add S (w557608.v650062 hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem w922275 (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : v174850 dep)
    (hI : (v236714 p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, w731930 p I = Pi.single l (p ^ i * s) ∧ (v236714 p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ w557608.w621815 (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := w557608.w549754 h0 (w600279 hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem w190906.w713245 {A : Type} [CommRing A] (hp : (p : A) = 0) {T : v129527 A dep} (h : w190906 p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : v129527 A dep, w190906 p T' ∧ expand p T' = T :=
  w557608.w713245 hp h h1

private theorem w190906.w056559 {c : ℕ → ℕ} (hc : w653020 p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : v129527 A dep} (h : w190906 p T) :
    ∃ (ν : ι → A) (T' : v129527 A dep), (∀ l, ν l ∈ w322549 p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      w190906 p T' ∧ (∀ I, T'.coeff I ∈ w322549 p K T (p • w731930 p I)) ∧
      T = expand p T' * ∏ l, v236714 p dep c l 0 (ν l) := by
  have := w557608.w706110 K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (w557608.v910903 l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ w322549 p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := w557608.w235538 (p := p) K T (Finsupp.single (w557608.v910903 l 0 h0) 1)
      rwa [w557608.w306171, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact w557608.w223392 hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, w190906 p (v236714 p dep c l 0 (ν l)) := fun l => w103947 hc hp l 0 (hnil l)
  set G : v129527 A dep := ∏ l, v236714 p dep c l 0 (ν l) with hG
  have w045409 : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, w557608.w327219 v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => w888851 hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (w557608.w955768 hp h v.1.1 h0 v.1.2 v.2).symm
  have w417284 : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : v129527 A dep := ∏ l, v236714 p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), w215981 hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have w569163 : w190906 p (T * H) :=
    (w557608.w203552 p dep A).mul_mem h (prod_mem fun l _ => pow_mem (w557608.w383535.2 (hfac l)) _)
  have hiso : T * H ∈ w557608.v463352 p dep (w322549 p K T) :=
    (w557608.v463352 p dep _).mul_mem (w557608.w235538 K T) (prod_mem fun l _ => pow_mem (w600279 hp (hmem l)) _)
  have w745081 : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := w557608.w419090 v (T * H) G
    rw [hT, w417284, w569163.zero, mul_one, one_mul, w045409] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := w569163.w713245 hp w745081
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← w557608.w087714]
  exact hiso _

theorem w190906.w211147 {c : ℕ → ℕ} (hc : w653020 p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : v129527 A dep} (h : w190906 p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ w731930 p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ w322549 p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := w557608.v650062 (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := w557608.w733312 hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨w366876, T', hmem, hnil, hT', hcoeff, e⟩ := h.w056559 hc K hp
    have hle : ∀ w, w322549 p K T' w ≤ w322549 p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ w731930 p I l → T'.coeff I = 0 := fun I l hl => by
      have : w322549 p K T (p • w731930 p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, w513829, rfl⟩
        refine hM J l ?_
        rw [w513829, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, w043800, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (w366876 l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact w043800 l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => w060886 hp l i (ν l i)]
      rfl

variable (p dep) in
def w888348 (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : v129527 K dep :=
  ∏ β : v973332 dep, w360443 c (dep β.1.1) (w664217 p (v129527 K dep) z β.1.1) (X β)

end w357961.w560388.w846893
