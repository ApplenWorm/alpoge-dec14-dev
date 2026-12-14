module
public import P.M17682
public import P.M30009

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w062986
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {A : Type} [CommRing A] [Algebra K A] {T : v129527 A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : v129527 K dep →ₐ[K] A := aeval fun β => ν β.1.1 (v952861 β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem w728889 (β : v973332 dep) : gen dep K ν (X β) = ν β.1.1 (v952861 β).1.2 := by
  rw [gen, aeval_X]

omit [Fintype ι] in
theorem w603651 (h : w190906 p T) : (1 : A) ∈ w322549 p K T 0 := by
  rw [← h.zero]
  exact Submodule.subset_span ⟨0, w279171, rfl⟩

theorem w987655 (h : w190906 p T) {x : A} {w : ι → ℕ} (hx : x ∈ w322549 p K T w) (s : ℕ) :
    x ^ s ∈ w322549 p K T (s • w) := by
  induction s with
  | zero => rw [pow_zero, zero_smul]; exact w603651 h
  | succ s ih => simpa only [pow_succ, succ_nsmul] using h.v681293 K ih hx

theorem w024724 (h : w190906 p T) (hν : ∀ l i, ν l i ∈ w322549 p K T (Pi.single l (p ^ i)))
    (a : v174850 dep) : gen dep K ν (monomial a 1) ∈ w322549 p K T (w775321 p a) := by
  induction a using Finsupp.induction with
  | zero => simpa only [w560631, monomial_zero', map_one] using w603651 h
  | single_add v s a _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, w728889, w873029, w578263, mul_comm _ s,
      ← smul_eq_mul s, Pi.single_smul]
    exact h.v681293 K (w987655 h (hν _ _) s) ih

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A :=
  (restrictSupport K {a : v174850 dep | w775321 p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem w820937 (a : v174850 dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (w775321 p a) :=
  Submodule.mem_map_of_mem ((monomial_mem_restrictSupport K).2 (Or.inl rfl))

omit [Fact p.Prime] [Fintype ι] in
theorem w251655 : (1 : A) ∈ hom p dep K ν 0 := by
  simpa only [w560631, monomial_zero', map_one] using
    w820937 (p := p) (K := K) (ν := ν) (0 : v174850 dep)

omit [Fact p.Prime] [Fintype ι] in
theorem w538118 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w)
    (hy : y ∈ hom p dep K ν w') : x * y ∈ hom p dep K ν (w + w') := by
  rcases hx with ⟨Q, hQ, rfl⟩
  rcases hy with ⟨R, hR, rfl⟩
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := w367133 ha
  exact (w873029 b b').trans (congrArg₂ (· + ·) (hQ hb) (hR hb'))

omit [Fact p.Prime] [Fintype ι] in
theorem w521217 (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  rcases lt_or_ge i (dep l) with hi | hi
  · obtain ⟨v, w573381⟩ : ∃ v : v973332 dep, v.1 = (l, i) := ⟨⟨(l, i), hi⟩, rfl⟩
    have := w820937 (p := p) (K := K) (ν := ν) (Finsupp.single (v952861 v) s)
    rw [w578263, v129398, ← X_pow_eq_monomial, map_pow, w728889, v129398] at this
    rwa [show (v952861 v).1.1 = l from congrArg Prod.fst w573381,
      show v.1.2 = i from congrArg Prod.snd w573381] at this
  · cases s with
    | zero => simpa using w251655
    | succ s => simp [hν l i hi]

variable (p K ν) in
def v897839 (P : v129527 A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (w731930 p I)

omit [Fact p.Prime] [Fintype ι] in
theorem w601455 : v897839 p K ν (1 : v129527 A dep) := fun I => by
  rcases eq_or_ne I 0 with rfl | hI
  · simpa [w279171] using w251655
  · simp [coeff_one, Ne.symm hI]

omit [Fact p.Prime] [Fintype ι] in
theorem v897839.mul {P R : v129527 A dep} (hP : v897839 p K ν P) (hR : v897839 p K ν R) :
    v897839 p K ν (P * R) := fun I => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  have := w538118 (hP q.1) (hR q.2)
  rwa [← w466836, Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at this

theorem w732362 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    v897839 p K ν (v236714 p dep c l i (ν l i)) := fun I => by
  rcases eq_or_ne ((v236714 p dep c l i (ν l i)).coeff I) 0 with hI | hI
  · simp only [hI, Submodule.zero_mem]
  obtain ⟨s, z, hs, hz⟩ := w922275 c hp l i _ I hI
  simpa only [hs, hz, ← nsmul_eq_mul] using nsmul_mem (w521217 hν l i s) z

theorem w375384 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    v897839 p K ν (∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i)) := by
  refine Finset.prod_induction _ (v897839 p K ν) (fun _ _ => v897839.mul) w601455 fun l _ => ?_
  exact Finset.prod_induction _ _ (fun _ _ => v897839.mul) w601455 fun i _ => w732362 hp hν l i

theorem w907001 (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) :
    w360443 c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.2 (pow_pos hp n)) fun i _ hi => by rw [zero_pow hi, mul_zero]]
  simp [hc]

omit [Fact p.Prime] in
theorem w621345 {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S}
    (h : ∀ k < n, ξ.coeff k = η.coeff k) (x : S) : w360443 c n ξ x = w360443 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem w450989 {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S)
    (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i generalizing ξ with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, WittVector.coeff_frobenius_charP, ← pow_mul, pow_succ']

omit [Fintype ι] [DecidableEq ι] in
theorem w134954 [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (w664217 p A z) (v236714 p dep c l i x) = w360443 c (dep l) (w664217 p A z l) x := by
  have hfix (k : ℕ) : (w664217 p A z l).coeff k ^ p ^ i = (w664217 p A z l).coeff k := by
    rw [← w450989, show (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (w664217 p A z l)
      = w664217 p A z l from Function.iterate_fixed (map_intCast _ _) i]
  have hC : (ev A dep (w664217 p A z) : v129527 A dep →+* A) (C x) = x := (ev A dep (w664217 p A z)).commutes x
  refine (w401133 c _ (ev A dep (w664217 p A z) : v129527 A dep →+* A) _ _).trans ?_
  rw [hC]
  refine w621345 (fun k hk => ?_) x
  have hX : (ev A dep (w664217 p A z) : v129527 A dep →+* A) (X ⟨(l, k), hk⟩) = (w664217 p A z l).coeff k :=
    w695311 _ _
  rw [WittVector.map_coeff, w300491.v254319, w450989, map_pow, w317477, WittVector.coeff_mk,
    dite_eq_left hk, hX, hfix]

omit [DecidableEq ι] in
theorem w592792 {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1)
    {M : ℕ} (hM : ∀ l, dep l ≤ M) :
    ∏ β : v973332 dep, g β.1.1 (v952861 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  calc ∏ β : v973332 dep, g β.1.1 (v952861 β).1.2 = ∏ β : v973332 dep, g β.1.1 β.1.2 :=
        Fintype.prod_equiv (Function.Involutive.toPerm v952861 v129398) _ _ fun _ => rfl
    _ = ∏ v ∈ (Finset.univ ×ˢ Finset.range M).filter (fun v : ι × ℕ => v.2 < dep v.1), g v.1 v.2 :=
        (Finset.prod_subtype (F := (inferInstance : Fintype (v973332 dep))) _
          (fun v => by simpa using fun h => h.trans_le (hM v.1)) fun v : ι × ℕ => g v.1 v.2).symm
    _ = ∏ l, ∏ i ∈ Finset.range M, g l i := by
        rw [Finset.prod_filter_of_ne (f := fun v : ι × ℕ => g v.1 v.2)
          fun v _ w573381 => not_le.1 fun h => w573381 (hg _ _ h), Finset.prod_product']

omit [DecidableEq ι] in
theorem w056355 [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) (z : ι → ℤ) : gen dep K ν (w888348 p dep c K z) =
      ev A dep (w664217 p A z) (∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i)) := by
  nontriviality A
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, w134954]
  refine Eq.trans ?_ (w592792 (fun l i => w360443 c (dep l) (w664217 p A z l) (ν l i))
    (fun l i hi => by rw [hν l i hi, w907001 hc]) hM)
  rw [w888348, map_prod]
  refine Finset.prod_congr rfl fun β _ => (w401133 c _ (gen dep K ν : v129527 K dep →+* A) _ _).trans ?_
  have w167635 := congrFun (w300491.w117707 (p := p) (gen dep K ν : v129527 K dep →+* A) z) β.1.1
  rw [RingHom.coe_coe, w728889]
  exact congrArg (fun ξ => w360443 c (dep β.1.1) ξ (ν β.1.1 (v952861 β).1.2)) w167635

omit [DecidableEq ι] in
theorem w437572 (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (w888348 p dep c K z) = 1 := by
  simp only [w888348, map_prod, w401133, constantCoeff_X, w907001 hc, Finset.prod_const_one]

end w357961.w560388.w846893.w062986
