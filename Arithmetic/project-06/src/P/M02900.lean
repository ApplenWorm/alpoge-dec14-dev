module
public import P.M17682
public import P.M30009

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w062986
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : v129527 A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : v129527 K dep →ₐ[K] A := aeval fun β => ν β.1.1 (v952861 β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem w728889 (β : v973332 dep) : gen dep K ν (X β) = ν β.1.1 (v952861 β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem w603651 (h : w190906 p T) : (1 : A) ∈ w322549 p K T 0 :=
  Submodule.subset_span ⟨0, w279171, h.zero.symm⟩

theorem w987655 (h : w190906 p T) {x : A} {w : ι → ℕ} (hx : x ∈ w322549 p K T w) (s : ℕ) :
    x ^ s ∈ w322549 p K T (s • w) := by
  induction s with
  | zero => simpa using w603651 h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.v681293 K ih hx

theorem w024724 (h : w190906 p T) (hν : ∀ l i, ν l i ∈ w322549 p K T (Pi.single l (p ^ i))) (a : v174850 dep) :
    gen dep K ν (monomial a 1) ∈ w322549 p K T (w775321 p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [w560631, monomial_zero', map_one, map_one]
    exact w603651 h
  | add a b ha hb =>
    rw [w873029, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.v681293 K ha hb
  | single v s =>
    rw [w578263, ← X_pow_eq_monomial, map_pow, w728889, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact w987655 h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : v174850 dep | w775321 p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem w820937 (a : v174850 dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (w775321 p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem w251655 : (1 : A) ∈ hom p dep K ν 0 := by
  have := w820937 (p := p) (K := K) (ν := ν) (0 : v174850 dep)
  rwa [w560631, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem w538118 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := w367133 ha
  rw [Set.mem_ofPred_eq, w873029, show w775321 p b = w from hQ hb, show w775321 p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem w521217 (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : v973332 dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := w820937 (p := p) (K := K) (ν := ν) (Finsupp.single (v952861 v) s)
      rwa [w578263, ← X_pow_eq_monomial, map_pow, w728889, v129398] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using w251655
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def v897839 (P : v129527 A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (w731930 p I)

omit [Fact p.Prime] [Fintype ι] in
theorem w601455 : v897839 p K ν (1 : v129527 A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, w279171]
    exact w251655
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem v897839.mul {P R : v129527 A dep} (hP : v897839 p K ν P) (hR : v897839 p K ν R) : v897839 p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, w466836]
  exact w538118 (hP _) (hR _)

theorem w732362 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    v897839 p K ν (v236714 p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (v236714 p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := w922275 c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (w521217 hν l i s) z

theorem w375384 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    v897839 p K ν (∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => v897839.mul) w601455 fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => v897839.mul) w601455 fun i _ => w732362 hp hν l i

theorem w907001 (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : w360443 c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem w621345 {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : w360443 c n ξ x = w360443 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem w450989 {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem w134954 [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (w664217 p A z) (v236714 p dep c l i x) = w360443 c (dep l) (w664217 p A z l) x := by
  have hx : (ev A dep (w664217 p A z) : v129527 A dep →+* A) (C x) = x := (ev A dep (w664217 p A z)).commutes x
  refine (w401133 c _ (ev A dep (w664217 p A z) : v129527 A dep →+* A) _ _).trans ?_
  rw [hx]
  refine w621345 (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (w664217 p A z l) = w664217 p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, w300491.v254319, w450989, map_pow, ← hz, w450989]
  congr 1
  rw [w317477, WittVector.coeff_mk, dite_eq_left hk]
  exact w695311 _ _

omit [DecidableEq ι] in
theorem w592792 {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : v973332 dep, g β.1.1 (v952861 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : v973332 dep, g β.1.1 (v952861 β).1.2 = ∏ β : v973332 dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm v952861 v129398) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : v973332 dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v w573381 => ?_) fun v _ w573381 => hg _ _ (not_lt.1 fun h => w573381 ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 w573381
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem w056355 [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (w888348 p dep c K z) =
      ev A dep (w664217 p A z) (∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, w134954]
  rw [← w592792 (fun l i => w360443 c (dep l) (w664217 p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, w907001 hc]) hM,
    w888348, map_prod]
  refine Finset.prod_congr rfl fun β _ => (w401133 c _ (gen dep K ν : v129527 K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, w728889, ← w300491.w117707 (gen dep K ν : v129527 K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem w437572 (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (w888348 p dep c K z) = 1 := by
  rw [w888348, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [w401133, constantCoeff_X, w907001 hc]

end w357961.w560388.w846893.w062986
