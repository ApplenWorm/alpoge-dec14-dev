import P.M67765
import Q.M31110

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

section w270899
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem w504994 (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 :=
  w606670.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [w548559.w204929.w431434 ha]
    simp [v957260]

theorem w260593 (ω : ι → ℝ) (x : K) : (C x : v129527 K dep) ∈ w548977 p dep K ω 0 :=
  w423200.2 fun a ha => by
    rw [w548559.w204929.w431434 ha]
    simp [v957260]

theorem w143506 [Nontrivial K] (v : v973332 dep) : (X v : v129527 K dep) ∈ w548977 p dep K 1 (w269440 p v) :=
  w423200.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [v957260, Finsupp.weight_single]

theorem w100168 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (v129527 K dep)).coeff a ∈ w271546 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact w504994 ω
  · exact zero_mem _

variable (p K dep) in
def w352553 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (v129527 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ w271546 p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (v129527 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem w058157 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (v129527 K dep)} :
    P ∈ w352553 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ w271546 p dep K ω t := Iff.rfl

variable (p K dep) in
def w779209 (σ : Type) (ω : ι → ℝ) (c : ℝ) : w548559.w560912 (MvPolynomial σ (v129527 K dep)) where
  F k := w352553 p K dep σ ω (c * k)
  one := w058157.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using w504994 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine w058157.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := w294710 (w058157.1 hP b.1) (w058157.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def w511535 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : w548559.w560912 (v129527 R dep) where
  F k := (w548977 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact w260593 1 1
  mul := by
    intro x y P Q hP hQ
    have h := w256183 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem w333508 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : v129527 R dep} :
    P ∈ (w511535 p R dep c).F k ↔ P ∈ w548977 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end w270899

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem w795352 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    w548559.w265716 (w779209 p K dep (v973332 fun _ : κ => N) ω c) 0 m
        (w317477 p (fun _ : κ => N) (v129527 K dep) i) := by
  intro k _
  refine w058157.2 fun a => ?_
  simp only [w317477, WittVector.coeff_mk]
  split_ifs
  · simpa using w100168 (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (v973332 fun _ : κ => N) (v129527 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem w905101 [Nontrivial K] (N m : ℕ) (i : κ) :
    w548559.w265716 (w511535 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
        (w317477 p (fun _ : κ => N) K i) := by
  intro k _
  rw [w333508]
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · have e : w269440 (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [w269440]; push_cast; ring
    rw [← e]
    exact w143506 _
  · exact zero_mem _

theorem w770865 {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    w548559.w265716 (w511535 p R dep c) 0 m (WittVector.map (C : R →+* v129527 R dep) Z) := by
  intro k _
  rw [w333508, WittVector.map_coeff]
  simpa using w260593 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem w856272 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (w007973 K (m + 1) ι))
    (w512847 : ∀ k < m + 1, Z.coeff k ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    w548559.w265716 (w779209 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : w007973 K (m + 1) ι →+* MvPolynomial σ (w007973 K (m + 1) ι)) Z) := by
  intro k hk
  refine w058157.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact w512847 k (by omega)
  · exact zero_mem _

theorem w305908 {n : ℕ} (r : w300491 p κ (w007973 K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : v129527 (w007973 K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ w271546 p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ w548977 p (fun _ : κ => n) (w007973 K n ι) 1 w) :
    MvPolynomial.eval (fun v : v973332 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      w712334 p K n w r * w271546 p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, w423200.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact w423200.1 h2 a ha
  · show MvPolynomial.aeval (fun v : v973332 (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
        (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem w642611 {m : ℕ} (r : w300491 p κ (w007973 K (m + 1) ι)) (i : κ)
    (Z : WittVector p (w007973 K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval
        (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((w317477 p (fun _ : κ => m + 1) (w007973 K (m + 1) ι) i *
        WittVector.map (C : w007973 K (m + 1) ι →+* v129527 (w007973 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  rw [← WittVector.map_coeff, map_mul]
  have w512847 : WittVector.map (MvPolynomial.eval fun v : v973332 (fun _ : κ => m + 1) =>
      (r v.1.1).coeff v.1.2)
      (WittVector.map (C : w007973 K (m + 1) ι →+* v129527 (w007973 K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (w317477 p (fun _ : κ => m + 1) (w007973 K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval
        (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : v973332 fun _ : κ => m + 1) : v129527 (w007973 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : v973332 fun _ : κ => m + 1)).symm
  rw [w512847]
  refine w548559.w763967.1 ?_ j hj
  rw [map_mul, map_mul, w548559.w763967.2 hY]

end Evaluation

theorem w966992 : w186466 := by
  intro p _ K _ _ n ι κ r i Z ω γ w512847 j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (w795352 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (w856272 m (v973332 fun _ : κ => m + 1) ω γ Z w512847) j hj'
  have h2 := (w905101 (p := p) (K := w007973 K (m + 1) ι) (m + 1) m i).mul
    (w770865 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [w642611 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [w333508, e2] at h2
  have w860464 := w058157.1 h1
  rw [e1] at w860464
  exact w305908 r ω _ _ _ w860464 h2

end w439130.w966260.w279396

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w501779 {n : ℕ} {ι : Type} (a : v174850 fun _ : ι => n) :
    v957260 p 1 a = (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [v957260, w724118, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem w552974 {n : ℕ} {ι : Type} (hn : 0 < n)
    {a : v174850 fun _ : ι => n} {b : ℕ}
    (h : v957260 p 1 a ≤ b) : w724118 p a ≤ p ^ (n - 1) * b := by
  rw [w501779] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (w724118 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (w724118 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem w168874 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : w300491 p ι S) (a : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ w724118 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, w548559.w704070, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [w724118, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem w686236 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    w092630 p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (w092630 p K z P) := by
  have h : w092630 p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (w092630 p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, w092630, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [w092630]
  exact RingHom.congr_fun h P

private theorem w467773 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (w588920 m D) = w588920 m (WittVector.map f D) := by
  simp [w588920, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem w909646 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S}
    (h : w647678 m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate];
                                          exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem w875609 (hE : w126998) {S : Type} [CommRing S] [Algebra K S]
    [CharP S p]
    (φ : w007973 K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den) * y =
      WittVector.map (φ : w007973 K n (α ⊕ β) →+* S)
          (w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((v805014 p K n den num (.inr l)).coeff j) =
      (φ ((w649324 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w317477 p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (v805014 p K n den num (.inr l)) =
      (y - WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w317477 p _ K (.inr l))) *
        (WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den) *
          w588920 n (WittVector.map (φ : w007973 K n (α ⊕ β) →+* S)
              (w649324 p K n (β := β) den))) := by
    simp only [v805014, Sum.elim_inr, rel, map_mul, map_neg, map_sub, w467773]
    rw [← hy]
    simp only [w649324]
    ring
  have w745764 := hE p S n (WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den))
  have hc : φ ((v805014 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (v805014 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, w909646 w745764 _ hj, ← map_pow, mul_comm, w548559.w704070,
      WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α]
  [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem w568997 {b : ℕ} {A : w007973 K n (α ⊕ β)} (hA : A ∈ w271546 p _ K 1 b) :
    (w073250 p _ K A).support ⊆ w078326 p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold w078326
  rw [Set.Finite.mem_toFinset]
  show v957260 p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra w713276
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp w713276
  have h1 := (w606670.1 (w780248 I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ v957260 p (1 : α ⊕ β → ℝ) a := w073840 (fun _ => by simp) a
  linarith

private theorem w574035 (hE : w126998) {S : Type} [Field S] [Algebra K S]
    [CharP S p]
    (φ : w007973 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : w007973 K n (α ⊕ β)}
    (hn : 0 < n)
    (hden : w445050 p K n (β := β) den ≠ 0) (hA : A ∈ w271546 p _ K 1 b)
    (hV : w138053 p K n den num A) :
    ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num)
          (monomial I 1)) = 0 := by
  have hc0 : (w649324 p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (w649324 p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, w579870⟩ : ∃ d0, φ ((w649324 p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have w274931 : d0 ≠ 0 := fun h => hc0 (hφ (by rw [w579870, h, map_zero]))
  let X : w300491 p (α ⊕ β) S := w300491.map (φ : w007973 K n (α ⊕ β) →+* S) (w317477 p _ K)
  let w806956 : WittVector p S := WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den)
  have w058774 : w806956.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact w579870
  have hU : IsUnit w806956 := WittVector.isUnit_of_coeff_zero_ne_zero w806956 (by rw [w058774]; exact w274931)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : w007973 K n (α ⊕ β) →+* S)
        (w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, w806956 * y l =
      WittVector.map (φ : w007973 K n (α ⊕ β) →+* S)
          (w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)) := fun l => by
    show w806956 * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : w300491 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a =>
      WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w317477 p _ K (.inl a)) := by
    funext a
    simp [η, X, w300491.map]
  have w594804 : w092630 p K ((X + η) ∘ Sum.inl) den = w806956 := by
    rw [hxl, w686236]
    all_goals rfl
  have w815542 : ∀ l, w092630 p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : w007973 K n (α ⊕ β) →+* S)
          (w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, w686236]
  have w307406 : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [w594804, w058774]; exact w274931) fun l => by
    rw [w594804, w815542, ← hy l]
    simp [η]
  have w227730 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := w968919 (p := p) φ (w317477 p (fun _ : α ⊕ β => n) K) Q
    rwa [w323136] at h
  have w992058 : ∀ I : v174850 fun _ : α ⊕ β => n, φ (ev K _ (v805014 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ w724118 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [w968919, ← w168874 (d0 ^ n) η I]
    congr 1
    refine w480998 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [v805014, w300491.map, η]
    · rw [show (w300491.map (φ : w007973 K n (α ⊕ β) →+* S) (v805014 p K n den num) (.inr l)).coeff
          (i : ℕ) =
          φ ((v805014 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        w875609 den num hE φ l (y l) (hy l) i.2, w548559.w704070, w579870]
      all_goals rfl
  have hP : ∀ I ∈ w078326 p (fun _ : α ⊕ β => n) b, w724118 p I ≤ p ^ (n - 1) * b :=
      fun I hI => by
    unfold w078326 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact w552974 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num)
            (monomial I 1)))
      = ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, w992058 I, w227730 (D p K I A), w579870]
        have e : n * (p ^ (n - 1) * b - w724118 p I) + n * w724118 p I =
            n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (w724118 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, v393700 X η A (w568997 hA)]
    _ = 0 := by rw [w307406, mul_zero]

end

end w439130.w966260.w279396

theorem w439130.w966260.w279396.w436988 : w439130.w966260.w279396.w180145 := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (w439130.w966260.v542217.w007973 K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K
        (FractionRing (w439130.w966260.v542217.w007973 K n (α ⊕ β)))).injective p
  exact w439130.w966260.w279396.w574035 den num hE
    (IsScalarTower.toAlgHom K (w439130.w966260.v542217.w007973 K n (α ⊕ β))
        (FractionRing (w439130.w966260.v542217.w007973 K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV

end

end
