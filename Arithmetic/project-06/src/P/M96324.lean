module
public import P.M56690
public import Q.M31110

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w501779 {n : ℕ} {ι : Type} (a : v174850 fun _ : ι => n) :
    v957260 p 1 a = (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [v957260, w724118, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem w552974 {n : ℕ} {ι : Type} (hn : 0 < n) {a : v174850 fun _ : ι => n} {b : ℕ}
    (h : v957260 p 1 a ≤ b) : w724118 p a ≤ p ^ (n - 1) * b := by
  rw [w501779] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (w724118 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (w724118 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem w168874 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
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

private theorem w909646 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S} (h : w647678 m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem w875609 (hE : w126998) {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (φ : w007973 K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den) * y =
      WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((v805014 p K n den num (.inr l)).coeff j) =
      (φ ((w649324 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w317477 p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (v805014 p K n den num (.inr l)) =
      (y - WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w317477 p _ K (.inr l))) *
        (WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den) *
          w588920 n (WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den))) := by
    simp only [v805014, Sum.elim_inr, rel, map_mul, map_neg, map_sub, w467773]
    rw [← hy]
    simp only [w649324]
    ring
  have w745764 := hE p S n (WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den))
  have hc : φ ((v805014 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (v805014 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, w909646 w745764 _ hj, ← map_pow, mul_comm, w548559.w704070, WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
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

private theorem w574035 (hE : w126998) {S : Type} [Field S] [Algebra K S] [CharP S p]
    (φ : w007973 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : w007973 K n (α ⊕ β)} (hn : 0 < n)
    (hden : w445050 p K n (β := β) den ≠ 0) (hA : A ∈ w271546 p _ K 1 b) (hV : w138053 p K n den num A) :
    ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num) (monomial I 1)) = 0 := by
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
    WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, w806956 * y l =
      WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)) := fun l => by
    show w806956 * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : w300491 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w317477 p _ K (.inl a)) := by
    funext a
    simp [η, X, w300491.map]
  have w594804 : w092630 p K ((X + η) ∘ Sum.inl) den = w806956 := by
    rw [hxl, w686236]
    all_goals rfl
  have w815542 : ∀ l, w092630 p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : w007973 K n (α ⊕ β) →+* S) (w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, w686236]
  have w307406 : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [w594804, w058774]; exact w274931) fun l => by
    rw [w594804, w815542, ← hy l]
    congr 1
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
    · rw [show (w300491.map (φ : w007973 K n (α ⊕ β) →+* S) (v805014 p K n den num) (.inr l)).coeff (i : ℕ) =
          φ ((v805014 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        w875609 den num hE φ l (y l) (hy l) i.2, w548559.w704070, w579870]
      all_goals rfl
  have hP : ∀ I ∈ w078326 p (fun _ : α ⊕ β => n) b, w724118 p I ≤ p ^ (n - 1) * b := fun I hI => by
    unfold w078326 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact w552974 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num) (monomial I 1)))
      = ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, w992058 I, w227730 (D p K I A), w579870]
        have e : n * (p ^ (n - 1) * b - w724118 p I) + n * w724118 p I = n * (p ^ (n - 1) * b) := by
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
    charP_of_injective_algebraMap (algebraMap K (FractionRing (w439130.w966260.v542217.w007973 K n (α ⊕ β)))).injective p
  exact w439130.w966260.w279396.w574035 den num hE
    (IsScalarTower.toAlgHom K (w439130.w966260.v542217.w007973 K n (α ⊕ β)) (FractionRing (w439130.w966260.v542217.w007973 K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
