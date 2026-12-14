import P.M23824

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w073877 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : w300491 p ι S) (I : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial I 1) =
      c ^ w724118 p I * ev K dep y (monomial I 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, w548559.w704070, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  rw [w724118, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem w686236 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    w759676.w092630 p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (w759676.w092630 p K z P) := by
  have h : w759676.w092630 p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (w759676.w092630 p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · ext j
      simp [w759676.w092630, WittVector.map_coeff]
    · simp [w759676.w092630]
  exact RingHom.congr_fun h P

private theorem w570243 {S : Type} [CommRing S] [CharP S p] {n j : ℕ}
    (hj : j < n) (η D : WittVector p S) :
    (η * (D * w426249 n D)).coeff j =
      (η * WittVector.teichmuller p (D.coeff 0) ^ n).coeff j := by
  have h := congrArg (fun Z => (Z : TruncatedWittVector p n S).coeff ⟨j, hj⟩)
    (congrArg (WittVector.truncate n η * ·) (w287405 n D))
  simpa only [← map_mul, WittVector.coeff_truncate] using h

variable [CharP K p] {n : ℕ} {α β : Type} [Finite α] [Finite β]

omit [CharP K p] in
private theorem w024925 {S : Type} [Field S] [Algebra K S]
    [CharP S p] (φ : w759676.w330045 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {b : ℕ}
    {A : w759676.w330045 K n (α ⊕ β)} (hn : 0 < n) (w640775 : w759676.w128597 p K n
        (β := β) den ≠ 0)
    (hA : A ∈ w271546 p _ K 1 b) (hV : w759676.w938307 p K n den num A) :
    ∑ I ∈ w232789 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((w258511 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - w724118 p I)) *
        ev K _ (v805014 p K n den num) (monomial I 1)) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set ψ : w759676.w330045 K n (α ⊕ β) →+* S := (φ : w759676.w330045 K n (α ⊕ β) →+* S)
  set w601201 := w258511 p K n (β := β) den
  set d₀ := φ (w601201.coeff 0)
  have hd₀ : d₀ ≠ 0 := by
    refine fun h => w640775 ?_
    have h0 : w601201.coeff 0 = 0 := hφ (by rw [map_zero]; exact h)
    change w601201.coeff 0 ^ p ^ (n - 1) = 0
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hU : IsUnit (WittVector.map ψ w601201) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by rwa [WittVector.map_coeff])
  let X : w300491 p (α ⊕ β) S := w300491.map ψ (w317477 p _ K)
  let y : β → WittVector p S := fun l =>
    WittVector.map ψ (w759676.w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, WittVector.map ψ w601201 * y l =
      WittVector.map ψ (w759676.w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)) := fun l => by
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : w300491 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map ψ (w317477 p _ K (.inl a)) := by
    funext a
    simp [η, X, w300491.map]
  have hden : w759676.w092630 p K ((X + η) ∘ Sum.inl) den = WittVector.map ψ w601201 := by
    rw [hxl, w686236]
    rfl
  have w307406 : ev K _ (X + η) A = 0 :=
    hV S (X + η) (by rwa [hden, WittVector.map_coeff]) fun l => by
      rw [hden, hxl, w686236, ← hy l]
      simp [η]
  have w992058 : ∀ I : v174850 fun _ : α ⊕ β => n, φ (ev K _ (v805014 p K n den num) (monomial I 1)) =
      (d₀ ^ n) ^ w724118 p I * ev K _ η (monomial I 1) := fun I => by
    rw [w968919, ← w073877]
    congr 1
    refine w480998 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [v805014, w300491.map, η]
    · have key : w300491.map ψ (v805014 p K n den num) (.inr l) =
          (y l - X (.inr l)) * (WittVector.map ψ w601201 * w426249 n (WittVector.map ψ w601201)) := by
        simp only [w300491.map, v805014, Sum.elim_inr, w759676.w008463, map_mul, map_neg,
            map_sub,
          w807089, ← hy l, X, w601201, w258511]
        ring
      rw [key, w570243 i.2, ← map_pow, mul_comm, w548559.w704070,
        WittVector.map_coeff, w548559.w704070]
      rfl
  have hsupp : (w073250 p _ K A).support ⊆ w232789 p (fun _ : α ⊕ β => n) b := by
    refine fun I hI => w701118.2 ?_
    by_contra! hlt
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hI)
    have h1 := w606670.1 (w780248 I hA) a (mem_support_iff.mpr ha)
    linarith [w073840 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) a]
  apply hφ
  rw [map_zero, map_sum]
  calc _ = ∑ I ∈ w232789 p (fun _ : α ⊕ β => n) b,
          d₀ ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hw := w552974 hn (w701118.1 hI)
        rw [map_mul, map_mul, map_pow, w992058 I, show φ (D p K I A) = ev K _ X (D p K I A) by
          simpa only [w323136] using w968919 φ (w317477 p (fun _ : α ⊕ β => n) K) (D p K I A)]
        rw [← Nat.sub_add_cancel hw, mul_add, pow_add, Nat.add_sub_cancel, ← pow_mul]
        ring
    _ = d₀ ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, v393700 X η A hsupp]
    _ = 0 := by rw [w307406, mul_zero]

theorem w808135 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {b : ℕ} {A : w759676.w330045 K n (α ⊕ β)} (hn
        : 0 < n)
    (w640775 : w759676.w128597 p K n (β := β) den ≠ 0) (hA : A ∈ w271546 p _ K 1 b)
    (hV : w759676.w938307 p K n den num A) :
    ∑ I ∈ w232789 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((w258511 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - w724118 p I)) *
        ev K _ (v805014 p K n den num) (monomial I 1)) = 0 := by
  let S := FractionRing (w759676.w330045 K n (α ⊕ β))
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact w024925 (IsScalarTower.toAlgHom K _ S)
    (IsFractionRing.injective _ _) den num hn w640775 hA hV

end w403962.w785832
