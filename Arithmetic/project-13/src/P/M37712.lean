import P.M67765

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem w515961 {ι : Type} (I : v174850 fun _ : ι => n) :
    v957260 p 1 I = w724118 p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [v957260, w724118, Finsupp.weight_apply, Finsupp.sum, w269440, Pi.one_apply, one_mul,
      Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem w646407 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : v174850 fun _ : α ⊕ β => n}
    {v : v973332 fun _ : α ⊕ β => n}
    (w573381 : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (v805014 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero w573381 ?_
  rw [ha]
  simp [v805014, Finsupp.mem_support_iff.1 w573381]

omit [Fact p.Prime] in
theorem w325765 (N : w007973 K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : v973332 fun _ : α => n =>
          (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : v973332 fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : w007973 K n α →ₐ[K] w007973 K n (α ⊕ β) => f N)
      (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, w695311]
  erw [rename_X]
  simp [w317477, v.2]
  rfl

theorem w226228 [Fintype α] [Fintype β] (N : w007973 K n α) {J : v174850 fun _ : α ⊕ β => n}
    {v : v973332 fun _ : α ⊕ β => n}
    (w573381 : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ w271546 p _ K ω 0 := by
    rw [w325765]
    refine w606670.2 fun b hb => ?_
    have w559697 : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1
          (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [w559697 u hu, zero_mul, smul_zero]).le
  have h1 := w780248 J h0
  have hpos : 0 < v957260 p ω J := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hω _) (w267481 u).le))
      ⟨v, w573381, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 w573381)) (by simpa [ω] using w267481 v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra w713276
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 w713276
  have := (w606670.1 h1) a ha
  have := w073840 (p := p) hω a
  linarith

theorem w484861 {ι : Type} {dep : ι → ℕ} {I : v174850 dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [w258541, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem w575752 [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : w007973 K n (α ⊕ β)) :
    v209279 p K n den num t A = ∑ I ∈ w861882 p (fun _ : α ⊕ β => n) t, D p K I A *
      ((w649324 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - w724118 p I)) *
        ev K _ (v805014 p K n den num) (monomial I 1)) := by
  simp [v209279, LinearMap.sum_apply, mul_assoc]

theorem w503957 {ι : Type} [Finite ι] {t : ℝ} {I : v174850 fun _ : ι => n} :
    I ∈ w861882 p (fun _ : ι => n) t ↔ v957260 p 1 I < t := by
  simp only [w861882, w078326, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem w657970 : w518688 := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [w575752, w575752, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, w573381, a, ha⟩ := hI
    rw [w646407 den num w573381 ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [w079083, Finset.sum_eq_single (0, I)]
    · rw [w379477]
      rfl
    · intro q hq w713276
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have w094685 : q.1 ≠ 0 := by
        intro h
        apply w713276
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, w573381⟩ := Finsupp.support_nonempty_iff.2 w094685
      have w421000 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at w573381 ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v w421000 a)
      · rw [w226228 N w573381 h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem w071097 : w721636 := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [w575752, Finset.sum_eq_single 0]
  · rw [w379477]
    simp only [Module.End.one_apply, w724118, map_zero, Nat.sub_zero, ← one_def, map_one,
        mul_one,
      one_mul, w445050, w649324]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [w484861 hI, zero_mul]
  · intro h
    exact absurd (w503957.2 (by simp [v957260]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem w620100 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : w007973 K n ι}
    (h : Q ∈ w271546 p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ w271546 p _ K ω γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

theorem w802198 {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : w007973 K n ι) ∈ w271546 p _ K ω γ := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [v957260] using hγ

def w926707 {ι : Type} (τ : ι → ℝ) (u : ℝ) : w548559.w560912 (w007973 K n ι) where
  F x := (w271546 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : w007973 K n ι) ∈ w271546 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact w802198 le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ w271546 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact w294710 ha hb

theorem w496032 {ι κ : Type} {τ : ι → ℝ} (z : w300491 p κ (w007973 K n ι)) (a : ℝ)
    (hz : ∀ v : v973332 fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ w271546 p _ K τ (a * w269440 p v))
    (I : v174850 fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ w271546 p _ K τ (a * v957260 p 1 I) := by
  classical
  have key : ∀ s : Finset (v973332 fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      w271546 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * w269440 p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w802198 (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
      exact w294710 (w539713 (hz v) _) ih
  have e : a * v957260 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * w269440 p v) := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem w062485 [CharP K p] {α β : Type} (hID : w347211)
    (w542852 : w790259)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : v973332 fun _ : α ⊕ β => n) :
    (v805014 p K n den num v.1.1).coeff v.1.2 ∈ w271546 p _ K τ (t₀ * (n * c + 1) * w269440 p v) := by
  have w573381 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [v805014]
  have hR := w542852 p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : w548559.w265716 (w926707 (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1)
      (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ w271546 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : w548559.w265716 (w926707 (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-w588920 n (w649324 p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (w649324 p K n den) (fun j hj => (hR j hj).1) j
        (by omega)).2
    show _ ∈ w271546 p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := w548559.w265716.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u =
      t₀ * (n * c + 1) * w269440 p v := by
    simp only [u, w269440]
    push_cast
    ring
  change (rel p K n den num l * -w588920 n (w649324 p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem w141354 : w768826 := by
  intro hID w542852 p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [w575752]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := w503957.1 hI
  have hR := w542852 p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := w724118 p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have w190203 : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have w158248 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self
        (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have w549564 : (L : ℝ) * q = v957260 p 1 I := by
    rw [w515961, hq, mul_div_assoc]
  have w788170 : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [w549564, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, w158248, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 w190203.le).le
  have w567160 := w539713 (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have w992058 := w496032 (v805014 p K n den num) (t₀ * (n * c + 1))
    (w062485 hID w542852 den num hden hnum h0 hτ) I
  refine w620100 (w294710 (w780248 I hA) (w294710 w567160 w992058)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - v957260 p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub w788170, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * w158248 - (n * t₀ * c) * w549564
  rw [he]
  have h1 : t₀ * v957260 p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := w073840 (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section w717044
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem w952001 {ι : Type} {ω : ι → ℝ} : (1 : w007973 K n ι) ∈ w548977 p _ K ω 0 := by
  classical
  refine w423200.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [v957260]

theorem w626846 {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    w271546 p (fun _ : ι => n) K ω a * w271546 p _ K ω a' ≤ w271546 p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => w294710 hx hy

theorem w029640 {ι κ : Type} (r : w300491 p κ (w007973 K n ι)) (w w' : ℝ) :
    w712334 p K n w r * w712334 p K n w' r ≤ w712334 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, w256183 hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem w486605 {ι κ : Type} (r : w300491 p κ (w007973 K n ι)) (a : ℝ) {w w' : ℝ}
    {x y : w007973 K n ι}
    (hx : x ∈ w712334 p K n w r * w271546 p _ K 1 (a * w))
    (hy : y ∈ w712334 p K n w' r * w271546 p _ K 1 (a * w')) :
    x * y ∈ w712334 p K n (w + w') r * w271546 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (w029640 r w w') (w626846 _ _) h

theorem w546380 {ι κ : Type} (r : w300491 p κ (w007973 K n ι)) (a : ℝ) :
    (1 : w007973 K n ι) ∈ w712334 p K n 0 r * w271546 p _ K 1 (a * 0) := by
  rw [← mul_one (1 : w007973 K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, w952001, by
      simp only [AlgHom.toLinearMap_apply, map_one]⟩) (w802198 le_rfl)

theorem w696698 {ι κ σ : Type} (r : w300491 p κ (w007973 K n ι))
    (z : w300491 p σ (w007973 K n ι)) (a : ℝ)
    (hz : ∀ v : v973332 fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ w712334 p K n (w269440 p v) r * w271546 p _ K 1
        (a * w269440 p v))
    (I : v174850 fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ w712334 p K n (v957260 p 1 I) r * w271546 p _ K 1 (a * v957260 p 1 I) := by
  classical
  have w462571 : ∀ (v : v973332 fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      w712334 p K n (k * w269440 p v) r * w271546 p _ K 1 (a * (k * w269440 p v)) := by
    intro v k
    induction k with
    | zero => simpa using w546380 r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact w486605 r a ih (hz v)
  have key : ∀ s : Finset (v973332 fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      w712334 p K n (∑ v ∈ s, (I v : ℝ) * w269440 p v) r * w271546 p _ K 1
          (a * ∑ v ∈ s, (I v : ℝ) * w269440 p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w546380 r a
    | insert v s w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
      exact w486605 r a (w462571 v (I v)) ih
  have e : v957260 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * w269440 p v := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem w994583 {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : w007973 K n ι} (hn : 0 < n)
    {I : v174850 fun _ : κ => n} {x : ℕ} (hI : v957260 p 1 I ≤ x)
    (hQ : Q ∈ w271546 p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    w724118 p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - w724118 p I)) ∈ w271546 p _ K τ (n * a * (x - v957260 p 1 I)) := by
  set L := w724118 p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w190203 : 0 < q := by positivity
  have w158248 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have w549564 : (L : ℝ) * q = v957260 p 1 I := by
    rw [w515961, hq, mul_div_assoc]
  have w328808 : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [w549564, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, w158248, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 w190203
  refine ⟨w328808, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - v957260 p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub w328808, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * w158248 - (n * a) * w549564
  have h := w539713 hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end w717044

theorem w942692 : w478137 := by
  intro w364377 w784561 w542852 p _ K _ _ n α β _ _ den num c t hn ht hden hnum w640775 b A w802162 hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast w802162
  have hR1 := w542852 p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have w567160 := (hR1 0 hn).1
  set f : v174850 (fun _ : α ⊕ β => n) → w007973 K n (α ⊕ β) := fun I => D p K I A *
    ((w649324 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - w724118 p I)) *
      ev K _ (v805014 p K n den num) (monomial I 1)) with hf
  have w800715 : w445050 p K n (β := β) den ^ (n * (b - t)) * v209279 p K n den num t A =
      ∑ I ∈ w861882 p (fun _ : α ⊕ β => n) t, f I := by
    rw [w575752, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (w994583 hn (w503957.1 hI).le w567160).1
    have w836084 : w724118 p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ w802162)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - w724118 p I) =
        n * (p ^ (n - 1) * b - w724118 p I) := by
      zify [w802162, hL, w836084]
      ring
    simp only [hf, w445050, w649324]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (w078326 p (fun _ : α ⊕ β => n) b)
    (fun I => v957260 p 1 I < t) f
  have w780468 : (w078326 p (fun _ : α ⊕ β => n) b).filter (fun I => v957260 p 1 I < t) =
      w861882 p _ t := by
    ext I
    simp only [w861882, w078326, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have w706780 : ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, f I = 0 :=
      w364377 p K n α β den num b A hn w640775 hA hV
  rw [w780468, w706780] at hsplit
  rw [w800715, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have w142204 : v957260 p 1 I ≤ b := by
    have := hI.1
    simp only [w078326, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have w982066 : (t : ℝ) ≤ v957260 p 1 I := not_lt.1 hI.2
  have w579870 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  have hm := w696698 (rel p K n den num) (v805014 p K n den num)
      (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [v805014]
      · have := w784561 p K n α β den num c hden hnum l v.1.2 v.2
        simpa [w269440, mul_assoc] using this) I
  have w163184 : w712334 p K n (v957260 p 1 I) (rel p K n den num) ≤
      w717044 p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨w910113.2 fun a ha => (w423200.1 hQ a ha).symm ▸ w982066,
      w606670.2 fun a ha => (w423200.1 hQ a ha).symm ▸ w142204⟩
  have w462571 := (w994583 hn w142204 w567160).2
  have hy := w294710 (w780248 I hA) w462571
  have hx := Submodule.mul_mem_mul (mul_le_mul' w163184 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * v957260 p 1 I + ((b : ℝ) - v957260 p 1 I + n * (1 * c) * (b - v957260 p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * v957260 p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (v805014 p K n den num) (monomial I 1) * (D p K I A *
      (w649324 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - w724118 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((w626846 _ _).trans fun Q hQ => w620100 hQ hle) hx

end w439130.w966260.w279396
