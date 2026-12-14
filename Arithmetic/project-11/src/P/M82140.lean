import P.M16729
import P.M63012

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

omit [CharP K p] [Finite α] [Finite β] in
private theorem w646407 {I : v174850 fun _ : α ⊕ β => n}
    {v : v973332 fun _ : α ⊕ β => n} (w573381 : v ∈ I.support) {a : α} (ha : v.1.1 = .inl a) :
    ev K _ (v805014 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero w573381 ?_
  rw [ha]
  simp [v805014, Finsupp.mem_support_iff.1 w573381]

omit [CharP K p] in
private theorem w226228 (N : w759676.w330045 K n α) {J : v174850 fun _ : α ⊕ β => n}
    {v : v973332 fun _ : α ⊕ β => n} (w573381 : v ∈ J.support) {l : β} (hl : v.1.1 = .inr l) :
    D p K J (w759676.v576004 p K n .inl N) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let ω : α ⊕ β → ℝ := Sum.elim 0 1
  have hω : ∀ x, 0 ≤ ω x := by rintro (_ | _) <;> simp [ω]
  have hN : w759676.v576004 p K n .inl N ∈ w271546 p _ K ω 0 := by
    rw [w626043]
    exact w701161 p K Sum.inl_injective ω 0
      (w606670.2 fun a _ => by simp [ω, v957260, Finsupp.weight_apply])
  have w513829 : 0 < v957260 p ω J := by
    rw [v957260, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
      (mul_nonneg (hω _) (w267481 u).le)) ⟨v, w573381, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 w573381))
      (by simpa [ω] using w267481 v)
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  linarith [w606670.1 (w780248 J hN) a ha, w073840 (p := p) hω a]

theorem w883836 (t : ℕ) (N : w759676.w330045 K n α) (A :
    w759676.w330045 K n (α ⊕ β)) :
    w967481 p K n den num t (w759676.v576004 p K n .inl N * A) =
      w759676.v576004 p K n .inl N * w967481 p K n den num t A := by
  classical
  rw [w393240, w393240, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = .inl a
  · obtain ⟨v, w573381, a, ha⟩ := hI
    simp [w646407 den num w573381 ha]
  simp only [not_exists, not_and] at hI
  rw [← mul_assoc, w079083, Finset.sum_eq_single (0, I), w379477, Module.End.one_apply]
  · dsimp only
    ring
  · rintro ⟨J, J'⟩ hq w713276
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨v, w573381⟩ : J.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp_all
    have w421000 : v ∈ I.support := by
      simp only [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at w573381 ⊢
      omega
    rcases h : v.1.1 with a | l
    · exact absurd h (hI v w421000 a)
    · rw [w226228 N w573381 h, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

theorem w610506 {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    w967481 p K n den num t 1 = w759676.w128597 p K n (β := β) den ^ (n * t) :=
        by
  classical
  rw [w393240, Finset.sum_eq_single 0]
  · simp only [w379477, Module.End.one_apply, w724118, map_zero, Nat.sub_zero, ← one_def,
      map_one, mul_one, one_mul, w759676.w128597, w258511, ← pow_mul]
    ring_nf
  · intro I _ hI
    simp [w258541, coeff_one, Ne.symm hI]
  · intro h
    exact absurd (w741346.2 (by rw [w411926]; exact_mod_cast ht)) h

omit [CharP K p] in
private theorem w496032 {ι κ : Type} {τ : ι → ℝ} (z : w300491 p κ (w759676.w330045 K n
    ι)) (a : ℝ)
    (hz : ∀ v : v973332 fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ w271546 p _ K τ (a * w269440 p v))
    (I : v174850 fun _ : κ => n) : ev K _ z (monomial I 1) ∈ w271546 p _ K τ (a * v957260 p 1 I) := by
  classical
  have key (s : Finset (v973332 fun _ : κ => n)) : ∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v ∈
      w271546 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * w269440 p v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using w860551 (p := p) (K := K) (ω := τ) le_rfl
    | insert v s w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
      exact w294710 (w539713 (hz v) _) ih
  have e : a * v957260 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * w269440 p v) := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

omit [Finite α] [Finite β] in
private theorem w014457 {c : ℕ} (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : v973332 fun _ : α ⊕ β => n) :
    (v805014 p K n den num v.1.1).coeff v.1.2 ∈ w271546 p _ K τ (t₀ * (n * c + 1) * w269440 p v) := by
  have w573381 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [v805014]
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : w548559.w265716 (w820784 p K n τ u) ((c : ℤ) + 1) (n - 1)
      (w759676.w008463 p K n den num l) := by
    intro j hj
    have hb := w851414 (n := n) den num hden hnum ht₀ hτ l (j := j) (by omega)
    rw [w917852]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hinv : w548559.w265716 (w820784 p K n τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-w426249 n (w258511 p K n (β := β) den)) := by
    intro j hj
    have hb := w786677
      (fun j hj => w448792 (n := n) den hden ht₀ hτ hj) (j := j) (by omega)
    rw [w917852]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hb := w548559.w265716.mul hrel hinv v.1.2 (by omega)
  rw [w917852] at hb
  simp only [v805014, Sum.elim_inr]
  convert hb using 2
  simp only [u, w269440]
  push_cast
  ring

theorem w578229 {c t : ℕ} (hn : 0 < n) (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ γ : ℝ} {A : w759676.w330045 K n
        (α ⊕ β)}
    (ht₀ : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hA : A ∈ w271546 p _ K τ γ) :
    w967481 p K n den num t A ∈ w271546 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [w393240]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := w741346.1 hI
  have hL := w552974 hn hd.le
  have w723789 := w539713 (w448792 den hden ht₀ hτ hn)
    (n * (p ^ (n - 1) * t - w724118 p I))
  have w992058 := w496032 (v805014 p K n den num) (t₀ * (n * c + 1))
    (w014457 den num hden hnum ht₀ hτ) I
  refine w579604 ?_ (w294710 (w780248 I hA) (w294710 w723789 w992058))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ hp.ne')]
  have w795580 := w515961 (p := p) I
  have he : ((n * (p ^ (n - 1) * t - w724118 p I) : ℕ) : ℝ) *
      (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = n * t₀ * c * (t - v957260 p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_mul, zero_add, pow_one, w795580]
    linear_combination (n * t₀ * c * t) * hpn
  rw [he]
  have h1 : t₀ * v957260 p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le ht₀
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := w073840 (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

end w403962.w785832
