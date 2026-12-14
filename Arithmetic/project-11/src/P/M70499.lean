import P.M49657
import P.M88554

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

section w748177

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem w255184 {ι κ : Type} (r : w300491 p κ (w759676.w330045 K n ι)) (w w' :
    ℝ) :
    w523061 p K n w r * w523061 p K n w' r ≤ w523061 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, w256183 hX hY, (ev K _ r).map_mul X Y⟩

private theorem w638425 {ι κ : Type} (r : w300491 p κ (w759676.w330045 K n ι)) :
    (1 : w759676.w330045 K n ι) ∈ w523061 p K n 0 r := by
  refine Submodule.mem_map.2 ⟨1, w423200.2 fun a ha => ?_, (ev K _ r).map_one⟩
  rw [support_one, Finset.mem_singleton] at ha
  rw [ha, w411926]

private theorem w738865 {ι κ : Type} (r : w300491 p κ (w759676.w330045 K n
    ι)) (a : ℝ)
    {w w' : ℝ} {x y : w759676.w330045 K n ι} (hx : x ∈ w523061 p K n w r * w271546 p _ K 1
        (a * w))
    (hy : y ∈ w523061 p K n w' r * w271546 p _ K 1 (a * w')) :
    x * y ∈ w523061 p K n (w + w') r * w271546 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (w255184 r w w')
    (Submodule.mul_le.2 fun _ hx _ hy => w294710 hx hy) h

private theorem w718107 {ι κ σ : Type} (r : w300491 p κ
    (w759676.w330045 K n ι))
    (z : w300491 p σ (w759676.w330045 K n ι)) (a : ℝ)
    (hz : ∀ v : v973332 fun _ : σ => n,
      (z v.1.1).coeff v.1.2 ∈ w523061 p K n (w269440 p v) r * w271546 p _ K 1 (a * w269440 p v))
    (I : v174850 fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ w523061 p K n (v957260 p 1 I) r * w271546 p _ K 1 (a * v957260 p 1 I) := by
  classical
  have h1 : (1 : w759676.w330045 K n ι) ∈ w523061 p K n 0 r * w271546 p _ K 1 (a * 0) := by
    rw [← mul_one (1 : w759676.w330045 K n ι), mul_zero]
    exact Submodule.mul_mem_mul (w638425 r) (w860551 le_rfl)
  have w462571 (v : v973332 fun _ : σ => n) (k : ℕ) : (z v.1.1).coeff v.1.2 ^ k ∈
      w523061 p K n (k * w269440 p v) r * w271546 p _ K 1 (a * (k * w269440 p v)) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact w738865 r a ih (hz v)
  have key (s : Finset (v973332 fun _ : σ => n)) : (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      w523061 p K n (∑ v ∈ s, (I v : ℝ) * w269440 p v) r *
        w271546 p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * w269440 p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert v s w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
      exact w738865 r a (w462571 v (I v)) ih
  have e : v957260 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * w269440 p v := by
    simp [v957260, Finsupp.weight_apply, Finsupp.sum]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

private theorem w994583 {ι κ : Type} {a : ℝ} {Q : w759676.w330045 K n ι}
    (hn : 0 < n)
    {I : v174850 fun _ : κ => n} {x : ℕ} (hI : v957260 p 1 I ≤ x)
    (hQ : Q ∈ w271546 p _ K 1 (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    Q ^ (n * (p ^ (n - 1) * x - w724118 p I)) ∈ w271546 p _ K 1 (n * a * (x - v957260 p 1 I)) := by
  have hL := w552974 hn hI
  have hp : (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine w579604 (le_of_eq ?_) (w539713 hQ _)
  push_cast [hL, w515961, zero_add, pow_one]
  linear_combination (n * a * x : ℝ) * hp

end w748177

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

theorem w144678 {c t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c)
    (w640775 : w759676.w128597 p K n (β := β) den ≠ 0) {b : ℕ} {A : w759676.w330045 K n
        (α ⊕ β)} (w802162 : t ≤ b)
    (hA : A ∈ w271546 p _ K 1 b) (hV : w759676.w938307 p K n den num A) :
    w759676.w128597 p K n (β := β) den ^ (n * (b - t)) * w967481 p K n den num
        t A ∈
      w759676.w457808 p K n t b (w759676.w008463 p K n den num) * w271546 p _ K 1 (b + n *
          c * b : ℕ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hd₀ : (w258511 p K n (β := β) den).coeff 0 ∈
      w271546 p _ K 1 (c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    simpa only [one_mul] using w448792 (τ := 1) (t₀ := 1) den hden
      zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) hn
  set f : v174850 (fun _ : α ⊕ β => n) → w759676.w330045 K n (α ⊕ β) := fun I => D p K I A *
    ((w258511 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - w724118 p I)) *
      ev K _ (v805014 p K n den num) (monomial I 1)) with hf
  have w800715 : w759676.w128597 p K n (β := β) den ^ (n * (b - t)) * w967481 p K
      n den num t A =
      ∑ I ∈ w464738 p (fun _ : α ⊕ β => n) t, f I := by
    rw [w393240, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := w552974 hn (w741346.1 hI).le
    have w836084 := hL.trans (Nat.mul_le_mul_left (p ^ (n - 1)) w802162)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - w724118 p I) =
        n * (p ^ (n - 1) * b - w724118 p I) := by
      zify [w802162, hL, w836084]
      ring
    simp only [hf, w759676.w128597, w258511]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (w232789 p (fun _ : α ⊕ β => n) b)
    (fun I => v957260 p 1 I < t) f
  have w780468 : (w232789 p (fun _ : α ⊕ β => n) b).filter (fun I => v957260 p 1 I < t) =
      w464738 p _ t := by
    ext I
    rw [Finset.mem_filter, w701118, w741346]
    exact ⟨And.right, fun h => ⟨h.le.trans (by exact_mod_cast w802162), h⟩⟩
  rw [w780468, w808135 den num hn w640775 hA hV] at hsplit
  rw [w800715, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter, w701118, not_lt] at hI
  obtain ⟨w142204, w982066⟩ := hI
  have hm := w718107 (w759676.w008463 p K n den num)
      (v805014 p K n den num)
    (((n : ℝ) - 1) * c) (fun v => by
      rcases h : v.1.1 with a | l
      · simp [v805014]
      · simpa [w269440, h, mul_assoc] using
          w575532 den num hden hnum l v.2) I
  have w163184 : w523061 p K n (v957260 p 1 I) (w759676.w008463 p K n den num) ≤
      w759676.w457808 p K n t b (w759676.w008463 p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨w910113.2 fun a ha => (w423200.1 hQ a ha).symm ▸ w982066,
      w606670.2 fun a ha => (w423200.1 hQ a ha).symm ▸ w142204⟩
  have hy := w294710 (w780248 I hA) (w994583 hn w142204 hd₀)
  have hx := Submodule.mul_mem_mul (mul_le_mul' w163184 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hd := w073840 (p := p) (fun _ => zero_le_one) I
  have hle : ((n : ℝ) - 1) * c * v957260 p 1 I + ((b : ℝ) - v957260 p 1 I + n * c * (b - v957260 p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hd]
  have hfI : f I = ev K _ (v805014 p K n den num) (monomial I 1) * (D p K I A *
      (w258511 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - w724118 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy => w579604 hle (w294710 hx hy)) hx

end w403962.w785832
