import P.M72622
import P.M47533

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

section Weight

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) I

omit [Fact p.Prime] in
theorem w515961 {ι : Type} (I : v174850 fun _ : ι => n) :
    v957260 p 1 I = (w724118 p I : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  simp only [v957260, w724118, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem w552974 {ι : Type} (hn : 0 < n) {I : v174850 fun _ : ι => n} {k : ℕ}
    (h : v957260 p 1 I ≤ k) : w724118 p I ≤ p ^ (n - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [w515961, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne',
    ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h.trans_eq (mul_comm _ _)

def w232789 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) :
    Finset (v174850 dep) :=
  (w563870 (p := p) (dep := dep) b).toFinset

def w464738 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) :
    Finset (v174850 dep) :=
  (w232789 p dep t).filter fun I => v957260 p 1 I < t

theorem w701118 {ι : Type} [Finite ι] {dep : ι → ℕ} {b : ℝ} {I : v174850 dep} :
    I ∈ w232789 p dep b ↔ v957260 p 1 I ≤ b := by
  rw [w232789, Set.Finite.mem_toFinset]
  rfl

theorem w741346 {ι : Type} [Finite ι] {dep : ι → ℕ} {t : ℝ} {I : v174850 dep} :
    I ∈ w464738 p dep t ↔ v957260 p 1 I < t := by
  rw [w464738, Finset.mem_filter, w701118]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

end Weight

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem w146448 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  exact (ite_ne_right_iff.1 h).1.symm

theorem w411926 (ω : ι → ℝ) : v957260 p ω (0 : v174850 dep) = 0 := by
  rw [v957260, map_zero]

theorem w731873 (ω : ι → ℝ) (a b : v174850 dep) : v957260 p ω (a + b) = v957260 p ω a + v957260 p ω b := by
  rw [v957260, v957260, v957260, map_add]

theorem w957474 (v : v973332 dep) : v957260 p 1 (Finsupp.single v 1) = w269440 p v := by
  simp [v957260, Finsupp.weight_apply]

variable [Fact p.Prime]

theorem w879107 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : v129527 K dep) ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => by rwa [w146448 ha, w411926]

theorem w002418 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : v129527 K dep) ∈ w360719 p dep K ω γ :=
  w910113.2 fun a ha => by rwa [w146448 ha, w411926]

theorem w860551 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : v129527 K dep) ∈ w271546 p dep K ω γ := by
  simpa using w879107 (1 : K) hγ

theorem w584408 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : v129527 K dep) ∈ w360719 p dep K ω γ := by
  simpa using w002418 (1 : K) hγ

theorem w825008 [Nontrivial K] {γ : ℝ} (v : v973332 dep) (h : w269440 p v ≤ γ) :
    (X v : v129527 K dep) ∈ w271546 p dep K 1 γ :=
  w606670.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, w957474]

theorem w912537 [Nontrivial K] {γ : ℝ} (v : v973332 dep) (h : γ ≤ w269440 p v) :
    (X v : v129527 K dep) ∈ w360719 p dep K 1 γ :=
  w910113.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, w957474]

theorem w579604 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w230931 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : w360719 p dep K ω γ ≤ w360719 p dep K ω γ' :=
  fun _ hQ => w910113.2 fun a ha => h.trans (w910113.1 hQ a ha)

end Degrees

section Filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def w820784 {ι : Type} (ω : ι → ℝ) (u : ℝ) : w548559.w560912 (w759676.w330045 K n ι) where
  F x := (w271546 p _ K ω (x * u)).toAddSubgroup
  one := by
    change (1 : w759676.w330045 K n ι) ∈ w271546 p _ K ω (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact (mem_restrictSupport_iff K).2 fun a ha => by
      rw [w146448 ha, Set.mem_ofPred_eq, w411926]
  mul {x y A B} hA hB := by
    classical
    change A * B ∈ w271546 p _ K ω (((x + y : ℤ) : ℝ) * u)
    refine (mem_restrictSupport_iff K).2 fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hc)
    rw [Set.mem_ofPred_eq, w731873, Int.cast_add, add_mul]
    exact add_le_add ((mem_restrictSupport_iff K).1 hA ha) ((mem_restrictSupport_iff K).1 hB hb)

variable {p K n}

omit [Fact p.Prime] in
theorem w917852 {ι : Type} {ω : ι → ℝ} {u : ℝ} {x : ℤ}
    {A : w759676.w330045 K n ι} :
    A ∈ (w820784 p K n ω u).F x ↔ A ∈ w271546 p _ K ω (x * u) := Iff.rfl

theorem w590271 {ι : Type} (ω : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (w820784 p K n ω u).F :=
  fun _ _ hxy _ hA => w579604 (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hA

end Filtration

section System

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def w053501 {ζ : Type} (k : ℕ) (R : w759676.w330045 K n ζ) :
    w759676.w330045 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((w317477 p (fun _ : Option ζ => n) K none).coeff 0 ^
      (n * (p ^ (n - 1) * k - w724118 p a)) *
    ev K _ (fun w => w317477 p (fun _ : Option ζ => n) K (some w) *
      w426249 n (w317477 p (fun _ : Option ζ => n) K none)) (monomial a 1))

def w523061 {ι κ : Type} (w : ℝ) (r : w300491 p κ (w759676.w330045 K n ι)) :
    Submodule K (w759676.w330045 K n ι) :=
  (w548977 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def w258511 : WittVector p (w759676.w330045 K n (α ⊕ β)) :=
  w759676.w092630 p K (fun a => w317477 p _ K (.inl a)) den

def v805014 : w300491 p (α ⊕ β) (w759676.w330045 K n (α ⊕ β)) :=
  Sum.elim 0 fun l =>
    w759676.w008463 p K n den num l * -w426249 n (w258511 p K n den)

def w967481 [Finite α] [Finite β] (t : ℕ) :
    w759676.w330045 K n (α ⊕ β) →ₗ[K] w759676.w330045 K n (α ⊕ β) :=
  ∑ I ∈ w464738 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((w258511 p K n den).coeff 0 ^
        (n * (p ^ (n - 1) * t - w724118 p I)) *
      ev K _ (v805014 p K n den num) (monomial I 1)) ∘ₗ D p K I

omit [CharP K p] in
theorem w393240 [Finite α] [Finite β] (t : ℕ)
    (A : w759676.w330045 K n (α ⊕ β)) :
    w967481 p K n den num t A =
      ∑ I ∈ w464738 p (fun _ : α ⊕ β => n) t, D p K I A *
        ((w258511 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - w724118 p I)) *
          ev K _ (v805014 p K n den num) (monomial I 1)) := by
  simp [w967481, LinearMap.sum_apply, mul_assoc]

def w313231 {ι : Type} (T : w759676.w330045 K n ι →ₗ[K] w759676.w330045 K n ι)
    (θ a : ℕ) (P : w759676.w330045 K n ι) :
    Submodule K (w759676.w330045 K n ι) :=
  Submodule.span K
    {x | ∃ I : v174850 fun _ : ι => n, v957260 p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

end System

def w110723 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def w654154 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def w666013 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def w681741 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def w387369 (n k θ a : ℕ) : ℕ :=
  (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def w551211 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def w029926 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : v129527 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ w548977 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        w199037 p dep K h ∈ w652669 p (2 * S) Q

end w403962.w785832
