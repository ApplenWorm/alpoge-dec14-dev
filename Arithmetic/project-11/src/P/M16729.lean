import P.M23824
import P.M64798

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

section w145722

omit [CharP K p] in
private theorem w186371 (hn : 1 ≤ n) (γ : ℝ) (x : ℤ) (i : ℕ) :
    ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [CharP K p] in
private theorem w310141 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (w759676.w330045 K n ι)} (hn : 1 ≤ n)
    (hD : ∀ j < n, D.coeff j ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) :
    w548559.w265716 (w820784 p K n ω (γ / (p : ℝ) ^ (n - 1))) ((n : ℤ) - 1) (n - 1)
      (w426249 n D) := by
  refine w076990 n fun i hi => ?_
  rw [w917852, w186371 hn, Int.cast_one, one_mul]
  exact hD i (by omega)

omit [CharP K p] in
private theorem w398426 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {A : w759676.w330045 K n ι} {j : ℕ} (hj : j < n)
    (h : A ∈ (w820784 p K n ω (γ / (p : ℝ) ^ (n - 1))).F (((n : ℤ) - 1) * (p : ℤ) ^ j)) :
    A ∈ w271546 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  rwa [w917852, w186371 (by omega), Int.cast_sub, Int.cast_natCast,
    Int.cast_one] at h

omit [CharP K p] in
theorem w861085 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (w759676.w330045 K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (w426249 n D).coeff j ∈
      w271546 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  w398426 hj
    (w310141 (by omega) hD j (by omega))

omit [CharP K p] in
theorem w786677 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (w759676.w330045 K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (-w426249 n D).coeff j ∈
      w271546 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  w398426 hj
    ((w310141 (by omega) hD).v480196 j (by omega))

end w145722

section Relations

omit [CharP K p] in
private theorem w367167 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀)
    (l : ι) {m : ℕ} (hm : m < n) :
    w548559.w265716 (w820784 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m
      (w317477 p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := hj.trans_lt hm
  let v : v973332 fun _ : ι => n := ⟨(l, j), hjn⟩
  have hX : (w317477 p (fun _ : ι => n) K l).coeff j = X v := w711854.w995281 v
  rw [w917852, hX]
  refine w606670.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  rw [v957260, Finsupp.weight_single, one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) (by positivity)
    _ = ((1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

omit [CharP K p] in
private theorem w984538 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (w759676.w330045 K n ι) r ∈ (w820784 p K n τ u).F 0 := by
  rw [w917852, Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact w879107 r le_rfl

omit [CharP K p] in
private theorem w899074 {σ S : Type} [CommRing S] [Algebra K S] {Φ : w548559.w560912 S}
    (hΦ : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} (hx : ∀ i, w548559.w265716 Φ 1 m (x i))
    {P : MvPolynomial σ (WittVector p K)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    w548559.w265716 Φ e m (w759676.w092630 p K x P) := by
  rw [w759676.w092630, coe_eval₂Hom, eval₂_eq]
  refine w548559.w265716.v078602 fun a ha => ?_
  refine ((w548559.w265716.w220534 hK (P.coeff a)).mul (w693423 _ x a fun i _ => hx i)).mono hΦ ?_
  rw [zero_add, mul_one, Nat.cast_le]
  exact (le_totalDegree ha).trans hP

omit [Fact p.Prime] [CharP K p] in
private theorem w067486 {ι : Type} {τ : ι → ℝ} {t₀ y : ℝ} {x : ℤ}
    (hx : (x : ℝ) = y) {j : ℕ} {A : w759676.w330045 K n ι}
    (h : A ∈ (w820784 p K n τ (t₀ * p / (p : ℝ) ^ n)).F (x * (p : ℤ) ^ j)) :
    A ∈ w271546 p _ K τ (t₀ * y * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  subst hx
  rw [w917852] at h
  convert h using 2
  push_cast
  ring

variable {α β : Type}

omit [CharP K p] in
theorem w448792 (den : MvPolynomial α (WittVector p K)) {c : ℕ}
    {τ : α ⊕ β → ℝ} {t₀ : ℝ} (hden : den.totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) {j : ℕ} (hj : j < n) :
    (w258511 p K n (β := β) den).coeff j ∈
      w271546 p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  w067486 (Int.cast_natCast c)
    (w899074 (w590271 τ (by positivity)) (w984538 τ _)
      (fun a => w367167 (fun l => (hτ l).2) (.inl a) hj) hden j le_rfl)

omit [CharP K p] in
theorem w851414 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {c : ℕ} {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (l : β) {j : ℕ} (hj : j < n) :
    (w759676.w008463 p K n den num l).coeff j ∈
      w271546 p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hΦ : Monotone (w820784 p K n τ (t₀ * p / (p : ℝ) ^ n)).F :=
    w590271 τ (by positivity)
  have huni : ∀ l, w548559.w265716 (w820784 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (w317477 p (fun _ : α ⊕ β => n) K l) := fun l =>
    w367167 (fun l => (hτ l).2) l hj
  have hK := w984538 (p := p) (K := K) (n := n) τ (t₀ * p / (p : ℝ) ^ n)
  have w594804 := w899074 hΦ hK (fun a => huni (.inl a)) hden
  have w815542 := w899074 hΦ hK (fun a => huni (.inl a)) (hnum l)
  have hrel : w548559.w265716 (w820784 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
      (w759676.w008463 p K n den num l) := by
    simp only [w759676.w008463, sub_eq_add_neg]
    exact (w594804.mul (huni (.inr l))).add (w815542.v480196.mono hΦ (by omega))
  exact w067486 (by norm_num) (hrel j le_rfl)

end Relations

end w403962.w785832
