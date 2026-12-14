import P.M71588
import P.M89925
import Q.M31110

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def w183838 (n k : ℕ) (τ : ι → ℝ) : w056039 ι φ s → ℝ
  | Sum.inl l => w927159 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def v356603 (n : ℕ) (hn : 0 < n) : v973332 (fun _ : w056039 ι φ s => n) := ⟨(w568198, 0), hn⟩

def w562748 (n k : ℕ) (τ : ι → ℝ) : w056039 ι φ s → ℕ
  | Sum.inl l => w927159 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def w544844 (n k : ℕ) (τ : ι → ℝ) (a : v174850 (fun _ : w056039 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : v973332 (fun _ : w056039 ι φ s => n) => w562748 n k τ v.1.1 * p ^ v.1.2) a

def w904492 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : v129527 K (fun _ : w056039 ι φ s => n)) :
    v129527 K (fun _ : w056039 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) (F.coeff a)

def v931748 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : v129527 K (fun _ : w056039 ι φ s => n)) :
    v129527 K (fun _ : w056039 ι φ s => n) :=
  w904492 p K n k hn τ (p ^ (n - 1) * E) F

def w714695 (n : ℕ) : WittVector p (v129527 K (fun _ : w056039 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(w568198, j), h.2⟩ else 0

def w892533 (n w219224 : ℕ) : WittVector p (v129527 K (fun _ : w056039 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((w219224 + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * w714695
      (ι := ι) (φ := φ) (s := s) p K n ^ i

def w049056 (n k : ℕ) (τ : ι → ℝ) : v129527 K (fun _ : ι => n) →ₐ[K] v129527 K (fun _ : w056039 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l) * w892533 p K n
      (w927159 n k τ l))

def w665140 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(w582906 n k : ℝ) * γ j⌉₊ + n * k

def w951190 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → v129527 (w080701.w702044 p) fun _ :
    ι => n :=
  fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def w307856 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    w300491 p (w844196 κ φ s) (v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n) :=
  fun i => aeval (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p)) (w913770 n k τ ρ u i)
def w179036 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n :=
  fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (w024830 s j f))) ^ g j f
end

end w439130.E.w735106

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def w713174 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (v129527 K (fun _ : w056039 ι φ s => n)) :=
  restrictSupport K {a | w544844 p n k τ a ≤ N}
def w067364 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (v129527 K (fun _ : w056039 ι φ s => n)) :=
  restrictSupport K {a | w544844 p n k τ a = N}
open Classical in
def w754557 (n : ℕ) (hn : 0 < n) : v129527 K (fun _ : w056039 ι φ s => n) →ₐ[K] v129527 K (fun _ : w056039 ι φ s => n) :=
  aeval fun v => if v = v356603 n hn then 1 else X v
def w077719 : w056039 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def w858058 (n : ℕ) (hn : 0 < n) : v129527 K (fun _ : w056039 ι φ s => n) := X (v356603 n hn) ^ p ^ (n - 1)
def w768393 (n : ℕ) : w300491 p (w056039 ι φ s) (v129527 K (fun _ : w056039 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + w714695 p K n
  | l => w317477 p (fun _ : w056039 ι φ s => n) K l
end

def w438915 (n k : ℕ) : ℕ := 3 * w582906 n k * k ^ 3

def w737806 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : v129527 K (fun _ : w056039 ι φ s => n)),
  (F ∈ w713174 p K n k τ N → G ∈ w713174 p K n k τ N' → w904492 p K n k hn τ (N + N') (F * G) =
      w904492 p K n k hn τ N F * w904492 p K n k hn τ N' G) ∧
  w904492 (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (v356603 n hn) ^ N' ∧
  w904492 p K n k hn τ N (F + G) = w904492 p K n k hn τ N F + w904492 p K n k hn τ N G ∧
  (∀ c : K, w904492 p K n k hn τ N (c • F) = c • w904492 p K n k hn τ N F) ∧
  (F ∈ w713174 p K n k τ N → w904492 p K n k hn τ N F ∈ w067364 p K n k τ N) ∧
  (∀ d : ℝ, F ∈ w271546 p _ K 1 d → w904492 p K n k hn τ N F ∈ w271546 p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ w271546 p _ K (w077719 (ι := ι) (φ := φ) (s := s)) d →
      w904492 p K n k hn τ N F ∈ w271546 p _ K w077719 d) ∧
  (∀ E : ℕ, F ∈ w271546 p _ K (w183838 n k τ) E ↔ F ∈ w713174 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ w067364 p K n k τ N → w904492 p K n k hn τ N (w754557 K n hn G) = G)

def w811319 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : v129527 K (fun _ : ι => n)),
  w049056 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (v356603 n hn) = 0} ∧
  w049056 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K w077719 0 ∧
  (∀ d e : ℝ, P ∈ w271546 p _ K 1 d → P ∈ w271546 p _ K (fun l => (w927159 n k τ l : ℝ)) e →
    w049056 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K (w183838 n k τ) (e + (n - 1) * d) ∧
    w049056 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, w049056 (s := s) (φ := φ) p K n k τ
      (w199037 p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    w199037 p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → w056039 ι φ s) U))

def w161995 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime]
  (K : Type) [Field K] (w219224 : ℕ), ∀ j < n,
  (w892533 (ι := ι) (φ := φ) (s := s) p K n w219224).coeff j ∈ w713174 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : v174850 (fun _ : w056039 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = w568198 ∧ 0 < v.1.2}

def w482709 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support,
    ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def w819699 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ)
      [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ w271546 p _ (w080701.w702044 p) 1 k,
    w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ (w951190 p n u g j f * A) ∈
      w271546 p _ (w080701.w702044 p) (w183838 n k τ) (w438915 n k) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w438915 n k)
        (w049056 (s := s) p (w080701.w702044 p) n k τ (w951190 p n u g j f * A)) ∈
      (Submodule.span _ {w179036 (s := s) p n g j f} ⊔ w783971 p (w080701.w702044 p) n (w093005 k)
          (w307856 (s := s) p n k τ ρ u)) *
        w271546 p _ (w080701.w702044 p) 1 (2 * (w438915 n k : ℝ))

def w861151 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
  (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : v129527 (w080701.w702044 p) (fun _ : w056039 ι φ s => n),
    α ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ β ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ γ ∈ w271546 p _ _ 1 (2 * (a + G)) ∧
    1 = w858058 p _ n hn ^ a * α + w199037 p _ _ (X (w147868 j f 0)) ^ G * β +
      ((w307856 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def w054608 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (i : w844196 κ φ s),
  ((w307856 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      w199037 p _ (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom _) (w913770 n k τ ρ u i)) ∧
    ((w307856 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ w783971 p (w080701.w702044 p) n (w093005 k)
        (w307856 (s := s) p n k τ ρ u)

def w182755 : Prop := w737806 → w811319 → w054608 → w819699

end w439130.E.w735106

end

end

noncomputable section
namespace w439130.E.w735106

section w665400
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem w892657 (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact w892657 x (by omega)

theorem w520746 [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := w520746 x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]

theorem w172910 [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := w520746 x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, w892657 y i.2]
  simp

end w665400

section binomial
variable {A : Type*} [CommRing A]

theorem w574501 {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) *
        m ^ i = 1 := by
  obtain _ | n := n
  · have w754179 : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one w754179.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have w261048 : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have w424931 : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← w261048 k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, w424931, ih]

end binomial

end w439130.E.w735106

end

noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section w225906

theorem w521259 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : w300491 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : v129527 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : v973332 (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v =>
      (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem w866424 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {w103486 : ι' → ℕ} (z : w300491 p ι' K)
    (R : w300491 p ι (v129527 K w103486)) (P : v129527 K dep) :
    ev K w103486 z (ev K dep R P) = ev K dep (w300491.map (ev K w103486 z).toRingHom R) P := by
  change (ev K w103486 z).comp (aeval fun v : v973332 dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, w300491.map, WittVector.map_coeff]
  rfl

end w225906

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

theorem w220584 [CharP K p] {n : ℕ} (x : w300491 p (w056039 ι φ s) K) (hx : (x w568198).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
        (w714695 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x w568198) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
        (w714695 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j =>
      if j + 1 < n then (x w568198).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
      (w714695 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [w714695, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [w714695, hy, WittVector.coeff_mk,
            dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [w714695, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, w172910]

theorem w509455 [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : w300491 p (w056039 ι φ s) K)
    (hx : (x w568198).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
        (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l) * w892533 (ι := ι) (φ := φ) (s := s) p K n
            (w927159 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
          WittVector.truncate n (x w568198) ^ w927159 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := w220584 (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((w927159 n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n
          (WittVector.map (ev K (fun _ : w056039 ι φ s => n) x).toRingHom
        (w714695 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, w317477, WittVector.coeff_mk,
          dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [w892533, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact w574501 hmn _

end scale

end w439130.E.w735106

end

noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w826001 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → v129527 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end w439130.E.w735106

end

noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w738190 {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (w317477 p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      w199037 p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (v129527 K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (v129527 K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (w199037 p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (v129527 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (w317477 p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((w199037 p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C)
            (((iterateFrobenius (v129527 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (w317477 p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, w199037]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem w174619 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (v : v973332 (fun _ : σ => m + 1))
    (w573381 : v.1.2 = 0) : v957260 p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [w269440, w573381, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem w613919 : w054608 := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  have w640775 := w738190 p (w080701.w702044 p) n (w913770 (s := s) n k τ ρ u i)
  refine ⟨w640775, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have w121855 : 1 ≤ w093005 k := by
    have w376869 := Nat.one_le_pow 8 k hk
    unfold w093005
    omega
  let v : v973332 (fun _ : w844196 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : v129527 (w080701.w702044 p) (fun _ : w844196 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 := w174619 (σ := w844196 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact w795580.ge
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [w795580]
    exact_mod_cast w121855
  · simp only [AlgHom.toLinearMap_apply, map_pow, w695311, Nat.add_sub_cancel]
    rfl

end w439130.E.w735106

end
