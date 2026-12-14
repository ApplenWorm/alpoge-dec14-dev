module

public import P.M81457

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : w322504.{0} K}

theorem w620398 {X : Type*} [MetricSpace X] [w903466 X] {x y : X} (h : w225675 x ^ 2 + w225675 y ^ 2 ≤ 2 * w530770 x y) :
    x = y := by
  have h₁ := v758105 x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem w364040 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) : 2 * w530770 x y ≤ w225675 x ^ 2 + w225675 y ^ 2 := by
  have h₁ := v758105 x y
  nlinarith [sq_nonneg (dist x y)]

theorem w805144 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → w559729 M} (hn : w560912.w880964 (y a) (y b)) (hz : w560912.w746031 (y a) (y b) (y c)) (s : OnePoint K) :
    w926984 p {a, b, c} y s = y c := by
  have w484628 : w478944 (y a) (y b) (y c) := (hn.w584887 _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [w661912]; exact hn
  let y₀ : OnePoint K → w559729 M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases w573381 : v = a <;> simp [y₀, α, w573381]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), w560912.w746031 (y a) (y b) (y₀ v) := fun v w573381 => by
    rw [hn.w584887]
    simp only [Finset.mem_insert, Finset.mem_singleton] at w573381
    rcases w573381 with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, w478944] using (w216329 hn').symm
    · simpa [y₀, hac.symm, w478944] using w484628
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : w926984 p {a, b, c} y₀ s = w926984 p {b, c} y₀ s :=
    w144377 p y₀ s (Finset.subset_insert _ _) fun v w573381 hv' => by
      rcases Finset.mem_insert.1 w573381 with rfl | w573381
      · simp [y₀]
      · exact absurd w573381 hv'
  rw [w771558 p _ y _ s fun v _ => hy v, w406516 p _ y₀ s hn hk α, hsum, one_smul, hsub,
    w357515 p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [w661912 (y b)]
  exact w478944.v193183 hn' w484628.symm

theorem w759759 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : w559729 M) : ∃ l : OnePoint K → w559729 M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : w250134 p M,
      w628217.w943908 {a, b, c} l ξ = w628217.v748064 a x ξ + w628217.v748064 b y ξ + w628217.v748064 c z ξ - ξ.v201174 := by
  let l : OnePoint K → w559729 M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [w628217.w943908, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem w584052 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : w559729 M}
    (hn : w560912.w880964 n n') (hz : w478944 n n' z) {ξ : w250134 p M} (hξ : ξ.w106031) :
    w628217.v748064 a n ξ + w628217.v748064 b n' ξ + w628217.v748064 c z ξ - ξ.v201174 ≤ w530770 ξ (w628217.w220534 _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := w759759 (p := p) hab hac hbc n n' z
  have hh : v090231 p {a, b, c} l = w628217.w220534 _ z := w628217.w028829 _ _ fun s => by
    rw [w865830, w628217.w714518, w805144 hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.w584887]), lc]
  have h := (w518792 p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem w748948 (u : w559729 M) : (w628217.w220534 (w143928.v254319 K p) u).w106031 := by simp [w628217.w106031, w628217.w060490]

theorem w703068 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : w559729 M) {ξ : w250134 p M}
    (hξ : ξ.w106031) : w628217.v748064 a x ξ + w628217.v748064 b y ξ + w628217.v748064 c z ξ - ξ.v201174 + (w530770 x u + w530770 y u + w530770 z u) ≤
      w628217.v748064 a x (ξ ⊞₂ w628217.w220534 _ u) + w628217.v748064 b y (ξ ⊞₂ w628217.w220534 _ u) + w628217.v748064 c z (ξ ⊞₂ w628217.w220534 _ u) -
        w628217.v201174 (ξ ⊞₂ w628217.w220534 _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := w759759 (p := p) hab hac hbc x y z
  have h := w628217.w661804 {a, b, c} l hξ (w748948 u)
  simpa only [hl, w628217.w075439, w628217.v201174, w628217.w060490, ENNReal.toReal_zero, sub_zero] using h

theorem w960243 {a b : OnePoint K} (hab : a ≠ b) {n n' : w559729 M} (hn : w560912.w880964 n n') {ξ : w250134 p M}
    (hξ : ξ.w106031) : w628217.v748064 a n ξ + w628217.v748064 b n' ξ ≤ ξ.v201174 := by
  have h := w145365 p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← w903466.v720974 (0 : w559729 M), w628217.w591086, w903466.v720974, w087532] at h
  linarith

theorem w020236 (s : OnePoint K) (z : w559729 M) (ξ : w250134 p M) : 2 * w628217.v748064 s z ξ ≤ w225675 z ^ 2 + w225675 ξ ^ 2 := by
  have h₁ := w628217.w863831 ξ s z
  have h₂ := w364040 z (ξ.v892529 s)
  rw [w628217.w528274] at h₂
  linarith

theorem w070706 {s : OnePoint K} {z : w559729 M} {ξ : w250134 p M} (h : w225675 z ^ 2 + w225675 ξ ^ 2 ≤ 2 * w628217.v748064 s z ξ) :
    ξ.v892529 s = z := by
  have h₁ := w628217.w863831 ξ s z
  exact (w620398 (by rw [w628217.w528274]; linarith)).symm

structure Frame (η : w250134 p M) (a b c : OnePoint K) (n n' y : w559729 M) : Prop where
  w085426 : a ≠ b
  ac : a ≠ c
  w910061 : b ≠ c
  w224517 : w560912.w880964 n n'
  fin : η.w106031
  dg : η.v201174 ≤ w628217.v748064 a n η + w628217.v748064 b n' η
  full : w225675 y ^ 2 + w225675 η ^ 2 ≤ 2 * w628217.v748064 c y η

namespace Frame
variable {η : w250134 p M} {a b c : OnePoint K} {n n' y z : w559729 M}

theorem w189383 (h : Frame η a b c n n' y) (hz : w478944 n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    w530770 y z ≤ w530770 η (w628217.w220534 _ z) + ε * w225675 z ^ 2 / 2 := by
  have h₁ := w584052 h.w085426 h.ac h.w910061 h.w224517 (hz.smul ε) h.fin
  rw [w628217.w591086, w659468] at h₁
  have h₂ := w628217.w887848 η c y (ε • z)
  have h₃ := v758105 y (ε • z)
  rw [w659468, w889675] at h₃
  have h₄ : w225675 y = w225675 η := by rw [← w070706 h.full, w628217.w528274]
  have h₅ := sq_nonneg (dist y (ε • z) - w225675 η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * w530770 y z ≤ ε * (w530770 η (w628217.w220534 _ z) + ε * w225675 z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem w528445 (h : Frame η a b c n n' y) (hz : w478944 n n' z) : w530770 η (w628217.w220534 _ z) = w530770 y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [w628217.w714518, w070706 h.full] using w628217.w024730 η (w628217.w220534 _ z) c
  · have hpos : 0 < δ / (w225675 z ^ 2 + 1) := by positivity
    have h₁ : w530770 y z ≤ w530770 η (w628217.w220534 _ z) + δ / (w225675 z ^ 2 + 1) * w225675 z ^ 2 / 2 :=
      h.w189383 hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (w225675 z ^ 2 + 1) * w225675 z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem w821795 (h : Frame η a b c n n' y) (hz : w478944 n n' z) :
    w628217.v748064 a z η = w628217.v748064 a n η + w530770 y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [w661912]; exact h.w224517
  have hk : w478944 n n' (z ⊞₂ n') := hz.box h.w224517 (w216329 hn').symm
  have h₁ := w628217.w935685 η a n (z ⊞₂ n')
  rw [w661912 n, w478944.v193183 hn' hz.symm, w044525, h.w528445 hk] at h₁
  have h₂ := w145365 p h.w085426 z n' h.fin
  rw [h.w528445 hk] at h₂
  linarith [h.dg]
end Frame

end w357961.w080701.w564828
