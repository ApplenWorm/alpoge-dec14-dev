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

theorem w620398 {X : Type*} [MetricSpace X] [w903466 X] {x y : X}
    (h : w225675 x ^ 2 + w225675 y ^ 2 ≤ 2 * w530770 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [v758105 x y])

theorem w364040 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) :
    2 * w530770 x y ≤ w225675 x ^ 2 + w225675 y ^ 2 := by
  nlinarith [v758105 x y]

theorem w748948 (u : w559729 M) : (w628217.w220534 (w143928.v254319 K p) u).w106031 := by
  simp [w628217.w106031, w628217.w060490]

private theorem w618258 {N : Finset (OnePoint K)} {y y' : OnePoint K → w559729 M} {h h' : w250134 p M}
    (H : w628217.w421156 N y h) (H' : w628217.w421156 N y' h') (e : ∀ v ∈ N, y v = y' v) : h = h' :=
  dist_le_zero.1 ((H.v591684 H').trans (Finset.sum_nonpos fun v w573381 => by rw [e v w573381, dist_self]))

private theorem w776519 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {n n' z : w559729 M} (hn : w560912.w880964 n n') (hz : w478944 n n' z)
    {y : OnePoint K → w559729 M} (ha : y a = n) (hb : y b = n') (hc : y c = z) :
    v090231 p {a, b, c} y = w628217.w220534 _ z := by
  let w₀ : OnePoint K → w559729 M := fun v => if v = c then z else 0
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  let β : OnePoint K → ℝ≥0 := fun v => if v = b then 1 else 0
  let w₁ : OnePoint K → w559729 M := fun v => w₀ v ⊞₂ α v • n
  let w₂ : OnePoint K → w559729 M := fun v => w₁ v ⊞₂ β v • n'
  have p₀ : ∀ v, w478944 n n' (w₀ v) := fun v => by
    by_cases h : v = c <;> simp [w₀, h, hz, w858241]
  have p₁ : ∀ v, w478944 n n' (w₁ v) := fun v => (p₀ v).box hn ((w216329 hn).smul _)
  have H₀ : w628217.w421156 {a, b, c} w₀ (w628217.w220534 (w143928.v254319 K p) z) := by
    refine ⟨w748948 z, fun ξ hξ => ?_, ?_⟩
    · simpa [w628217.w943908, hab, hac, hbc, w₀, w628217.w831344] using w145365 p hbc 0 z hξ
    · rw [w628217.w915378, ← w206583, w628217.w528445]
      simp [w₀, hab, hac, hbc, w206583]
  have e₀ := w618258 (w518792 p _ w₀) H₀ fun _ _ => rfl
  refine (w618258 (w518792 p _ y) (w518792 p _ w₂) fun v w573381 => ?_).trans
    (w628217.w028829 _ _ fun s => ?_)
  · simp at w573381
    rcases w573381 with rfl | rfl | rfl <;>
      simp [w₂, w₁, w₀, α, β, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · rw [w865830, w628217.w714518, w406516 p _ w₁ s hn.symm
      (fun v _ => (hn.symm.w584887 _).mpr (p₁ v).symm) β,
      w406516 p _ w₀ s hn (fun v _ => (hn.w584887 _).mpr (p₀ v)) α,
      ← w865830, e₀, w628217.w714518]
    simpa [α, β, hab, hac, hbc] using hz.v193183 hn

theorem w805144 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {y : OnePoint K → w559729 M} (hn : w560912.w880964 (y a) (y b))
    (hz : w560912.w746031 (y a) (y b) (y c)) (s : OnePoint K) :
    w926984 p {a, b, c} y s = y c := by
  rw [← w865830, w776519 (p := p) hab hac hbc hn ((hn.w584887 _).mp hz) rfl rfl rfl, w628217.w714518]

theorem w759759 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y z : w559729 M) : ∃ l : OnePoint K → w559729 M, l a = x ∧ l b = y ∧ l c = z ∧
      ∀ ξ : w250134 p M,
        w628217.w943908 {a, b, c} l ξ = w628217.v748064 a x ξ + w628217.v748064 b y ξ + w628217.v748064 c z ξ - ξ.v201174 := by
  refine ⟨fun v => if v = a then x else if v = b then y else z, by simp, by simp [hab.symm],
    by simp [hac.symm, hbc.symm], fun ξ => ?_⟩
  simp [w628217.w943908, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]

theorem w584052 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : w559729 M}
    (hn : w560912.w880964 n n') (hz : w478944 n n' z) {ξ : w250134 p M} (hξ : ξ.w106031) :
    w628217.v748064 a n ξ + w628217.v748064 b n' ξ + w628217.v748064 c z ξ - ξ.v201174 ≤ w530770 ξ (w628217.w220534 _ z) := by
  classical
  obtain ⟨l, ha, hb, hc, hl⟩ := w759759 (p := p) hab hac hbc n n' z
  have h := (w518792 p {a, b, c} l).le ξ hξ
  rwa [hl, w776519 hab hac hbc hn hz ha hb hc] at h

theorem w703068 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : w559729 M)
    {ξ : w250134 p M} (hξ : ξ.w106031) :
    w628217.v748064 a x ξ + w628217.v748064 b y ξ + w628217.v748064 c z ξ - ξ.v201174 + (w530770 x u + w530770 y u + w530770 z u) ≤
      w628217.v748064 a x (ξ ⊞₂ w628217.w220534 _ u) + w628217.v748064 b y (ξ ⊞₂ w628217.w220534 _ u) +
        w628217.v748064 c z (ξ ⊞₂ w628217.w220534 _ u) - w628217.v201174 (ξ ⊞₂ w628217.w220534 _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := w759759 (p := p) hab hac hbc x y z
  have h := w628217.w661804 {a, b, c} l hξ (w748948 (p := p) u)
  simp only [hl, w628217.w075439] at h
  linarith [show (w628217.w220534 (w143928.v254319 K p) u).v201174 = 0 by simp [w628217.v201174, w628217.w060490]]

theorem w960243 {a b : OnePoint K} (hab : a ≠ b) {n n' : w559729 M} (hn : w560912.w880964 n n')
    {ξ : w250134 p M} (hξ : ξ.w106031) : w628217.v748064 a n ξ + w628217.v748064 b n' ξ ≤ ξ.v201174 := by
  have h := (w145365 p hab n n' hξ).trans (w628217.w024730 _ _ a)
  rw [w628217.w714518, show n ⊞₂ n' = 0 from hn, w087532] at h
  linarith

theorem w020236 (s : OnePoint K) (z : w559729 M) (ξ : w250134 p M) :
    2 * w628217.v748064 s z ξ ≤ w225675 z ^ 2 + w225675 ξ ^ 2 := by
  have h := w364040 z (ξ.v892529 s)
  rw [w628217.w528274] at h
  linarith [w628217.w863831 (ξ := ξ) (s := s) (z := z)]

theorem w070706 {s : OnePoint K} {z : w559729 M} {ξ : w250134 p M}
    (h : w225675 z ^ 2 + w225675 ξ ^ 2 ≤ 2 * w628217.v748064 s z ξ) : ξ.v892529 s = z :=
  (w620398 (by rw [w628217.w528274]; linarith [w628217.w863831 (ξ := ξ) (s := s) (z := z)])).symm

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
  have hy : w225675 η = w225675 y := by rw [← w628217.w528274 (s := c), w070706 h.full]
  have h₁ := w584052 h.w085426 h.ac h.w910061 h.w224517 (hz.smul ε) h.fin
  have h₂ := w628217.w887848 (ξ := η) (s := c) (z := y) (z' := ε • z)
  have h₃ := v758105 y (ε • z)
  have hf := h.full
  rw [w628217.w591086, ← one_smul ℝ≥0 η, w335579, one_smul] at h₁
  rw [← one_smul ℝ≥0 y, w335579, one_smul, w889675] at h₃
  rw [hy] at h₂ hf
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ε from hε)
  nlinarith [sq_nonneg (w225675 y - dist y (ε • z)), h.dg]

theorem w528445 (h : Frame η a b c n n' y) (hz : w478944 n n' z) : w530770 η (w628217.w220534 _ z) = w530770 y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he => ?_)
  · simpa [w628217.w714518, w070706 h.full] using
      w628217.w024730 (ξ := η) (η := w628217.w220534 (w143928.v254319 K p) z) (s := c)
  · have hq : 0 < w225675 z ^ 2 + 1 := by positivity
    have h₁ : w530770 y z ≤ w530770 η (w628217.w220534 _ z) + e / (w225675 z ^ 2 + 1) * w225675 z ^ 2 / 2 :=
      h.w189383 hz (ε := ⟨_, (div_pos      he hq).le⟩) (NNReal.coe_pos.1 (div_pos he hq))
    have h₂ : e / (w225675 z ^ 2 + 1) * w225675 z ^ 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀  hq]
      nlinarith
    linarith

theorem w821795 (h : Frame η a b c n n' y) (hz : w478944 n n' z) :
    w628217.v748064 a z η = w628217.v748064 a n η + w530770 y (z ⊞₂ n') := by
  have hip := h.w528445 (hz.box h.w224517 (w216329 h.w224517.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ w145365 p h.w085426 z n' h.fin, h.dg]
  · have h₁ := w628217.w935685 (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [w661912 n, hz.symm.v193183 h.w224517.symm, w044525, hip] at h₁
    linarith

end Frame

end w357961.w080701.w564828
