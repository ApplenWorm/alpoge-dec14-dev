module

public import P.M35418
public import P.M25398
public import P.M35644
import P.M99356
import P.M25014

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

section w151367
open w357961.w080701 w903466
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem w229568 (hM : M.v296260 = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N')
    (h3 : 3 ≤ N'.card) (a r q : OnePoint K → w559729 M)
    (h0 : ∀ v, (a v).v463997 = 0 ∧ (r v).v463997 = 0 ∧ (q v).v463997 = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (w903466.w225675 (w926984 p N' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • w926984 p N' q v) * w903466.w225675 (w926984 p N' q s) +
        ∑ t ∈ N', w903466.w530770 (q t) (r v)) -
      w903466.w225675 (w926984 p N' q s) * (∑ t ∈ N', w903466.w225675 (q t) - w903466.w225675 (w926984 p N' q s)) ≤
    w903466.w530770 (w926984 p N (fun v => a v ⊞₂ r v) s) (w926984 p N' q s) := by
  have hg := w518792 p N' q
  have w218222 : ξ ≠ 0 := by
    rintro rfl
    rw [NNReal.coe_zero] at hξ
    linarith [show (3 : ℝ) ≤ N'.card by exact_mod_cast h3]
  have node : ∀ v ∈ N, w225675 (v090231 p N' q) ^ 2 / ξ -
      dist (a v) (ξ⁻¹ • w926984 p N' q v) * w225675 (v090231 p N' q) + ∑ t ∈ N', w530770 (q t) (r v) ≤
      w904492.w628217.v748064 v (a v ⊞₂ r v) (v090231 p N' q) := by
    intro v w573381
    have c1 := w054824 p N' q (by omega) (Finset.disjoint_left.1 hd w573381) ξ hξ w218222 (v090231 p N' q)
    have w905775 := hg.le (w904492.w628217.w220534 _ (r v)) (by simp [w904492.w628217.w106031, w904492.w628217.w060490])
    rw [w206583] at c1
    rw [w904492.w628217.w915378] at w905775
    rw [dist_comm (a v)]
    linarith [w904492.w628217.w887848 (v090231 p N' q) v (ξ⁻¹ • w926984 p N' q v) (a v),
      w904492.w628217.w935685 (v090231 p N' q) v (a v) (r v)]
  have e := hg.eq
  rw [w904492.w628217.w943908] at e
  have dg : ∑ t ∈ N', w904492.w628217.v748064 t (q t) (v090231 p N' q) ≤ ∑ t ∈ N', w225675 (q t) * w225675 (v090231 p N' q) :=
    Finset.sum_le_sum fun t _ => (w904492.w628217.w863831 _ t _).trans
      ((le_abs_self _).trans (by simpa [w904492.w628217.w528274] using w248048 (q t) (w904492.w628217.v892529 _ t)))
  have deg := (w518792 p N fun v => a v ⊞₂ r v).le _ hg.fin
  have fib := w904492.w628217.w024730 (v090231 p N' q) (v090231 p N fun v => a v ⊞₂ r v) s
  rw [w904492.w628217.w943908] at deg
  rw [w865830, w865830] at fib
  rw [← Finset.sum_mul] at dg
  rw [← w722065 p N' q s]
  nlinarith [Finset.sum_le_sum node, w044525 (w926984 p N (fun v => a v ⊞₂ r v) s) (w926984 p N' q s)]
open Classical in
theorem w584052 (hM : M.v296260 = 1) (s t u : OnePoint K) (hst : s ≠ t) (w905690 : s ≠ u)
    (htu : t ≠ u) (z : OnePoint K → w559729 M) : w903466.w225675 (w926984 p {s, t, u} z s) ^ 2 ≤
      w903466.w530770 (z s) (w926984 p {s, t, u} z s) + w903466.w530770 (z t ⊞₂ z u) (w926984 p {s, t, u} z s) := by
  have H := w518792 p {s, t, u} z
  have e := H.eq
  have h3 := w904492.w628217.w024730 (v090231 p {s, t, u} z) (w904492.w628217.w220534 _ (z t ⊞₂ z u)) s
  rw [w904492.w628217.w943908, Finset.sum_insert (by simp [hst, w905690]), Finset.sum_pair htu] at e
  rw [w904492.w628217.w714518, w865830] at h3
  rw [← w722065 p {s, t, u} z s, ← e]
  linarith [w145365 p htu (z t) (z u) H.fin, w044525 (z t ⊞₂ z u) (w926984 p {s, t, u} z s),
    w865830 p {s, t, u} z s ▸ w904492.w628217.w863831 (v090231 p {s, t, u} z) s (z s)]
open Classical in
noncomputable def w881442 (x y z : w559729 M) : w559729 M :=
  w926984 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem w128639 (x y z : w559729 M) : w903466.w225675 (w881442 p x y z) = w903466.w225675 (w881442 p y x z) := by
  exact w065490.w378958 (by simp) (by simp) (by simp) _
theorem w028329 (x y z : w559729 M) : w903466.w225675 (w881442 p x y z) = w903466.w225675 (w881442 p x z y) := by
  exact w065490.w515986 (by simp) (by simp) (by simp) _
end w151367

open w357961.w080701 w903466 in
theorem w832196 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    {M : w322504.{0} K} (hM : M.v296260 = 1) (z : Fin 4 → Fin 4 → w559729 M) (hz : ∀ i j, z i j = z j i) :
    w903466.w225675 (w881442 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + w903466.w225675 (w881442 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      w903466.w225675 (w881442 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 +
      w903466.w225675 (w881442 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (w903466.w225675 (z 0 1 ⊞₂ z 2 3) ^ 2 + w903466.w225675 (z 0 2 ⊞₂ z 1 3) ^ 2 +
        w903466.w225675 (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (w903466.w225675 (z 0 1) ^ 2 + w903466.w225675 (z 0 2) ^ 2 + w903466.w225675 (z 0 3) ^ 2 +
        w903466.w225675 (z 1 2) ^ 2 + w903466.w225675 (z 1 3) ^ 2 + w903466.w225675 (z 2 3) ^ 2) ≤
    w903466.w225675 (w881442 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  letI := ZMod.algebra K 2
  classical
  have key := w065490.w810759 (K := K) (M := M) (w881442 2) (fun x y u =>
    ⟨_, by simp, by simp, by simp, rfl⟩) fun j b =>
      if j = OnePoint.infty then (if b = 0 then z 0 3 else z 1 2)
      else if j = ((0 : ZMod 2) : OnePoint (ZMod 2)) then (if b = 0 then z 0 1 else z 2 3)
      else (if b = 0 then z 0 2 else z 1 3)
  have s2 : ∀ g : ZMod 2 → ℝ, ∑ b, g b = g 0 + g 1 := fun g => Fin.sum_univ_two g
  simp only [w065490.w342111, s2, zero_add, add_zero,
    show (1 : ZMod 2) + 1 = 0 by decide] at key
  simp [show (1 : ZMod 2) ≠ 0 by decide] at key
  rw [w028329 2 (z 0 1) (z 1 3), w128639 2 (z 2 3) (z 1 3),
    w028329 2 (z 1 3) (z 2 3), w128639 2 (z 1 3) (z 0 3),
    w128639 2 (z 2 3) (z 0 2), w028329 2 (z 0 2) (z 2 3)] at key
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2]
  linarith
end w357961.w075803
