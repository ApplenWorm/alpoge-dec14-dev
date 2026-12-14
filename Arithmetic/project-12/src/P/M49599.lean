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
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w229568 (hM : M.v296260 = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → w559729 M) (h0 : ∀ v, (a v).v463997 = 0 ∧ (r v).v463997 = 0 ∧ (q v).v463997 = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (w903466.w225675 (w926984 p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • w926984 p N' q v) * w903466.w225675 (w926984 p N' q s) +
        ∑ t ∈ N', w903466.w530770 (q t) (r v)) -
      w903466.w225675 (w926984 p N' q s) * (∑ t ∈ N', w903466.w225675 (q t) - w903466.w225675 (w926984 p N' q s)) ≤
    w903466.w530770 (w926984 p N (fun v => a v ⊞₂ r v) s) (w926984 p N' q s) := by
  have hg := w518792 p N' q
  have hh := w518792 p N fun v => a v ⊞₂ r v
  have w977972 : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have w218222 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := w904492.w628217.w024730 (v090231 p N' q) (v090231 p N fun v => a v ⊞₂ r v) s
  rw [w865830, w865830] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [w903466 X] (x y : X), w903466.w530770 x y = w903466.w530770 y x := fun x y => by
    unfold w903466.w530770; rw [dist_comm]; ring
  have self : ∀ x : w250134 p M, w903466.w530770 x x = w903466.w225675 x ^ 2 := fun x => by unfold w903466.w530770; simp
  rw [← w722065]
  have w375690 : (v090231 p N' q).v201174 ≤ w903466.w225675 (v090231 p N' q) * (∑ t ∈ N', w903466.w225675 (q t) - w903466.w225675 (v090231 p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', w904492.w628217.v748064 t (q t) (v090231 p N' q) ≤ ∑ t ∈ N', w903466.w225675 (v090231 p N' q) * w903466.w225675 (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := w904492.w628217.w887848 (v090231 p N' q) t (q t) 0
        rw [w904492.w628217.w831344] at this
        unfold w903466.w225675 at *
        linarith
    unfold w904492.w628217.w943908 at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have w573381 : ∀ v ∈ N, w903466.w225675 (v090231 p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • w926984 p N' q v) * w903466.w225675 (v090231 p N' q) +
      ∑ t ∈ N', w903466.w530770 (q t) (r v) ≤ w904492.w628217.v748064 v (a v ⊞₂ r v) (v090231 p N' q) := fun v w573381 => by
    have c₁ := w054824 p N' q (by omega) (Finset.disjoint_left.1 hd w573381) ξ hξ w218222 (v090231 p N' q)
    have c₂ := w904492.w628217.w887848 (v090231 p N' q) v (ξ⁻¹ • w926984 p N' q v) (a v)
    have c₃ := w904492.w628217.w935685 (v090231 p N' q) v (a v) (r v)
    have c₄ := hg.le (w904492.w628217.w220534 _ (r v)) (by unfold w904492.w628217.w106031; rw [w904492.w628217.w060490]; simp)
    rw [w904492.w628217.w915378] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum w573381
  unfold w904492.w628217.w943908 at h₁
  rw [comm (w926984 p N _ s)]
  linarith

open Classical in
theorem w584052 (hM : M.v296260 = 1) (s t u : OnePoint K) (hst : s ≠ t) (w905690 : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → w559729 M) : w903466.w225675 (w926984 p {s, t, u} z s) ^ 2 ≤
      w903466.w530770 (z s) (w926984 p {s, t, u} z s) + w903466.w530770 (z t ⊞₂ z u) (w926984 p {s, t, u} z s) := by
  have hh := w518792 p {s, t, u} z
  have e := hh.eq
  unfold w904492.w628217.w943908 at e
  rw [Finset.sum_insert (by simp [hst, w905690]), Finset.sum_pair htu] at e
  have h₁ := w904492.w628217.w863831 (v090231 p {s, t, u} z) s (z s)
  have h₂ := w145365 p htu (z t) (z u) hh.fin
  have h₃ := w904492.w628217.w024730 (v090231 p {s, t, u} z) (w904492.w628217.w220534 _ (z t ⊞₂ z u)) s
  rw [w904492.w628217.w714518, w865830] at h₃
  rw [w865830] at h₁
  have comm : w903466.w530770 (w926984 p {s, t, u} z s) (z t ⊞₂ z u) = w903466.w530770 (z t ⊞₂ z u) (w926984 p {s, t, u} z s) := by
    unfold w903466.w530770; rw [dist_comm]; ring
  rw [← w722065]
  linarith

open Classical in
noncomputable def w881442 (x y z : w559729 M) : w559729 M :=
  w926984 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem w128639 (x y z : w559729 M) : w903466.w225675 (w881442 p x y z) = w903466.w225675 (w881442 p y x z) :=
  w065490.w378958 (by simp) (by simp) (by simp) _
theorem w028329 (x y z : w559729 M) : w903466.w225675 (w881442 p x y z) = w903466.w225675 (w881442 p x z y) :=
  w065490.w515986 (by simp) (by simp) (by simp) _
end w151367

open w357961.w080701 w903466 in
theorem w832196 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : w322504.{0} K} (hM : M.v296260 = 1)
    (z : Fin 4 → Fin 4 → w559729 M) (hz : ∀ i j, z i j = z j i) :
    w903466.w225675 (w881442 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + w903466.w225675 (w881442 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      w903466.w225675 (w881442 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + w903466.w225675 (w881442 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (w903466.w225675 (z 0 1 ⊞₂ z 2 3) ^ 2 + w903466.w225675 (z 0 2 ⊞₂ z 1 3) ^ 2 + w903466.w225675 (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (w903466.w225675 (z 0 1) ^ 2 + w903466.w225675 (z 0 2) ^ 2 + w903466.w225675 (z 0 3) ^ 2 + w903466.w225675 (z 1 2) ^ 2 +
        w903466.w225675 (z 1 3) ^ 2 + w903466.w225675 (z 2 3) ^ 2) ≤
    w903466.w225675 (w881442 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → w559729 M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := w065490.w810759 (w881442 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [w065490.w342111, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, w028329 2 (z 0 1) (z 1 2), w028329 2 (z 0 2),
    w128639 2 (z 0 2) (z 2 3), w128639 2 (z 0 3), w028329 2 (z 1 3), w128639 2 (z 1 3)]
  linarith

end w357961.w075803
