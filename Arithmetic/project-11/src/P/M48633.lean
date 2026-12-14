import P.M09440
import P.M14500

namespace w439130.w286904
open w357961.w560388.w846893

section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem w633747 (g : ℕ → ℤ) {u : v973332 (w158898 2 (m + 1)) → ℤ}
    (hu : ∀ v : v973332 (w158898 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (w317477 p (w158898 2 (m + 1)) K l).coeff j ∈ (w548559.w178168 K u).F (g j) := by
  rw [w711854.w181528 (dep := w158898 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert w548559.w901833 (R := K) u (w711854.v538665 l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (w711854.v538665 l j (Nat.lt_succ_of_le hj))).symm

private theorem w381594 [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : v973332 (w158898 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : v973332 (w158898 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (v : v973332 (w158898 2 (m + 1))) :
    (w548559.v089970 B' (w317477 p (w158898 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (w548559.w178168 K u).F (u v) := by
  rw [hu v]
  exact w548559.w265716.v089970 (fun c => w548559.w789809 u c) B'
    (fun l j hj => w633747 (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

private theorem w313155 [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : v973332 (w158898 2 (m + 1)) → ℤ)
    (hu : ∀ v : v973332 (w158898 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (v : v973332 (w158898 2 (m + 1))) :
    (w548559.v089970 B' (w317477 p (w158898 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (w548559.w178168 K u).F (u v) := by
  have h := w548559.w790130.v089970 (S := v129527 K (w158898 2 (m + 1))) (γ := 0) (w548559.w957124 u)
    (fun c => w548559.w789809 u c) B'
    (fun l j hj => by simpa only [zero_add] using
      w633747          (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

theorem w776384 : w380513 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : v973332 (w158898 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : v973332 (w158898 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    w275981 (w381594 B' u γ hu) a b hb
  have w974735 := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have w127870 := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [w548559.w891024 (w := fun v : v973332 (w158898 2 (m + 1)) => p ^ v.1.2),
    w548559.w891024 (w := fun v : v973332 (w158898 2 (m + 1)) => p ^ v.1.2)] at w974735
  rw [w199531, w199531] at w127870
  refine ⟨?_, ?_⟩
  · rw [w603836, w603836, w295993.wt, w295993.wt]
    omega
  · have hu (v : v973332 (w158898 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := w275981 (w313155 B' _ hu) a b hb
    rwa [w548559.w891024, w548559.w891024, Nat.cast_le] at h

end w439130.w286904
