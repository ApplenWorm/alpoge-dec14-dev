import Mathlib
import R.M70167
import R.M25312
import R.M94883

namespace w947660

variable (k : Type*) [CommRing k] {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem w442548 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom (w153257 k (RingHom.ker f.toRingHom) J)
      ≤ w516337 k (Ideal.map f.toRingHom J) := by
  rw [Ideal.map_le_iff_le_comap, w644904]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact w359464 k (Ideal.map f.toRingHom J) (Ideal.mem_map_of_mem f.toRingHom hx)
  · intro D hD x hx
    have hD' : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom :=
      (w328530 k (RingHom.ker f.toRingHom) D).mp hD
    have hmem : f x ∈ Ideal.map f.toRingHom J := Ideal.mem_map_of_mem f.toRingHom hx
    have h2 := w441353 k (Ideal.map f.toRingHom J)
      (w718136 f hf D hD') hmem
    rw [w156759] at h2
    rw [Ideal.mem_comap]
    exact h2

theorem w178383 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (w191813 k (RingHom.ker f.toRingHom) r J)
      ≤ w307510 k r (Ideal.map f.toRingHom J) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [w167359, w280806]
      exact (w442548 k f hf _).trans (w458067 k ih)

theorem w337912 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (J : Ideal S) :
    Ideal.map f.toRingHom (w153257 k P J) ≤ w516337 k (Ideal.map f.toRingHom J) := by
  subst hP
  exact w442548 k f hf J

theorem w450423 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (w191813 k P r J)
      ≤ w307510 k r (Ideal.map f.toRingHom J) := by
  subst hP
  exact w178383 k f hf r J

end w947660
