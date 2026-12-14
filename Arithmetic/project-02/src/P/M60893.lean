import P.M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {R : Type} [CommRing R] {k : ℕ}

structure w574819 (n : Fin k → ℕ) (b : Fin k → R⸨X⸩) : Prop where
  monic : ∀ a, w371391 (n a) (b a)
  inj : ∀ a a', n a ≡ n a' [MOD k] → a = a'

variable {φ f : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩} {q : Fin k → R[X]} {m : ℤ}

private theorem w917827 (φ : R⸨X⸩) (b : Fin k → R⸨X⸩) (q : Fin k → R[X]) (e : ℕ) :
    ∃ N, e < N ∧ ∑ a, aeval φ (q a) * b a =
      ∑ p ∈ Finset.univ ×ˢ Finset.range N, (q p.1).coeff p.2 • (φ ^ p.2 * b p.1) := by
  refine ⟨(Finset.univ.sup fun a => (q a).natDegree) + e + 1, by omega, ?_⟩
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.le_sup (f := fun a => (q a).natDegree) ha
  rw [w159441 φ (n := (Finset.univ.sup fun a => (q a).natDegree) + e + 1) (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => w442611 _ _ _

private theorem w574819.v109856 (hb : w574819 n b) :
    Function.Injective fun p : Fin k × ℕ => p.2 * k + n p.1 := by
  rintro ⟨a, e⟩ ⟨a', e'⟩ h
  simp only at h
  obtain rfl : a = a' := hb.inj a a' (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod_of_lt, Nat.mul_add_mod'] using this)
  rw [Nat.eq_of_mul_eq_mul_right a.pos (Nat.add_right_cancel h)]

theorem w574819.v821012 (hb : w574819 n b) (hφ : w371391 k φ) (h : w523920 m (∑ a, aeval φ (q a) * b a))
    {a : Fin k} {e : ℕ} (hm : m < (e * k + n a : ℕ)) : (q a).coeff e = 0 := by
  obtain ⟨N, hN, h'⟩ := w917827 φ b q e
  rw [h'] at h
  exact w469140 hb.v109856.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) h (a, e)
    (by simpa using hN) hm

theorem w574819.v976259 (hb : w574819 n b) (hφ : w371391 k φ) {a : Fin k} {e : ℕ}
    (h : w523920 (e * k + n a : ℕ) (∑ a, aeval φ (q a) * b a)) :
    (∑ a, aeval φ (q a) * b a).coeff (-(e * k + n a : ℕ)) = (q a).coeff e := by
  obtain ⟨N, hN, h'⟩ := w917827 φ b q e
  rw [h']
  exact w120104 hb.v109856.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) (i := (a, e))
    (by simpa using hN) fun p _ hp => hb.v821012 hφ h (Int.ofNat_lt.2 hp)

theorem w574819.v500185 (hb : w574819 n b) (hφ : w371391 k φ) (h : ∑ a, aeval φ (q a) * b a = 0) : q = 0 := by
  ext a e
  exact hb.v821012 (m := -1) hφ (h ▸ w523920.v665726) (by omega)

private theorem w433679 {a a' : Fin k} (h : a * (k + 1) ≡ a' * (k + 1) [MOD k]) : a = a' :=
  Fin.ext (by simpa only [Nat.ModEq, Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2]
    using h)

theorem w751457 (hf : w371391 (k + 1) f) : w574819 (fun j : Fin k => j * (k + 1)) fun j => f ^ (j : ℕ) :=
  ⟨fun j => hf.pow j, fun _ _ => w433679⟩

theorem w817797 {l : ℕ} (hb : ∀ a : Fin k, w371391 (l + a) (b a)) : w574819 (fun a : Fin k => l + a) b :=
  ⟨hb, fun a a' h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' l h) a.2 a'.2)⟩

def v668546 (p : v167553 k) : ℕ := p.1.1 * k + p.1.2 * (k + 1)

theorem w643323 : Function.Injective (v668546 : v167553 k → ℕ) := by
  rintro ⟨⟨i, j⟩, _⟩ ⟨⟨i', j'⟩, _⟩ h
  simp only [v668546] at h
  obtain rfl : j = j' := w433679 (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod'] using this)
  obtain rfl : i = i' := Fin.ext (Nat.eq_of_mul_eq_mul_right j.pos (Nat.add_right_cancel h))
  rfl

theorem w915372 (hφ : w371391 k φ) (hf : w371391 (k + 1) f) (p : v167553 k) :
    w371391 (v668546 p) (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) :=
  (hφ.pow _).mul (hf.pow _)

end w439130.w705092.w742786
