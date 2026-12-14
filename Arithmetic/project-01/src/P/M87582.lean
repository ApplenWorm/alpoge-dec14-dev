import P.M97374

set_option autoImplicit false
noncomputable section
namespace w872523.P.w196983
open w630365 CategoryTheory MonObj Matrix Multiplicative

variable {K : w186652} {A : w864268 K} {g : ℕ}

def pre (Φ : w196953 A g) (n : ℕ+) (H : Subgroup (w207321 A)) : AddSubgroup (w810138.w613553 g → ZMod n) where
  carrier := {p | Φ.t n (ofAdd p) ∈ H}
  zero_mem' := by
    show Φ.t n (ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]; exact H.one_mem
  add_mem' {a b} ha hb := by
    show Φ.t n (ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    show Φ.t n (ofAdd (-a)) ∈ H
    rw [ofAdd_neg, map_inv]; exact H.inv_mem ha

theorem w006465 (Φ : w196953 A g) (n : ℕ+) (H : Subgroup (w207321 A)) (h : ∀ P ∈ H, ∀ s, v089970 s P ∈ H) :
    Stab Φ.L n (pre Φ n H) := fun s p hp => by
  show Φ.t n (ofAdd (w293067 n (Φ.L.ρ s) *ᵥ p)) ∈ H
  rw [← Φ.law]; exact h _ hp s

theorem v749107 (Φ : w196953 A g) (n : ℕ+) (P : w207321 A) (hP : P ^ (n : ℕ) = 1) : ∃ p, Φ.t n (ofAdd p) = P := by
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 (((Φ.w560527 n).2 P).2 hP)
  exact ⟨toAdd x, by rw [ofAdd_toAdd]; exact hx⟩

theorem tor (Φ : w196953 A g) (n : ℕ+) (p : w810138.w613553 g → ZMod n) : Φ.t n (ofAdd p) ^ (n : ℕ) = 1 :=
  ((Φ.w560527 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)

theorem _root_.w872523.P.v412161 : w872523.w790012 := by
  intro K _ A _ g Φ X hD hS hP n hn H hH
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hst := w006465 Φ m H (fun P h s => (hH P h).2 s)
  obtain ⟨w314287, -, -, w595136, w055680, -⟩ := hS 1 ⊥ (fun s p hp => by
    rw [AddSubgroup.mem_bot] at hp ⊢; rw [hp, Matrix.mulVec_zero])
  have hX : 1 ≤ X := le_trans w595136 w055680
  by_cases hpr : (m : ℕ).Prime ∧ X < m
  · obtain ⟨u, hu, h1, h2⟩ := hP m (pre Φ m H) hst hpr.1 hpr.2
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨1, f, one_pos, hX, ?_, ?_, fun _ _ P w550723 => ?_⟩
    · intro P w773064
      obtain ⟨p, rfl⟩ := v749107 Φ m P w773064
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P w550723
      obtain ⟨p, rfl⟩ := v749107 Φ m P (hH P w550723).1
      refine ⟨Φ.t m (ofAdd p), tor Φ m p, ?_⟩
      rw [pow_one]
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p w550723))
    · obtain ⟨p, rfl⟩ := v749107 Φ m P (hH P w550723).1
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p w550723))
  · obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := hS m (pre Φ m H) hst
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨N, f, hN, hNX, ?_, ?_, fun w860464 h2' => absurd ⟨w860464, h2'⟩ hpr⟩
    · intro P w773064
      obtain ⟨p, rfl⟩ := v749107 Φ m P w773064
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P w550723
      obtain ⟨p, rfl⟩ := v749107 Φ m P (hH P w550723).1
      obtain ⟨q, hq⟩ := h2 p w550723
      refine ⟨Φ.t m (ofAdd q), tor Φ m q, ?_⟩
      rw [← map_pow (Φ.t m), ← ofAdd_nsmul, ← hq]
      exact hf m q

end w872523.P.w196983
