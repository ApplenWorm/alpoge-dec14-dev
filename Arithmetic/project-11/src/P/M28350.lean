import P.M59699

noncomputable section

namespace w403962.w506519

open MvPolynomial w548559

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def w549586 {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def w808482 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (w759676.w087422 p) b +
    ∑ i, (w549586 g i₀ i : ℤ) * Finsupp.weight (w759676.w272743 p i) b

def w002191 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w759676.w440855 K R s H)
    {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (Q : w759676.w049458 R s m) : Prop :=
  ∀ b, (w808482 p g α i₀ x b < 0 → Q.coeff b = 0) ∧
    Q.coeff b ∈ Φ.space (w808482 p g α i₀ x b).toNat

section w111917

variable {p} {s m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime]

private theorem w907811 (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    w808482 p g α i₀ (x + y) (b₁ + b₂) = w808482 p g α i₀ x b₁ + w808482 p g α i₀ y b₂ := by
  simp only [w808482, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem w703786 (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    w808482 p g α i₀ y b = w808482 p g α i₀ x b + (y - x) := by
  simp only [w808482]
  ring

private theorem w807686 (x : ℤ) : w808482 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [w808482]

private theorem w151077 (x : ℤ) (v : Fin s × Fin m) :
    w808482 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [w808482, Finsupp.weight_apply, Finsupp.sum_single_index, w759676.w087422,
      w759676.w272743]

end w111917

section w767491

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : w759676.w440855 K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

private theorem w107112 {D : ℕ} {r : R} (hr : r ∈ Φ.space D) :
    w002191 p K Φ g α i₀ D (C r : w759676.w049458 R s m) := by
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [w807686]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

private theorem w822411 {x y : ℤ} {P Q : w759676.w049458 R s m}
    (hP : w002191 p K Φ g α i₀ x P) (hQ : w002191 p K Φ g α i₀ y Q) :
    w002191 p K Φ g α i₀ (x + y) (P * Q) := by
  intro c
  have key : ∀ c₁ c₂, c₁ + c₂ = c →
      (w808482 p g α i₀ (x + y) c < 0 → P.coeff c₁ * Q.coeff c₂ = 0) ∧
        P.coeff c₁ * Q.coeff c₂ ∈ Φ.space (w808482 p g α i₀ (x + y) c).toNat := by
    rintro c₁ c₂ rfl
    rw [w907811]
    by_cases h₁ : w808482 p g α i₀ x c₁ < 0
    · simp [(hP c₁).1 h₁]
    by_cases h₂ : w808482 p g α i₀ y c₂ < 0
    · simp [(hQ c₂).1 h₂]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    rw [Int.toNat_add (by omega) (by omega)]
    exact Φ.mul_mem (hP c₁).2 (hQ c₂).2
  rw [coeff_mul]
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q.1 q.2 (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q.1 q.2 (by simpa using hq)).2⟩

end w767491

def w466199 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : w759676.w440855 K R s H) (m g α : ℕ) (i₀ : Fin s) :
    w560912 (w759676.w049458 R s m) where
  F x :=
    { carrier := {Q | w002191 p K Φ g α i₀ x Q}
      add_mem' := fun h₁ h₂ b =>
        ⟨fun h => by simp [(h₁ b).1 h, (h₂ b).1 h], by simpa using add_mem (h₁ b).2 (h₂ b).2⟩
      zero_mem' := fun b => by simp
      neg_mem' := fun h b => ⟨fun hb => by simp [(h b).1 hb], by simpa using neg_mem (h b).2⟩ }
  one := show w002191 p K Φ g α i₀ 0 1 by simpa using w107112 Φ g α i₀ (m := m) (D := 0) Φ.one_mem
  mul := w822411 Φ g α i₀

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : w759676.w440855 K R s H) (m g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

theorem w082560 (x : ℤ) (Q : w759676.w049458 R s m) :
    Q ∈ (w466199 p K Φ m g α i₀).F x ↔ w002191 p K Φ g α i₀ x Q :=
  Iff.rfl

theorem w213167 : Monotone (w466199 p K Φ m g α i₀).F := by
  intro x y hxy Q hQ
  rw [w082560] at hQ ⊢
  intro b
  have e := w703786 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega), Φ.mono (by omega) (hQ b).2⟩

theorem w501555 (D : ℕ) (r : R) (hr : r ∈ Φ.space D) :
    (C r : w759676.w049458 R s m) ∈ (w466199 p K Φ m g α i₀).F D :=
  w107112 Φ g α i₀ hr

theorem w982819 (v : Fin s × Fin m) :
    (X v : w759676.w049458 R s m) ∈ (w466199 p K Φ m g α i₀).F
      ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [w082560]
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have e : w808482 p g α i₀
        ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [w151077]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one_mem⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

end w403962.w506519
