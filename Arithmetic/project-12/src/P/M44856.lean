module
public import P.M14627

@[expose] public section

noncomputable section
namespace w439130.w966260.v052606
open MvPolynomial w548559

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem w907811 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    w808482 p g α i₀ (x + y) (b₁ + b₂) = w808482 p g α i₀ x b₁ + w808482 p g α i₀ y b₂ := by
  simp only [w808482, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem w703786 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    w808482 p g α i₀ y b = w808482 p g α i₀ x b + (y - x) := by
  simp only [w808482]
  ring

theorem w807686 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    w808482 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [w808482]

theorem w151077 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    w808482 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [w808482, Finsupp.weight_apply, Finsupp.sum_single_index, w944057, w125640]

def w140066 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (w632181 R s m) where
  carrier := {Q | w002191 p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : w632181 R s m).coeff b = 0 := by simp
    exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩
  add_mem' := by
    intro Q₁ Q₂ h₁ h₂ b
    have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
    refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
    rw [e]
    exact add_mem (h₁ b).2 (h₂ b).2
  neg_mem' := by
    intro Q h b
    have e : (-Q).coeff b = -Q.coeff b := by simp
    refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
    rw [e]
    exact neg_mem (h b).2

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem w537424 (x : ℤ) (Q : w632181 R s m) :
    Q ∈ w140066 (p := p) Φ m g α i₀ x ↔ w002191 p K Φ g α i₀ x Q :=
  Iff.rfl

theorem w783750 (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : w632181 R s m) ∈ w140066 (p := p) Φ m g α i₀ D := by
  rw [w537424]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [w807686]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem w132027 (v : Fin s × Fin m) :
    (X v : w632181 R s m) ∈ w140066 (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [w537424]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : w808482 p g α i₀ ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [w151077]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem w132236 : Monotone (w140066 (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [w537424] at hQ ⊢
  intro b
  have e := w703786 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (w808482 p g α i₀ x b).toNat ≤ (w808482 p g α i₀ y b).toNat) (hQ b).2⟩

theorem w527145 {x y : ℤ} {a b : w632181 R s m} (ha : a ∈ w140066 (p := p) Φ m g α i₀ x)
    (hb : b ∈ w140066 (p := p) Φ m g α i₀ y) : a * b ∈ w140066 (p := p) Φ m g α i₀ (x + y) := by
  rw [w537424] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (w808482 p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (w808482 p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [w907811]
    by_cases h₁ : w808482 p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : w808482 p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (w808482 p g α i₀ x c₁ + w808482 p g α i₀ y c₂).toNat =
        (w808482 p g α i₀ x c₁).toNat + (w808482 p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def w161402 : w560912 (w632181 R s m) where
  F := w140066 (p := p) Φ m g α i₀
  one := by
    simpa using w783750 (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := w527145 (p := p) Φ m g α i₀

theorem w466199 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w145357 p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨w161402 (p := p) Φ m g α i₀, w132236 (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => w783750 (p := p) Φ m g α i₀ D r hr, fun v => w132027 (p := p) Φ m g α i₀ v⟩

end w439130.w966260.v052606
