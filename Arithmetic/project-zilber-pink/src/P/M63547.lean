import Mathlib
import P.M34023
import P.M17997

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.B

open Filter Topology MvPolynomial
open w211692.Z (w964983 w091487)

noncomputable section

abbrev w529675 (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def w249891 {n : ℕ} (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im) (i : Fin n) : Fin 4 → w964983 :=
  ![w739481 (z i) (w588651 i), w073342 (z i) (w588651 i), w564532 (z i) (w588651 i), w688199 (z i) (w588651 i)]

def w616670 [IsDomain w964983] {n : ℕ} (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im)
    (w991681 : Fin n → Fin 4 → ℂ) : w529675 n → FractionRing w964983 :=
  Sum.elim (fun p => algebraMap w964983 _ (w249891 z w588651 p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (w991681 p.1 p.2)) fun _ => algebraMap w964983 _ w301067)

def w682809 {n : ℕ} (q : Option (Fin n)) : w529675 n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def w850402 {n : ℕ} (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im) (q : Option (Fin n)) : w964983 :=
  q.elim w301067 fun b => w739481 (z b) (w588651 b)

theorem w378967 [IsDomain w964983] {n : ℕ} (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im)
    (w991681 : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    w616670 z w588651 w991681 (w682809 q) = algebraMap w964983 _ (w850402 z w588651 q) := by cases q <;> rfl

theorem w386585 {n : ℕ} (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im) (s : w091487)
    (q : Option (Fin n)) : w934739 s (w850402 z w588651 q) = w700302 z q s := by cases q <;> rfl

theorem w175980 (s : w091487) (c : ℂ) : w934739 s (algebraMap ℂ w964983 c) = c := rfl

theorem w980749 [IsDomain w964983] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing w964983)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing w964983) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain w964983] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem w492916 (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im) (w991681 : Fin n → Fin 4 → ℂ)
    (w109557 : Derivation ℂ (FractionRing w964983) (FractionRing w964983))
    (hD0 : ∀ f : w964983, ∃ g : w964983, (g : w091487 → ℂ) = w211692.Z.v409239 f ∧
      w109557 (algebraMap w964983 (FractionRing w964983) f) = algebraMap w964983 (FractionRing w964983) g)
    {E : IntermediateField k (FractionRing w964983)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : w529675 n → E)
    (hy1 : ∀ j, (y' j : FractionRing w964983) = w616670 z w588651 w991681 j)
    (w239942 : ∀ j, (l' j : FractionRing w964983) = w109557 (w616670 z w588651 w991681 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : w091487) (i : Fin n) :
    w069822 D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine w980749 φ ?_
    push_cast [hy1]
    exact w749747 (z i) (w588651 i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing w964983) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing w964983) by
        push_cast [w239942, hy1]; exact (w630181 w109557 hD0 (z i) (w588651 i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing w964983) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing w964983) by
        push_cast [w239942, hy1]; exact (w630181 w109557 hD0 (z i) (w588651 i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing w964983) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing w964983) by
        push_cast [w239942, hy1]; exact (w630181 w109557 hD0 (z i) (w588651 i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem w436668 (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im) (w991681 : Fin n → Fin 4 → ℂ)
    (w109557 : Derivation ℂ (FractionRing w964983) (FractionRing w964983))
    (w441061 : ∀ u : FractionRing w964983, w109557 u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing w964983) c = u)
    {E : IntermediateField k (FractionRing w964983)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : w529675 n → E)
    (w239942 : ∀ j, (l' j : FractionRing w964983) = w109557 (w616670 z w588651 w991681 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : w091487 → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, w239942]
  show w109557 (algebraMap w964983 (FractionRing w964983) (w739481 (z i) (w588651 i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := w441061 _ h
    rw [IsScalarTower.algebraMap_apply ℂ w964983 (FractionRing w964983)] at hd
    have h2 := IsFractionRing.injective w964983 (FractionRing w964983) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (w934739 s) h2
    rw [w175980, w483558] at h3
    rw [eq_div_iff hκ, h3]
    simp only [w563421]
    ring
  · rintro ⟨c, hc⟩
    have e : w739481 (z i) (w588651 i) = algebraMap ℂ w964983 (2 * Real.pi * Complex.I * c / 12) := w644857 fun s => by
      rw [w175980, w483558]
      simp only [w563421, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, w109557.map_algebraMap]

theorem w282048 (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im) (w991681 : Fin n → Fin 4 → ℂ)
    (w109557 : Derivation ℂ (FractionRing w964983) (FractionRing w964983))
    {E : IntermediateField k (FractionRing w964983)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : w529675 n → E)
    (w239942 : ∀ j, (l' j : FractionRing w964983) = w109557 (w616670 z w588651 w991681 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [w239942, ZeroMemClass.coe_zero]
    exact w109557.map_algebraMap _)
  rw [this, map_zero]

theorem w258146 (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im) (w991681 : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing w964983)} (φ : E →ₐ[k] ℂ) (y' : w529675 n → E)
    (hy1 : ∀ j, (y' j : FractionRing w964983) = w616670 z w588651 w991681 j) (s0 : w091487) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, w991681 i 2 * w700302 z o s + w991681 i 3 ≠ 0 ∧
      w563421 (z i) s * (w991681 i 2 * w700302 z o s + w991681 i 3) = w991681 i 0 * w700302 z o s + w991681 i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (w682809 o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (w682809 o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (w682809 o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : w739481 (z i) (w588651 i) * (algebraMap ℂ w964983 (w991681 i 2) * w850402 z w588651 o + algebraMap ℂ w964983 (w991681 i 3)) =
      algebraMap ℂ w964983 (w991681 i 0) * w850402 z w588651 o + algebraMap ℂ w964983 (w991681 i 1) := w644857 fun s => by
    simp only [map_mul, map_add, w175980, w386585, w483558]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine w980749 φ ?_
    push_cast [hy1]
    rw [w378967]
    show algebraMap ℂ (FractionRing w964983) (w991681 i 2) * _ + algebraMap ℂ (FractionRing w964983) (w991681 i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ w964983 (FractionRing w964983) (w991681 i 2),
      IsScalarTower.algebraMap_apply ℂ w964983 (FractionRing w964983) (w991681 i 3), ← map_mul, ← map_add]
    refine w677782 s0 ?_
    simp only [map_mul, map_add, w175980, w386585]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (w682809 o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing w964983) =
      ((y' (.inr (.inl (i, 0))) * y' (w682809 o) + y' (.inr (.inl (i, 1))) : E) : FractionRing w964983) by
        push_cast [hy1]
        rw [w378967]
        have h := congrArg (algebraMap w964983 (FractionRing w964983)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ w964983 (FractionRing w964983)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem w455322 (z : Fin n → w964983) (w588651 : ∀ i s, 0 < ((z i : w091487 → ℂ) s).im) (w991681 : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => w211692.w478872 ((z i : w091487 → ℂ) s)) ∈ w964983)
    {E : IntermediateField k (FractionRing w964983)} (φ : E →ₐ[k] ℂ) (y' : w529675 n → E)
    (hy1 : ∀ j, (y' j : FractionRing w964983) = w616670 z w588651 w991681 j) (s0 : w091487) (G : MvPolynomial (Fin n) k) :
    aeval (w211692.w178212 (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => w211692.w478872 ((z i : w091487 → ℂ) s)) G = 0 := by
  let w547835 : Fin n → w964983 := fun i => ⟨_, hj i⟩
  let w274113 : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : w211692.w178212 (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (w274113 i) := by
    funext i; simp only [w211692.w178212, w274113, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (w274113 i)) = fun i => IsScalarTower.toAlgHom k w964983 (FractionRing w964983) (w547835 i) := by
    funext i
    show ((w274113 i : E) : FractionRing w964983) = algebraMap w964983 (FractionRing w964983) (w547835 i)
    simp only [w274113]
    push_cast [hy1]
    exact w943003 (z i) (w588651 i) s0 (w547835 i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective w964983 (FractionRing w964983))]
  exact ⟨fun h s => by
      have := congrArg ((w934739 s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => w644857 fun s => by
      have := comp_aeval_apply w547835 ((w934739 s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end w510821.B
