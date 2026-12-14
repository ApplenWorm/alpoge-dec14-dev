module

public import P.M41338

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701
open v747052
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w767419 (c : K) (f : M.tov747052.w775052) : v825352 (c • f) ≤ v825352 f := Sub.w245241 c f ⊤

theorem w960338 : v825352 (0 : M.tov747052.w775052) = ⊥ := Sub.w661116 ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.tov747052.w775052) : Stab f ⊤ := le_top

theorem v906890 (f : M.tov747052.w775052) : Stab f ⊥ := (Sub.w257148 f).le

theorem v925866 {u : M.tov747052.w775052ˣ} (h : Stab u.1 S) : S.v945542 u.1 = S :=
  w322504.w481802 h (w221558 u S).ge

theorem v308409 {u : M.tov747052.w775052ˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.v925866]
  rw [← Sub.w135733, Units.inv_mul, Sub.w830938]
end Stab

def w852413 (S : M.Sub Unit) : Subalgebra K M.tov747052.w775052 where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.v122109 S).smul c

namespace w067741
variable (G : w067741 M) {f g : M.tov747052.w775052}

theorem w887587 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.w068013 fun a => G.w061948 (h a)

theorem w181992 (φ : ℤ → K) (f : M.tov747052.w775052) (a b : ℤ) :
    G.π a * (G.v688623 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.w459284, smul_mul_assoc, smul_mul_assoc]

theorem w045089 (φ : ℤ → K) (f : M.tov747052.w775052) (a b : ℤ) :
    G.π a * (f * G.v688623 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.w984951, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem w026292 (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.v688623 χ := G.w061948 fun m => by rw [mul_assoc, G.w984951, mul_smul_comm, hχ]
  have h₂ : G.v688623 χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.w068013 fun k => by
    simp only [← mul_assoc, G.w459284, Finset.mul_sum, mul_smul_comm, G.w425475, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.v688623 χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem w133563 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.w887587 fun a c => ?_
  rw [mul_assoc, mul_assoc, G.w425475, ← mul_assoc (G.π a) (G.π (σ b)), G.w425475]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def v382616 (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, v825352 (G.π l)

theorem w269472 (i : ℤ) : G.v494659 i = G.v382616 (Set.Ici i) := rfl

theorem w094789 (i : ℤ) : G.v269580 i = G.v382616 (Set.Iio i) := rfl

theorem w262908 (f : M.tov747052.w775052) (s : Set ℤ) : (G.v382616 s).v945542 f = ⨆ l ∈ s, v825352 (f * G.π l) := by
  simp only [v382616, w322504.w989222, w613999]

theorem w537744 {s : Set ℤ} {l : ℤ} (h : l ∈ s) : v825352 (G.π l) ≤ G.v382616 s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => v825352 (G.π l)) l h

theorem w877759 {s : Set ℤ} : v825352 f ≤ G.v382616 s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have w683382 : ∀ a, G.π a * (G.v780494 s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, v780494, G.w459284, smul_mul_assoc]
  rw [v382616, ← G.w983829, w210015 (G.w020030 s)]
  refine ⟨fun h a ha => ?_, fun h => G.w068013 fun a => ?_⟩
  · rw [← h, w683382, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [w683382, ha, h a]

theorem w413708 {s t : Set ℤ} :
    (G.v382616 s).v945542 f ≤ G.v382616 t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.w262908, iSup_le_iff, G.w877759, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem w701560 {i j : ℤ} :
    (G.v494659 i).v945542 f ≤ G.v494659 j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [w269472, w413708, Set.mem_Ici, not_le, ge_iff_le]

theorem w062545 {i j : ℤ} :
    (G.v269580 i).v945542 f ≤ G.v269580 j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [w094789, w413708, Set.mem_Iio, not_lt, ge_iff_le]

theorem w808570 (φ : ℤ → K) (s : Set ℤ) : Stab (G.v688623 φ) (G.v382616 s) :=
  G.w413708.2 fun a ha b hb => by
    rw [G.w459284, smul_mul_assoc, G.w775305 a b (by rintro rfl; exact ha hb), smul_zero]

def w055914 (g : M.tov747052.w775052) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem w334446 : G.w055914 g ↔ ∀ i, (G.v494659 i).v945542 (g - 1) ≤ G.v494659 (i + 1) := by
  simp only [w701560, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem w055914.w006465 (h : G.w055914 g) (i : ℤ) : Stab g (G.v494659 i) :=
  G.w701560.2 fun a ha b hb => by rw [h a b (by omega), G.w775305 a b (by omega)]

theorem w055914.mul (hf : G.w055914 f) (hg : G.w055914 g) : G.w055914 (f * g) := by
  refine w334446.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.w588601 _ _ _).trans (sup_le ?_ (w334446.1 hg i))
  rw [Sub.w135733]
  exact (Sub.w316784 _ (hg.w006465 i)).trans (w334446.1 hf i)

theorem w055914.v157865 (h : G.w055914 g) (h' : ∀ i, Stab g (G.v269580 i)) : g = 1 := by
  refine G.w887587 fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.w062545.1 (h' a) a le_rfl b hab, G.w775305 a b hab.ne']
end w067741
end w357961.w080701
