module
public import P.M41338

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701
open v747052
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w767419 (c : K) (f : M.tov747052.w775052) : v825352 (c • f) ≤ v825352 f := v747052.Sub.w245241 c f ⊤
theorem w960338 : v825352 (0 : M.tov747052.w775052) = ⊥ := w305339.2 rfl

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.tov747052.w775052) : Stab f ⊤ := le_top
theorem v906890 (f : M.tov747052.w775052) : Stab f ⊥ := (v747052.Sub.w257148 f).le

theorem v925866 {u : M.tov747052.w775052ˣ} (h : Stab u.1 S) : S.v945542 u.1 = S :=
  w322504.w481802 h (w221558 u S).ge

theorem v308409 {u : M.tov747052.w775052ˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S :=
  ((congrArg (fun T => T.v945542 (u⁻¹).1) (v925866 h)).symm.trans (v747052.Sub.w508141 u S)).le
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
  G.w068013 fun a => G.w061948 fun b => h a b

theorem w181992 (φ : ℤ → K) (f : M.tov747052.w775052) (a b : ℤ) :
    G.π a * (G.v688623 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.w459284, smul_mul_assoc, smul_mul_assoc]

theorem w045089 (φ : ℤ → K) (f : M.tov747052.w775052) (a b : ℤ) :
    G.π a * (f * G.v688623 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [← mul_assoc, mul_assoc _ (G.v688623 φ), G.w984951, mul_smul_comm]

theorem w026292 (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm =>
    (h m hm).elim (fun h => by rw [h, zero_mul]) fun h => by rw [mul_assoc, h, mul_zero]
  rw [← sub_eq_zero]
  refine w521557 G.w912097 ((Filter.eventually_ge_atTop s).mono fun t ht => ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [Finset.sum_subset ht fun m _ hm => zero m hm, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact this ▸ (w322504.w606456 _ _).1.trans (w322504.w606456 _ _).2

theorem w133563 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := G.w068013 fun a => by
  rw [← mul_assoc, ← mul_assoc, G.w425475]
  split_ifs with ha
  · subst ha
    refine G.w061948 fun c => ?_
    by_cases hc : c = b
    · rw [hc, mul_assoc _ (G.π b), G.idem]
    · rw [mul_assoc _ (G.π b), G.w775305 b c (Ne.symm hc), mul_zero, h (σ b) c fun e => hc (hσ e).symm]
  · rw [zero_mul]
    exact h a b ha

def v382616 (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, v825352 (G.π l)
theorem w269472 (i : ℤ) : G.v494659 i = G.v382616 (Set.Ici i) := rfl
theorem w094789 (i : ℤ) : G.v269580 i = G.v382616 (Set.Iio i) := rfl
theorem w262908 (f : M.tov747052.w775052) (s : Set ℤ) : (G.v382616 s).v945542 f = ⨆ l ∈ s, v825352 (f * G.π l) := by
  rw [v382616, ← G.w983829, G.w554909]

theorem w537744 {s : Set ℤ} {l : ℤ} (h : l ∈ s) : v825352 (G.π l) ≤ G.v382616 s := le_iSup₂_of_le l h le_rfl
theorem w877759 {s : Set ℤ} : v825352 f ≤ G.v382616 s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · rw [← w305339, w613999, ← le_bot_iff]
    refine (v747052.Sub.w316784 _ h).trans ?_
    rw [G.w262908]
    exact iSup₂_le fun l hl => le_of_eq (by rw [G.w775305 a l (ne_of_mem_of_not_mem hl ha).symm, w960338])
  · rw [v382616, ← G.w983829, w210015 (G.w020030 s)]
    refine G.w068013 fun a => ?_
    rw [← mul_assoc, v780494, w459284]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem ha, zero_smul, zero_mul, h a ha]

theorem w413708 {s t : Set ℤ} :
    (G.v382616 s).v945542 f ≤ G.v382616 t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  rw [G.w262908, iSup₂_le_iff]
  simp only [G.w877759, ← mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem w701560 {i j : ℤ} :
    (G.v494659 i).v945542 f ≤ G.v494659 j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  rw [G.w269472 i, G.w269472 j, w413708]
  simp only [Set.mem_Ici, not_le, ge_iff_le]

theorem w062545 {i j : ℤ} :
    (G.v269580 i).v945542 f ≤ G.v269580 j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  rw [G.w094789 i, G.w094789 j, w413708]
  simp only [Set.mem_Iio, not_lt, ge_iff_le]

theorem w808570 (φ : ℤ → K) (s : Set ℤ) : Stab (G.v688623 φ) (G.v382616 s) := by
  refine G.w522434 (fun i => ?_) φ
  rw [Stab, G.w262908]
  refine iSup₂_le fun l hl => ?_
  rw [G.w425475]
  split_ifs with h
  · exact G.w537744 (by rwa [h])
  · rw [w960338]
    exact bot_le

def w055914 (g : M.tov747052.w775052) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem w334446 : G.w055914 g ↔ ∀ i, (G.v494659 i).v945542 (g - 1) ≤ G.v494659 (i + 1) := by
  simp only [w055914, w701560, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem w055914.w006465 (h : G.w055914 g) (i : ℤ) : Stab g (G.v494659 i) :=
  G.w701560.2 fun a ha b hb => by rw [h a b (by omega), G.w775305 a b (by omega)]

theorem w055914.mul (hf : G.w055914 f) (hg : G.w055914 g) : G.w055914 (f * g) := by
  intro a b hab
  have key : G.π a * (f * g) * G.π b = ∑ m ∈ Finset.Icc b a, G.π a * f * G.π m * (g * G.π b) := by
    rw [← mul_assoc, mul_assoc _ g]
    refine G.w026292 _ fun m hm => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm
    · exact .inr (by rw [← mul_assoc, hg m b (by omega), G.w775305 m b (by omega)])
    · exact .inl (by rw [hf a m (by omega), G.w775305 a m (by omega)])
  rw [key]
  rcases hab.lt_or_eq with hab | rfl
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, G.w775305 a b hab.ne]
  · rw [Finset.Icc_self, Finset.sum_singleton, hf a a le_rfl, G.idem, ← mul_assoc, hg a a le_rfl, G.idem]

theorem w055914.v157865 (h : G.w055914 g) (h' : ∀ i, Stab g (G.v269580 i)) : g = 1 := G.w887587 fun a b => by
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.w062545.1 (h' a) a le_rfl b hab, G.w775305 a b hab.ne']
end w067741
end w357961.w080701
