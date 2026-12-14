module
public import P.M64671
public import P.M98421
public import P.M72659
public import P.M25131
public import P.M91008
import P.M95603
import P.M48652

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w651274
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w216057

theorem w603546 {A B C : w131897 → Prop} {a c : ℝ} (h : ∀ o, A o → B o ∨ C o) (hB : v780494 B ≤ a)
    (hC : v780494 C ≤ c) : v780494 A ≤ a + c :=
  (w883580.w612694 h).trans ((w883580.w768344.w735269 B C).trans (add_le_add hB hC))

theorem w377261 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, w025540 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [w025540], by omega⟩
  · exact ⟨-c, by simp [w025540], by simp⟩
  · exact ⟨0, by simp [w025540], by omega⟩
  · exact ⟨1, by simp [w025540], by omega⟩

theorem w440618 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def w270636 (w : w178017 L) {k : ℕ} (cN : Fin k → ℤ) (D : w904492.v999155 w.W.M k)
    (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.w152852 (D.z v)) (hk : 1 ≤ k) :
    w.w555175 k where
  tov999155 := D
  w858857 v := w025540 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [w025540, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := w377261 (L := L) (cN v) i l
    rw [hx, w440618]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

theorem w651669 (w : w178017 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    w225675 (v812354 (P : ℕ) C Z r) = w225675 (w926984 (P : ℕ) (C.map (w357961.w080701.v343061 (P : ℕ)))
      (fun s => (w.core P).v133105 (Z (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s))) (w357961.w080701.v343061 (P : ℕ) r)) := by
  rw [← ((w.core P).w870966 (v812354 (P : ℕ) C Z r) 0).2]
  unfold v812354 Core.v133105
  rw [w761758]

open Classical in
theorem w018638 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ w380278 A₀ j w501155) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ w501155) := by
  unfold w380278 at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 h).1
    exact Or.inl ⟨γ, hγ, he.symm⟩
  · obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨rfl, (Finset.mem_filter.1 hτ₂).2⟩

theorem w194247 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁)
    (w501155 : L ≃ₐ[ℚ] L) : ((none : Option (σ₀ ⊕ σ₁)), w501155) ∉ w380278 A₀ j w501155 := fun h => by
  rcases w018638 h with ⟨γ, -, he⟩ | ⟨he, -⟩ <;> simp at he

theorem w713457 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁}
    (w257781 : .inr j ∉ A₀) (w501155 : L ≃ₐ[ℚ] L) :
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) ∉ w380278 A₀ j w501155 := fun h => by
  rcases w018638 h with ⟨γ, hγ, he⟩ | ⟨-, hl⟩
  · exact w257781 (Option.some_injective _ he ▸ hγ)
  · exact hl rfl

end w216057

end w883580.Field.v690086.w651274
