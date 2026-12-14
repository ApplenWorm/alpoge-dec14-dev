module
public import P.M64671
public import P.M98421

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w019716
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w156064

theorem w377261 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, w025540 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [w025540], by omega⟩
  · exact ⟨-c, by simp [w025540], by simp⟩
  · exact ⟨0, by simp [w025540], by omega⟩
  · exact ⟨1, by simp [w025540], by omega⟩

theorem w280942 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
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
    rw [hx, w280942]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end w156064

end w883580.Field.v690086.w019716
