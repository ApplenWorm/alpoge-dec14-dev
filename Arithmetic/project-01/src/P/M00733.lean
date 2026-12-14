import P.M53137
import P.M90301
import P.M26567
import P.M51999
import P.M16173
import P.M36965
import P.M21533
import P.M64583
import P.M86869
import P.M44236
import P.M87299
import P.M85565
import P.M60401
import P.M31887
import P.M87375
import P.M98110
import P.M15487
import P.M38521
import P.M14230
import P.M20815
import P.M53599
import P.M30556
import P.M99199
import P.M68492

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open scoped Classical

namespace w665439
open w231041
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem w190041 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ w277190 w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem w130576 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine w393526 w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem w894993 : w942919 := by
  intro hA w274997 F _ _ n B w G hG w557112 hB
  have w418917 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ w094627 n w = w599833 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, w418917]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine w346067 fun v => ?_
      by_cases w573381 : v = w
      · subst w573381; exact h2 k
      · exact h1 v w573381 k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => w794822 v (ha k)
      exact ⟨⟨w130576 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ w094627 n w = w277190 w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((w418917 a).mp ha).1
      · exact w130576 w B hB a ha
    · intro x hx
      choose a w350689 w158765 using fun k => hA F w (x k)
      have hxa : x - a ∈ w094627 n w := fun k => w350689 k
      have haG : a ∈ G := by
        refine (w418917 a).mpr ⟨fun r => ?_, fun v w573381 k => w158765 k v w573381⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((w190041 w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact w130576 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := w274997 F n w B w557112 hB
  rw [← hcard, w180521]
  apply le_of_eq
  change ((w094627 n w).relIndex (w277190 w B) : ℝ) = ((w599833 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end w665439

theorem w348000 : w665439 :=
  w208643 w770077
    (w134915 w357198 w092091 w727181 (w432375 w777066)
      (w535135 w009683 w695421 w239292
        (w640703 w238473 w234037 w954757 w126348
          w319916 w268591 w665439.w894993 w092091
          w727181 w250811 w054961)
        w463056 w854541) w610841)

end w439130.w078010
