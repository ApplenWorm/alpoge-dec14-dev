import P.M29335
import P.M38328

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w398112
open w581521 w581521.L Matrix w060607 IntermediateField Module
open w581521.Top.U hiding w943200
open w581521.W (w039537 v699051)
variable {F G : Sc} {R n m : ℕ} {D H : w063846}

theorem w451419 (h : w961495 F G) (w924829 : w581521.F.w311857) (w485162 : w581521.F.w814132) (sp : w234091.w792789) (li : w013658 F) (w833695 : w744042 F) (w072722 : w435048 F) (sub : w287672 F) :
    w329620 G := fun D c 𝔱 U R b r => by
  have g := h.1
  have s := (w428210.1 b.1).1.mono (w389279 g R)
  have u := (w072722.1 D c 𝔱 R b).1 U r
  obtain ⟨H, φ, inj, hom, la, z⟩ := Top.w782741.w852375 w924829 sp r.1.1 ((w485162 D U c).2 r.1).2.1
  have iq := Top.w782741.w544209 inj
  have e : U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (Top.w782741.w352397 la).trans (Submodule.map_top _)
  have hq := Top.w782741.w075682 hom ℚ
  rw [← Top.w782741.w891840] at z
  obtain ⟨H', β, β', ψ, w747348, -, -, w462446, w810668, w623347, w355749, w331617, w709898⟩ := sub D H _ (φ.map Int.cast) c s (v857391 iq) hq (e ▸ u) (b.2.2.2.mono (w389279 g R)) z
  rw [← e] at w709898
  have i : Function.Injective (ψ.map (Int.cast : ℤ → ℚ)).mulVec := fun x y q => by
    rw [w331617, ← mulVec_mulVec, ← mulVec_mulVec] at q
    simpa [w462446] using congrArg (β' *ᵥ ·) (LinearMap.ker_eq_bot.1 iq q)
  have w : ψ.map (Int.cast : ℤ → ℝ) = w343542 (φ.map Int.cast) * w343542 β := by rw [← w932100, ← w331617]; exact (Top.w782741.w891840 ψ).symm
  have Λ := w243304.w474512.w637895 w924829 w485162 sp b.2.1 r (φ := ψ) (fun x y q => w234091.w143237 (i ((w234091.w680328 ψ x).symm.trans
      ((congrArg w684624 q).trans (w234091.w680328 ψ y))))) (fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int (by
    have a := fun {n} (L : w148367 n) x => show (ad L ℤ x).map (Int.castRingHom ℚ) = ad L ℚ _ from w367924.w600122 (c := L.c) _ x
    simp only [Matrix.map_mul, a, v481252]
    rw [show ψ.map (Int.castRingHom ℚ) = _ from w331617, Matrix.mul_assoc, w747348.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]))
    w709898 (by rw [w, ← mulVec_mulVec, ← Matrix.mul_assoc, show w343542 β *ᵥ _ = _ from w810668]; exact (congrArg (· * w343542 β) z).trans (Matrix.zero_mul _))
  obtain ⟨s1, s2⟩ := w428210.1 w623347
  refine ⟨H', _, ψ, _, Λ, w959608 (h.v858917 R 2) w623347, w496833.mono (h.v858917 R 3) fun x q => ?_, w355749.mono (h.v858917 R 2), fun k => w758391 (w639463 g (w774495 g s1.1)
    (b.2.2.2.mono (up g R 0 3) k) (w931953 g s1.1 ((Fintype.card_fin _).trans_le s1.2.1) (w355749.map (Int.castRingHom ℝ)) s2 k)) (h.v858917 R 4)⟩
  obtain ⟨y, w223984, y2⟩ := (Submodule.span_le (p := Submodule.map (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin (Submodule.span ℚ
    {x ∈ 𝔱.comap (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin | w734571 (F (F (F R))) x}))).2 (fun v a => by
      obtain ⟨y, w223984, rfl⟩ := Λ.tor.ge a.1
      exact ⟨y, Submodule.subset_span ⟨w223984, w145165 li s1.1 s1.2.1 i (w355749.map (Int.castRingHom ℚ)) a.2⟩, rfl⟩)
    (((w833695 D _ U 𝔱 s).2.2.2 u).1 (b.2.2.1.mono (w389279 g R)) (Λ.tor.le ⟨x, q, rfl⟩))
  exact i y2 ▸ w223984

end w399838.w424436.w398112
