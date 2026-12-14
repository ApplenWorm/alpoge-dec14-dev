module
public import P.M91876
public import P.M85652
public import P.M44294
import P.M51352
import P.M69789

@[expose] public section

noncomputable section
open scoped ENNReal
namespace w883580.Field
open w357961 w903466 w904492

namespace v640539
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

theorem w921759 (𝔟 : w657597 M) (s : O) (E : ℝ) : 0 ≤ B.w630965 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem w135436 (𝔟 : w657597 M) (s : O) {E : ℝ} (hE : 0 ≤ E) : B.w630965 𝔟 s E ≤ E * 𝔟.v857391 := by
  set T := B.T
  set I := B.w199037 (𝔟.v892529 (algebraMap O 𝔽 s, 1))
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.w087250 (𝔟.v892529 (algebraMap O 𝔽 s, 1))
  have hrk : T.v857391 I = 𝔟.v857391 := by rw [hpure.2, w657597.w453610 𝔟 hp]
  have w054873 : T.rel I (T.w857491 E I) = ENNReal.ofReal (E * 𝔟.v857391) := by
    have h := w645948.w382817 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.w644840 bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      (B.v847465 (w781849 (s, 1) e) (B.w199037 (𝔟.b e)) ⊔ T.w857491 E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I (B.v847465 (w781849 (s, 1) 0) (B.w199037 (𝔟.b 0)) ⊔ T.w857491 E I) ≤ T.rel I (T.w857491 E I) :=
    w289466.w895721 _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.v857391 := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.w857491 E I)).toReal := ENNReal.toReal_mono (by rw [w054873]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.v857391 := by rw [w054873, ENNReal.toReal_ofReal hnn]

theorem w647888 (s : O) (E : ℝ) : B.w630965 (w657597.const (⊤ : M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (B.w921759 _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      (B.T.rel (B.w199037 ((w657597.const (⊤ : M.Sub Unit)).v892529 (algebraMap O 𝔽 s, 1)))
        (B.v847465 (w781849 (s, 1) e) (B.w199037 ((w657597.const (⊤ : M.Sub Unit)).b e)) ⊔
          B.T.w857491 E (B.w199037 ((w657597.const (⊤ : M.Sub Unit)).v892529 (algebraMap O 𝔽 s, 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  rw [w657597.w166962, w657597.w951173]
  set t : Matrix Unit (Fin 1) O := w781849 (s, 1) 1 with ht
  set r : Matrix (Fin 1) Unit O := Matrix.of fun _ _ => 1 with hr
  have w592256 : t * r = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [ht, hr, w781849]
  have hmono : ∀ {X Y : B.T.Sub (Fin 1)}, X ≤ Y → B.v847465 t X ≤ B.v847465 t Y := fun h =>
    (B.iso Unit).monotone (v747052.Sub.v146988 _ ((B.iso (Fin 1)).symm.monotone h))
  have hr' : B.v847465 r (B.w199037 (⊤ : M.Sub Unit)) ≤ B.w199037 (⊤ : M.Sub (Fin 1)) :=
    le_trans (B.w536965 r ⊤) (B.w199037.monotone le_top)
  have hle : B.w199037 (⊤ : M.Sub Unit) ≤ B.v847465 t (B.w199037 (⊤ : M.Sub (Fin 1))) := by
    calc B.w199037 (⊤ : M.Sub Unit) = B.v847465 (t * r) (B.w199037 (⊤ : M.Sub Unit)) := by rw [w592256, B.v632489]
      _ = B.v847465 t (B.v847465 r (B.w199037 (⊤ : M.Sub Unit))) := (B.w560156 t r _).symm
      _ ≤ B.v847465 t (B.w199037 (⊤ : M.Sub (Fin 1))) := hmono hr'
  rw [B.T.w644840 (le_sup_of_le_left hle)]
  simp

theorem w008922 (s : O) (E : ℝ) : B.w630965 (w657597.const (⊥ : M.Sub Unit)) s E = 0 := by
  unfold w630965
  simp only [w657597.w166962, B.w422231]
  simp [B.T.w644840 bot_le]

end v640539
end w883580.Field
