import P.M71681

noncomputable section

namespace w439130.w611278.w732448

open Function

namespace w187248

def w404988 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) :
    K →ₐ[E] DualNumber K where
  toFun x := TrivSqZeroExt.inl x + TrivSqZeroExt.inr (d x)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' c := by
    ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
    · simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem w082609 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (w404988 d x).snd = d x := by
  simp [w404988]

theorem w612275 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (w404988 d x).fst = x := by
  simp [w404988]

end w187248

theorem w932451 : w187248 := by
  intro E K _ _ _ hft h
  have hsub : Subsingleton Ω[K⁄E] := by
    have hz : ∀ ω : Ω[K⁄E], ω = 0 := by
      intro ω
      rw [← Module.forall_dual_apply_eq_zero_iff K ω]
      intro φ
      have hφ : φ = 0 := by
        apply Derivation.liftKaehlerDifferential_unique
        ext x
        have := h (w187248.w404988 (φ.compDer (KaehlerDifferential.D E K)))
          (w187248.w612275 _) x
        rw [w187248.w082609] at this
        simpa using this
      simp [hφ]
    exact ⟨fun a b => by rw [hz a, hz b]⟩
  have : Algebra.FormallyUnramified E K := ⟨hsub⟩
  have : Algebra.IsSeparable E K := Algebra.FormallyUnramified.isSeparable (K := E) (L := K)
  infer_instance

end w439130.w611278.w732448
