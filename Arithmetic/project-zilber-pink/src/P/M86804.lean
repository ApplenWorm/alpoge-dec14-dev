module
public import P.M72451
public import P.M02695

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P)

theorem w626312 (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * w264314 h.ω ι κ = w264314 h.ω ι κ' * (v675756 h.ω t).map (Int.castRingHom (w637941 P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : w637941 P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, w264314, v675756, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem w728461 (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.w858548 ι S).map (t.map ι) ≤ h.w858548 ι (S.map (toF t)) := by
  unfold w858548
  rw [v747052.Sub.v708928, w626312, ← v747052.Sub.v708928]
  refine v747052.Sub.v146988 _ (le_trans (h.A.w738573 P (v675756 h.ω t) (h.e κ S)).1 ((h.A.red P).mono ?_))
  rw [h.e_map, w671212 h.ω h.b h.b_eq]

theorem w262759 {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.w858548 ι S ≤ h.w858548 ι S' :=
  v747052.Sub.v146988 _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem w069482 : h.w858548 ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold w858548
  rw [map_top (h.e Unit), v746865.w771813]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (w637941 P) := fun p _ => ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : w637941 P)
  have hs : w264314 h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    have h1 := congrArg ι (h.ω.sum_repr (1 : 𝓞 L))
    rw [map_sum, ι.map_one] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [w264314, s, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, if_true,
      eq_self_iff_true, ↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  calc (⊤ : (h.A.res P).M.Sub Unit) = (⊤ : (h.A.res P).M.Sub Unit).map (w264314 h.ω ι Unit * s) := by
        rw [hs, v747052.Sub.v117787]
    _ = ((⊤ : (h.A.res P).M.Sub Unit).map s).map (w264314 h.ω ι Unit) := (v747052.Sub.v708928 _ _ _).symm
    _ ≤ (⊤ : (h.A.res P).M.Sub (Unit × h.D)).map (w264314 h.ω ι Unit) := v747052.Sub.v146988 _ le_top

theorem w255849 (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.w858548 ι (S ⊓ S'.v663963 (toF t)) ≤ h.w858548 ι S ⊓ (h.w858548 ι S').v663963 (t.map ι) := by
  refine le_inf (h.w262759 ι inf_le_left) ?_
  rw [← v747052.Sub.w122697]
  exact le_trans (h.w728461 ι t _) (h.w262759 ι (v747052.Sub.w122697.2 inf_le_right))

end Ext

end w883580.Field
