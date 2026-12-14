import P.M38611
import P.M67535
import P.M35663

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

section
variable {R : Type} [CommRing R] {k m e : ℕ} {φ y : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩}
  {N : Matrix (Fin k) (Fin k) R[X]}

theorem w574819.w439958 (hb : w574819 n b) (hφ : w371391 k φ) (hy : w523920 m y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') (he : m < e * k) : N.trace.coeff e = 0 := by
  rw [Matrix.trace, finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => hb.v821012 (q := N l) (m := m + n l) hφ ?_ (by push_cast; omega)
  exact hN l ▸ hy.mul (hb.monic l).w552923

theorem w574819.w356694 (hb : w574819 n b) (hφ : w371391 k φ) (hy : w371391 (e * k) y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') : N.trace.coeff e = k := by
  have h : ∀ l, (N l l).coeff e = 1 := fun l => by
    have hm := hy.mul (hb.monic l)
    rw [hN l] at hm
    exact (hb.v976259 (q := N l) hφ hm.w552923).symm.trans hm.1
  simp [Matrix.trace, h]

end

theorem w864919 : w326747 := by
  intro _ _ k m hk
  obtain ⟨c, hc, w557112⟩ := w419851 k m hk
  refine ⟨c, hc, fun A γ φ f h hA hφ hf hh => ?_⟩
  obtain ⟨n, b, hn, hb⟩ := w288669 hA hk hφ hf
  choose N hN using fun a a' => hb.w227578 fun l => h a * h a' * b l
  have hN' : ∀ a a' l, ((h a).1 * (h a').1) * (b l).1 = ∑ l', aeval φ.1 (N a a' l l') * (b l').1 := fun a a' l => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, w219833] using congrArg Subtype.val (hN a a' l)
  have hm : ∀ a a' : Fin k, w371391 (2 * m + a + a') ((h a).1 * (h a').1) := fun a a' => by
    rw [show 2 * m + a + a' = m + a + (m + a') by omega]
    exact (hh a).mul (hh a')
  obtain ⟨D, hD, hd, hG⟩ := w557112 (Matrix.of fun a a' => (N a a').trace)
    (fun a a' e he => hn.w439958 hφ (hm a a').w552923 (hN' a a') he)
    fun a a' e he => hn.w356694 hφ (he ▸ hm a a') (hN' a a')
  refine ⟨D, hD, hd, fun T hT => ?_⟩
  rw [← eval_C_mul, ← hG, ← coe_evalRingHom, RingHom.map_det, v376252]
  congr 1
  ext a a'
  simpa using w028251 hk hT (hb.w188318 hk hT) (hN a a')

end w439130.w705092.w742786
