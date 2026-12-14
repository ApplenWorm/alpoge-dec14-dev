module
public import P.M53833
public import P.M02237
public import P.M04617
public import P.M91086
public import P.M93059

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain w681870 w901816 Module
open scoped nonZeroDivisors

public theorem w133179 : w766253 := by
  rintro K₀ g L K _ _ _ _ m _ H w994966 ⟨c₀, hc₀, ne⟩ sub ⟨I, I₀, rfl, le⟩
  let 𝔟 : Submodule (𝓞 L) L :=
    { carrier := w170831 L (𝓞 L) (m.w876779 L K)
      zero_mem' := fun O _ _ => by rw [map_zero, zero_smul]; exact w087402.w783390 _
      add_mem' := fun ha hb O h k => by rw [map_add, add_smul]; exact w087402.w084006 (ha O h k) (hb O h k)
      smul_mem' := fun r c hc O h k => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact w087402.w123169 (fun _ hx _ hy => O.mul_mem hx hy) (k r) (hc O h k) }
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔟, FractionalIdeal.isFractional_of_le sub⟩
  have J₀ : J ≠ 0 := fun q => ne (FractionalIdeal.eq_zero_iff.1 q c₀ hc₀)
  have basis := ((K₀.w566188 L K g).1 m).1
  obtain ⟨L₁, _, _, a, h⟩ := K₀.w239916 g L K m I 1 I₀ one_pos w994966 ⟨L, _, ‹_›, RingHom.id L, by
    intro L' K' _ _ _ _ _ b hb j hj w' c hc
    obtain rfl : j = b := RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
    let _ := j.toAlgebra
    obtain ⟨a'⟩ : Nonempty (L' →+* w687479) := ⟨(IsAlgClosed.lift : L' →ₐ[ℚ] w687479)⟩
    obtain ⟨s, hs'⟩ := (K₀.w827251 L' a').1 w'
    obtain ⟨w, hs⟩ := (K₀.w827251 L (a'.comp j)).2.1 s
    obtain ⟨O, w942729, w085426, w795022⟩ := w136065 L K g _ J J₀ rfl w
    obtain ⟨T, hT⟩ := w798887 L K g w O _ m.isTranscendenceBasis w942729 w085426
    obtain ⟨O', hT', up⟩ := w736774 L K g w O T hT L' K' w' hb (w392253.w319734 rfl hs hs')
    obtain ⟨f, hf⟩ := w392253.w752993 K₀.w625828 hT (m.coeff : K) fun i => m.coord i
    have f₀ : f ≠ 0 := fun q => m.coeff_ne_zero (Subtype.ext (w392253.w036645 K₀.w625828 basis.1
      (hf.trans (by simp [q, v489398]))))
    obtain ⟨e, e₀, h₁, h₂⟩ := w621368 L K w O w942729 w085426 f f₀
    have ord := w795022 e⁻¹ (inv_ne_zero e₀) ⟨1, fun _ => f / algebraMap L K e, fun _ => T, fun _ => ⟨h₁, hT.mem⟩, by
      rw [show m.w876779 L K = _ from hf, Fin.sum_univ_one, v489398, smul_smul, map_inv₀, inv_mul_eq_div]⟩
    obtain ⟨d, hd, d₀, w875373⟩ := w130849.w686709 w J₀
    have int : algebraMap L K (d * e)⁻¹ ∈ O := (w085426 _).2 ((v559863 w (inv_ne_zero (mul_ne_zero d₀ e₀))).2
      (by rw [w821658] at ord ⊢; rw [w273439 w d₀ e₀]; omega))
    have reg : algebraMap L' K' c * algebraMap K K' f ∈ O' := w392253.w913398 K₀.w625828 hT' (by
      have := hc O' hT'.smooth fun r => (hT'.above _).2 (w'.valuation_le_one r)
      rwa [show m.w876779 L' K' = _ from w392253.w096168 K₀.w188922 j (algebraMap K K') hj.symm hf, v489398,
        smul_smul] at this)
    refine ⟨d, sub hd, ?_⟩
    rw [pow_one, ← div_le_one₀ (zero_lt_iff.2 (by simpa using d₀)), ← map_div₀, ← hT'.above]
    convert O'.mul_mem reg (up _ (O.mul_mem int h₂)) using 1
    have q : f * (algebraMap L K (d * e)⁻¹ * (algebraMap L K e / f)) = (algebraMap L K d)⁻¹ := by
      have : algebraMap L K e ≠ 0 := by simpa using e₀
      rw [map_inv₀, map_mul]
      field_simp
    rw [mul_assoc, ← map_mul, q, map_div₀, show algebraMap L' K' (j d) = _ from RingHom.congr_fun hj d, div_eq_mul_inv,
      RingHom.comp_apply, map_inv₀]⟩
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => (h L' K' b hb).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans ?_⟩⟩
  rwa [Nat.cast_one, div_one, neg_div, add_div]

end w439130.w611278.w561494
