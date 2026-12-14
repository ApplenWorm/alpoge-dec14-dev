module
public import P.M30340
public import P.M64495

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

open w525055 w047818 w932462 in
theorem w335315 : w525055 := by
  intro G G' w513829 hT w282145 w226031 w731079 S g θ hA L _ _ _ _ δ w358246 b T H hδ hH o e he h0
  classical
  obtain ⟨Ω, _, _, _, _, Z, Φ, ζ, n, N, f, V, w512847, w301403, w336062, hn, w396298, hV, w072954, hfh, hfe, w279373, w005232, hinv⟩ :=
    w751063 w513829.1 hT w282145 w226031 w731079 S hA hδ hH he h0
  have w739633 : G^[5] g + 15 ≤ G^[20] g := by
    have := w513829.1.w877084 15 (G^[5] g)
    rwa [← Function.iterate_add_apply] at this
  have hbound : 3 * n + 30 ≤ G^[99] g := by
    have := w954075 w513829.1 g
    omega
  have h5 : 5 ≤ G^[99] g := by omega
  refine ⟨n, f, V, hn.ne', w396298.trans (w967015 w513829 h5), hV.mono (w967015 w513829 hbound), w072954, hfe,
    fun p x hx hxo w084860 => ?_⟩
  have w903077 : Z.w440010 S.E p := by
    have : p ∈ S.w213036 Z := by rw [w336062]; trivial
    exact this
  obtain ⟨J, hJ1, -, w846345⟩ := w792298 S w512847 w301403 hx hxo w903077
  obtain ⟨p', hp', w468258⟩ := hJ1 Φ f w279373 o he.1 w084860
  refine ⟨p', hp', ?_, fun s hs y hy hyo w924020 => ?_⟩
  · have w781847 := w602452 hJ1 w512847 hx he.1 hxo
    have := J.sub_mem w468258 (J.nsmul_mem w781847 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact w956090 hH w005232 (w846345 _ _ this)
  · obtain ⟨σ, w504167, w221642⟩ := hinv s hs
    obtain ⟨w', w799933, w208143⟩ := w117746 S w512847 w301403 hx hxo w903077 s
    have w769486 := w754382 S w512847 (σ : Ω →ₐ[S.E] Ω) (by rw [w504167]; exact w799933) hfh w279373
    rw [w221642] at w769486
    obtain ⟨v, w573381, hvy⟩ := w473788.v294081.v753664.w317189 hy w208143
    have w000881 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => w299455 hvy (hfh l)
    obtain ⟨q, hq, w941490⟩ := hJ1 Φ _ w769486 o he.1 (by rw [w000881]; exact mul_ne_zero (pow_ne_zero _ w573381) w924020)
    have h0q := J.sub_mem w941490 w468258
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (w956022 S (w846345 _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N w573381))
    have w990265 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [w000881, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N w573381)]
    rw [← hqp, w990265]
    exact hq'

end w387988.w430892
