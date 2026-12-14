import P.M32608
import P.M19154
import P.M19072
import P.M03370

set_option autoImplicit false
noncomputable section
namespace w803620.w711474
open w740347.w196953.J
open w740347.w196953 (w196953 v511422)
open w848704 (w687479)

theorem v054060 (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w840570 : w803620.w931621) : w803620.w719631 := by
  intro W R L σ _ _ _ _ _ z s r G H s0 w605166 w279730 D w357546
  have fr : ∀ {z : σ → L} {D}, w387038 (k := w687479) z D → w196953 (k := w687479) z D := fun h => ⟨h.dual, h.tb.1, h.fin, h.v709014⟩
  obtain ⟨M, w524152, w285131, w544947⟩ := v540313 (fun M : Submodule w687479 L => w740347.w821864.w767388 W z s G {r} (fun _ => H) M)
    (w740347.w821864.v748064 w740347.w821864.w537204 w740347.w821864.w595857 W R L σ z D s G {r} (fun _ => H) (fr w357546) s0 w605166 fun _ => w279730)
  refine ⟨M, w524152, w285131, fun Ω _ _ _ _ _ U fU w395157 => ?_, fun O w726233 a β hβ hy g hg => ?_⟩
  · have h := w740347.w821864.v036057 W R L σ z D s G {r} (fun _ => H) (fr w357546) s0 w605166 (fun _ => w279730) M Ω U w524152 fU w285131 w395157
    by_contra hc
    refine w544947 (M ⊓ U.restrictScalars w687479) (lt_of_le_of_ne inf_le_left fun e => hc fun x hx => ?_) h
    have : x ∈ M ⊓ U.restrictScalars w687479 := by rw [e]; exact hx
    exact this.2
  rcases w824676 w687479 L w357546.fg σ z D w357546 O w726233 with h | ⟨u, i, w269440, un⟩
  · have := (((h 1).pow a).mul (h (g / β))).smul (g' := β) (γ' := O.valuation β) (by simp)
    rwa [mul_one, one_pow, one_mul, mul_div_cancel₀ _ hβ] at this
  obtain ⟨⟨D', w605472, -⟩, ch⟩ := w676138 w687479 L w357546.fg σ u w269440.1
  obtain ⟨w513829, ch⟩ := ch z D w357546
  have e1 : w707046 D z = 1 := by
    rw [w707046, ← Matrix.det_one (n := σ) (R := L)]
    exact congrArg _ (Matrix.ext fun a b => (w357546.dual a b).trans Matrix.one_apply.symm)
  have e2 : v511422 D' z = (w707046 D u)⁻¹ := eq_inv_of_mul_eq_one_right ((ch D' w605472 z).symm.trans e1)
  have w156992 := fun m g γ => (w840570 w687479 L w357546.fg σ z D w357546 O w726233).2.1 u i m g γ w269440 un
  have w809457 := (map_ne_zero O.valuation).2 w513829
  have w369859 := (map_ne_zero O.valuation).2 hβ
  have w118471 : w740347.w821864.w385141 w687479 O u i := ⟨w726233.2, w269440.2.1, fun P hP => by
    have := w269440.2.2 (MvPolynomial.rename Subtype.val P) (fun e => hP (MvPolynomial.rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ m
      exact j.2 hj
    rwa [MvPolynomial.aeval_rename] at this⟩
  have := w740347.w821864.val w687479 w740347.w821864.w537204 w740347.w821864.w595857 w740347.w196953.w023119 w740347.w196953.w683317 w740347.w196953.w219048 W R L σ z D s G {r} (fun _ => H) (fr w357546) s0 w605166 (fun _ => w279730)
    M O u i D' (w707046 D u ^ (s * a) * β ^ s) w524152 w285131 (fr w605472) w118471 (mul_ne_zero (pow_ne_zero _ w513829) (pow_ne_zero _ hβ)) ?_ g hg
  · rcases this with h | ⟨M', l, p⟩
    · rw [e2] at h
      simp only [map_mul, map_pow, map_inv₀] at h
      have h2 := un.2.2 (g * (w707046 D u)⁻¹ * u i / (w707046 D u ^ a * β)) (by
        simp only [map_mul, map_pow, map_inv₀, map_div₀]
        exact v230723 w809457 w369859 h)
      simp only [map_mul, map_pow, map_inv₀, map_div₀] at h2
      exact (w156992 _ _ _).2 (w490815 w809457 w369859 ((map_ne_zero O.valuation).2 un.1) h2)
    · exact (w544947 M' l p).elim
  · rw [e2]
    simp only [map_mul, map_pow, map_inv₀]
    rcases hy with ⟨γ, l, h⟩ | ⟨h, h'⟩
    · exact .inl fun g hg => v863990 w809457 l ((w156992 _ _ _).1 (h g hg))
    · refine .inr ⟨fun g hg => ((w156992 _ _ _).1 (h g hg)).trans_eq (mul_comm _ _), fun r' hr η hη => ?_⟩
      rw [Finset.mem_singleton.1 hr]
      exact v866149 w809457 w369859 un.2.1 s0 ((w156992 _ _ _).1 (h' η hη))
end w803620.w711474
