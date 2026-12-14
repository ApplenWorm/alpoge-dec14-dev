import P.M91202
import P.M61286
import P.M08116
import P.M97519

namespace w293838

open CategoryTheory MonObj NumberField Module w807688 w595962 w325710

theorem w648935 [Primcodable v864631] (add : Computable₂ fun a b : v864631 => a + b)
    (mul : Computable₂ fun a b : v864631 => a * b) : (w313156.v878938 → ∀ b, ∃ L, Computable L ∧ w604030 L b) ∧
      (w313156.w547078 → ∃ L, Computable L ∧ ∀ b, w604030 L b) :=
  (w629142 ⟨add, mul⟩).imp (fun k h b => (k h b).imp fun _ => And.imp_right w951752)
    fun k h => (k h).imp fun _ => And.imp_right fun l b => w951752 (l b)

variable {K : w186652} {A B : w864268 K} {n : ℕ} {β : Basis (Fin n) ℚ K} {x : w363232 n}

theorem w025297 (f : A.toGrp ≅ B.toGrp) : w926949 A.w944370 B.w944370 :=
  ⟨(Grp.forget _).mapIso f, .mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    fun P Q => mul_comp P.hom Q.hom f.hom.hom.hom, fun _ => rfl⟩

theorem w807485.v377247 (h : w807485 (v994059 β) x A) : w595962.w807485 (x.v377247 β) A.w944370 := by
  refine ⟨fun a ha => ?_, fun Q hQ t ht => ?_, (w892896.1 h).imp fun _ => And.imp_right fun k y =>
    (k y).trans (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm)⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

theorem w300398 (h : w978373) {e C} (w290733 : w313156.w299671 e C) :
    w293693 fun T δ b => w174425 T δ e C b := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : v864631)) = v994059 β := funext fun v => by
    rw [v994059, Basis.equivFun_symm_apply]
  have e₂ : v994059 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨sound, complete, once⟩ := h e C w290733 K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  obtain ⟨p, q⟩ := w480640 (fun x hx => (sound x hx).imp fun _ => And.imp_right .w998697)
    fun A k => (complete A k).imp fun _ => And.imp_right .w998697
  exact ⟨fun x hx => ⟨p x hx, fun A k => ⟨(q A).2 ⟨x, hx, k⟩, fun B f =>
    .w998697 (k.v377247.w206666 (w025297 f))⟩⟩, fun A good => ((q A).1 good).imp fun x k =>
      ⟨k, fun y l => once y l.1 x k.1 _ _ l.2.v377247 k.2.v377247 (w025297 (.refl _))⟩⟩

end w293838
