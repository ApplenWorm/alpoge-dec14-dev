module

public import P.M04735
public import P.M12605
public import P.M70893

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701

namespace w731463

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def w180815 (h D : ι → ℕ) (V₀ : w131897 → ∀ α, ZMod (h α ^ 2)) (Y₀ : w131897 → ∀ α, ZMod (D α)) :
    w131897 → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => (((V₀ ω α).val * D α + (Y₀ ω α).val : ℕ) : ZMod (D α * h α ^ 2))

def w205727 (h D : ι → ℕ) (H : w131897 → ∀ α, ZMod (h α)) (L : w131897 → ∀ α, ZMod (D α)) (Y₀ : w131897 → ∀ α, ZMod (D α)) :
    w131897 → ∀ α, ZMod (h α * D α) :=
  fun ω α => (((H ω α).val * D α + (L ω α).val : ℕ) : ZMod (h α * D α)) - (((Y₀ ω α).val : ℕ) : ZMod (h α * D α))

def w708559 (q w166199 h D : ι → ℕ) (P : ℕ) (X : w131897 → ∀ α, ZMod (q α)) (U : w131897 → ∀ α, ZMod (w166199 α))
    (w249891 : w131897 → ∀ α, ZMod (D α * h α ^ 2)) : w131897 → ∀ α, ZMod (q α) :=
  fun ω α => X ω α + ((P * (w249891 ω α).val : ℕ) : ZMod (q α)) - (((U ω α).val : ℕ) : ZMod (q α))

def w008047 (q w166199 h D : ι → ℕ) (P : ℕ) (Z : w131897 → ∀ α, ZMod (q α)) (U : w131897 → ∀ α, ZMod (w166199 α))
    (V₀ : w131897 → ∀ α, ZMod (h α ^ 2)) : w131897 → ∀ α, ZMod (q α) :=
  fun ω α => Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * D α * (V₀ ω α).val : ℕ) : ZMod (q α))

def w359468 (h D : ι → ℕ) (w249891 : w131897 → ∀ α, ZMod (D α * h α ^ 2)) (W : w131897 → ∀ α, ZMod (h α * D α)) :
    w131897 → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => w249891 ω α + (((W ω α).val : ℕ) : ZMod (D α * h α ^ 2))

theorem w904265 {m D a b : ℕ} (ha : a < m) (hb : b < D) : a * D + b < D * m := by
  calc a * D + b < a * D + D := by omega
    _ = (a + 1) * D := by ring
    _ ≤ m * D := Nat.mul_le_mul_right _ ha
    _ = D * m := mul_comm _ _

theorem w419977 {D a a' b b' : ℕ} (hb : b < D) (hb' : b' < D) (h : a * D + b = a' * D + b') :
    a = a' ∧ b = b' := by
  have hD : 0 < D := by omega
  have e : b + D * a = b' + D * a' := by linarith
  have w087246 : (b + D * a) / D = a := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  have w105579 : (b' + D * a') / D = a' := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb', zero_add]
  have r1 : (b + D * a) % D = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have r2 : (b' + D * a') % D = b' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
  exact ⟨by rw [← w087246, ← w105579, e], by rw [← r1, ← r2, e]⟩

theorem w543414 {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (D * m)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (w904265 (ZMod.val_lt a) (ZMod.val_lt b))]

theorem w188275 {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (m * D)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (w904265 (ZMod.val_lt a) (ZMod.val_lt b)) (mul_comm D m))]

theorem w137462 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (D * m)) = (((a'.val * D + b'.val : ℕ)) : ZMod (D * m))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [w543414, w543414] at h'
  obtain ⟨h1, h2⟩ := w419977 (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem w644085 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (m * D)) = (((a'.val * D + b'.val : ℕ)) : ZMod (m * D))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [w188275, w188275] at h'
  obtain ⟨h1, h2⟩ := w419977 (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem w481806 (h D : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] (V₀ : w131897 → ∀ α, ZMod (h α ^ 2))
    (Y₀ : w131897 → ∀ α, ZMod (D α)) (ω : w131897) (α : ι) :
    (w180815 h D V₀ Y₀ ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val :=
  w543414 _ _

end w731463

open w731463 in
theorem w643468 {ι : Type} [Fintype ι] [DecidableEq ι] (q w166199 h D v : ι → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (w166199 α)] [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] [∀ α, NeZero (v α)] (P : ℕ)
    (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (U : w131897 → ∀ α, ZMod (w166199 α))
    (V₀ : w131897 → ∀ α, ZMod (h α ^ 2)) (H : w131897 → ∀ α, ZMod (h α)) (L : w131897 → ∀ α, ZMod (D α))
    (hU : w369767 (v908891 (v908891 X Rx) (v908891 U (v908891 V₀ (v908891 H L))))) :
    ∃ Y₀ : w131897 → ∀ α, ZMod (D α),
      w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀)) ∧
      w369767 (v908891 (w708559 q w166199 h D P X U (w180815 h D V₀ Y₀)) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀)) ∧
      w369767 (v908891 (w708559 q w166199 h D P X U (w180815 h D V₀ Y₀))
        (v908891 U (v908891 (w180815 h D V₀ Y₀) (w205727 h D H L Y₀)))) ∧
      w704569 U (v908891 U (v908891 V₀ (v908891 H L))) ∧
      w704569 (w180815 h D V₀ Y₀) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀) ∧
      w704569 (w205727 h D H L Y₀) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀) ∧
      (∀ ω α, X ω α = w708559 q w166199 h D P X U (w180815 h D V₀ Y₀) ω α + (((U ω α).val : ℕ) : ZMod (q α)) -
        ((P * (w180815 h D V₀ Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      (∀ ω α, X ω α = w008047 q w166199 h D P (w708559 q w166199 h D P X U (w180815 h D V₀ Y₀)) U V₀ ω α -
        ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      w369767 (v908891 (fun ω α => ((w008047 q w166199 h D P (w708559 q w166199 h D P X U (w180815 h D V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (v908891 U (v908891 V₀ (v908891 H L)))) ∧
      ∃ σ : w328301, w205776 σ (w708559 q w166199 h D P X U (w180815 h D V₀ Y₀)) = w708559 q w166199 h D P X U (w180815 h D V₀ Y₀) ∧
        w205776 σ U = U ∧ w205776 σ (w205727 h D H L Y₀) = w205727 h D H L Y₀ ∧
        w205776 σ (w180815 h D V₀ Y₀) = w359468 h D (w180815 h D V₀ Y₀) (w205727 h D H L Y₀) := by
  open w357961.w080701.w063112 in
  set G := v908891 U (v908891 V₀ (v908891 H L)) with hG
  obtain ⟨Y₀, w292639, iY⟩ := w264918 (∀ α, ZMod (D α)) hU.1
  have w871664 : w369767 (v908891 (v908891 (v908891 X Rx) G) Y₀) := w250976.mpr ⟨hU, w292639, iY.symm⟩
  have u1 : w369767 (v908891 (v908891 X Rx) (v908891 G Y₀)) := w523873 w871664 (Equiv.prodAssoc _ _ _)
  obtain ⟨w407981, w883344, w079181⟩ := w250976.mp u1
  have w275999 : w369767 X := w812984 w407981
  have iX : Indep X (v908891 G Y₀) := w079181.mono (w918754 X Rx) (w656511 _)
  set w249891 := w180815 h D V₀ Y₀ with w082042
  set Z := w708559 q w166199 h D P X U w249891 with w512847
  set W := w205727 h D H L Y₀ with hW
  let c : ((∀ α, ZMod (w166199 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) ×
      (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) := fun gy α =>
    ((P * ((((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2))).val : ℕ) : ZMod (q α)) -
      (((gy.1.1 α).val : ℕ) : ZMod (q α))
  obtain ⟨w489712, w650677⟩ := Indep.w381272 w275999 iX (fun gy => Equiv.addRight (c gy))
  have eZ : (fun ω => Equiv.addRight (c (v908891 G Y₀ ω)) (X ω)) = Z := by
    funext ω α
    simp only [Equiv.coe_addRight, Pi.add_apply, c, w512847, w708559, w082042, w180815, hG, v908891]
    abel
  rw [eZ] at w489712 w650677
  have w780697 : w369767 (v908891 Z (v908891 G Y₀)) := w250976.mpr ⟨w489712, w883344, w650677⟩
  let w207706 : (∀ α, ZMod (q α)) × (((∀ α, ZMod (w166199 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) ×
      (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (w166199 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) :=
    fun p => (p.1, (p.2.1.1, (fun α => (((p.2.1.2.1 α).val * D α + (p.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2)),
      fun α => (((p.2.1.2.2.1 α).val * D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (h α * D α)))))
  have w580161 : Function.Injective w207706 := by
    rintro ⟨z, ⟨u, v, hh, l⟩, y⟩ ⟨z', ⟨u', v', hh', l'⟩, y'⟩ e
    simp only [w207706, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e1, e2⟩ := e
    have hvy : ∀ α, v α = v' α ∧ y α = y' α := fun α => w137462 (congrFun e1 α)
    have hy : y = y' := funext fun α => (hvy α).2
    subst hy
    have w950397 : ∀ α, hh α = hh' α ∧ l α = l' α := fun α => w644085 (sub_left_inj.mp (congrFun e2 α))
    have w573381 : v = v' := funext fun α => (hvy α).1
    have w004599 : hh = hh' := funext fun α => (w950397 α).1
    have hl : l = l' := funext fun α => (w950397 α).2
    subst w573381 w004599 hl
    rfl
  have w136340 : Function.Bijective w207706 := (Fintype.bijective_iff_injective_and_card w207706).mpr ⟨w580161, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_mul_distrib, Finset.prod_pow]; ring⟩
  have w991243 : w369767 (v908891 Z (v908891 U (v908891 w249891 W))) := w780697.comp (w546029 (Equiv.ofBijective w207706 w136340))
  have w531402 : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (w249891 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [w512847, w708559]
    abel
  have w728404 : ∀ ω α, X ω α = w008047 q w166199 h D P Z U V₀ ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    have w573381 : (w249891 ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val := w481806 h D V₀ Y₀ ω α
    simp only [w008047, w512847, w708559]
    rw [w573381]
    push_cast
    ring
  let w769193 : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (w166199 α)) × ((∀ α, ZMod (h α ^ 2)) ×
      ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, (ZMod (q α) × ZMod (D α)) × Fin (v α)) ×
      ((∀ α, ZMod (w166199 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) :=
    fun p => (fun α => ((p.1.1 α + ((P * (p.2.2 α).val : ℕ) : ZMod (q α)), p.2.2 α), p.1.2 α), p.2.1)
  have w466420 : Function.Injective w769193 := by
    rintro ⟨⟨x, r⟩, g, y⟩ ⟨⟨x', r'⟩, g', y'⟩ e
    simp only [w769193, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    have e2 := fun α => congrFun e1 α
    simp only [Prod.mk.injEq] at e2
    have hy : y = y' := funext fun α => (e2 α).1.2
    subst hy
    have hr : r = r' := funext fun α => (e2 α).2
    have hx : x = x' := funext fun α => add_right_cancel (e2 α).1.1
    subst hr hx
    rfl
  have w031239 : Function.Bijective w769193 := (Fintype.bijective_iff_injective_and_card w769193).mpr ⟨w466420, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib]; ring⟩
  have w976103 := u1.comp (w546029 (Equiv.ofBijective w769193 w031239))
  have w089285 : (fun ω α => ((w008047 q w166199 h D P Z U V₀ ω α, Y₀ ω α), Rx ω α)) =
      fun ω α => ((X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)), Y₀ ω α), Rx ω α) := by
    funext ω α
    rw [← eq_sub_iff_add_eq.mp (w728404 ω α)]
  let w931234 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (w166199 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) ≃
      (∀ α, ZMod (D α * h α ^ 2)) × ((∀ α, ZMod (q α)) × ((∀ α, ZMod (w166199 α)) × (∀ α, ZMod (h α * D α)))) :=
    { toFun := fun p => (p.2.2.1, (p.1, (p.2.1, p.2.2.2)))
      invFun := fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w417827 : w369767 (v908891 w249891 (v908891 Z (v908891 U W))) := w523873 w991243 w931234
  obtain ⟨w244463, -, w891766⟩ := w250976.mp w417827
  obtain ⟨σ, hσ1, hσ2⟩ := w707265 w244463 w891766
    (fun w492125 => Equiv.addRight (fun α => (((w492125.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2))))
  refine ⟨Y₀, u1, w780697, w991243, w918754 U _, ?_, ?_, w531402, w728404, ?_, σ, ?_, ?_, ?_, ?_⟩
  · exact w733382 (v908891 G Y₀)
      (fun gy α => (((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2)))
  · exact w733382 (v908891 G Y₀)
      (fun gy α => (((gy.1.2.2.1 α).val * D α + (gy.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((gy.2 α).val : ℕ) : ZMod (h α * D α)))
  · rw [w089285]
    exact w976103
  · funext ω
    exact congrArg Prod.fst (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.1) (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.2) (congrFun hσ2 ω)
  · funext ω
    rw [hσ1]
    rfl

end w883580
