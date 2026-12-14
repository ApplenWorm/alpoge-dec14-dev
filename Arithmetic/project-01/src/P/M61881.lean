import P.M72022
import P.M25132
import P.M91646
set_option autoImplicit false

namespace w740347.v129527
open w955610 E291425 IntermediateField Filter ENNReal

noncomputable section

theorem w197820 {L : Type} [Field L] [CharZero L] (d : Derivation ℚ L L) {a : L} (ha : IsAlgebraic ℚ a) :
    d a = 0 := by
  have hi := ha.isIntegral
  have h := d.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero] at h
  have hs : (minpoly ℚ a).Separable := (minpoly.irreducible hi).separable
  exact (smul_eq_zero.1 h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ a))

def w792500 {L : Type} [Field L] [CharZero L] [Algebra w687479 L]
    (hq : ∀ c : w687479, IsAlgebraic ℚ (algebraMap w687479 L c)) (d : Derivation ℚ L L) : Derivation w687479 L L :=
  Derivation.mk' ⟨⟨d, fun x y => d.map_add x y⟩, fun c x => by
    show d (c • x) = c • d x
    rw [Algebra.smul_def, d.leibniz, w197820 d (hq c), smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]⟩
    fun a b => d.leibniz a b

theorem w733953 (σ : w816080) : ∃ R : Subfield σ.Q, ∀ a, a ∈ R ↔ w816339 a := by
  refine ⟨{ carrier := {a | w816339 a}
            mul_mem' := fun {a b} (ha : w816339 a) (hb : w816339 b) => show w816339 (a * b) by
              filter_upwards [ha, hb, σ.w554532 a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p * q, by rw [h, hp, hq, Rat.cast_mul]⟩
            one_mem' := show w816339 (1 : σ.Q) by
              filter_upwards [σ.w628979] with i h
              exact ⟨1, by rw [h, Rat.cast_one]⟩
            add_mem' := fun {a b} (ha : w816339 a) (hb : w816339 b) => show w816339 (a + b) by
              filter_upwards [ha, hb, σ.w296842 a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p + q, by rw [h, hp, hq, Rat.cast_add]⟩
            zero_mem' := show w816339 (0 : σ.Q) by
              filter_upwards [σ.w647756] with i h
              exact ⟨0, by rw [h, Rat.cast_zero]⟩
            neg_mem' := fun {a} (ha : w816339 a) => show w816339 (-a) by
              filter_upwards [ha, σ.w041691 (f := -σ.rep a) (by rw [Germ.coe_neg, w816080.w940832])] with i ⟨p, hp⟩ h
              exact ⟨-p, by rw [h, Pi.neg_apply, hp, Rat.cast_neg]⟩
            inv_mem' := fun a (ha : w816339 a) => show w816339 a⁻¹ by
              filter_upwards [ha, σ.w250863 a] with i ⟨p, hp⟩ h
              exact ⟨p⁻¹, by rw [h, hp, Rat.cast_inv]⟩ }, fun _ => Iff.rfl⟩

theorem w957168 : w760416 := by
  intro σ T hT L _ _ _ e n D y U hc hy hU
  letI : Algebra w687479 L := (IsAlgClosed.lift : w687479 →ₐ[ℚ] L).toRingHom.toAlgebra
  have hq : ∀ c : w687479, IsAlgebraic ℚ (algebraMap w687479 L c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic c).algHom (IsAlgClosed.lift : w687479 →ₐ[ℚ] L)
  let D' : Fin n → Derivation w687479 L L := fun a => w792500 hq (D a)
  let u' : U → Fin n → L := fun β => β.1
  have hy' : ∀ a b, D' a (y b) = if a = b then 1 else 0 := hc.dual
  have hu : ∀ β, w527511 D' (u' β) ≠ 0 := fun β => (hU β.1 β.2).1
  have alg : ∀ β i, IsAlgebraic (adjoin w687479 (Set.range y)) (u' β i) := fun β i => by
    have h1 := hc.tb.isAlgebraic_field.isAlgebraic (u' β i)
    have hle : (adjoin ℚ (Set.range y)).toSubalgebra ≤ ((adjoin w687479 (Set.range y)).restrictScalars ℚ).toSubalgebra :=
      fun x hx => (adjoin_le_iff.2 (subset_adjoin w687479 (Set.range y)) :
        adjoin ℚ (Set.range y) ≤ (adjoin w687479 (Set.range y)).restrictScalars ℚ) hx
    exact IsAlgebraic.tower_top_of_subalgebra_le hle h1
  obtain ⟨R, hR⟩ := w733953 σ
  let z : w439130.V.v294081 L σ.Q := ⟨⊤, e.comp (Subring.subtype ⊤)⟩
  have w011396 : ∀ g : L, z.val g = e g := fun g => dif_pos trivial
  have hp2 : ∀ s, σ.w868153 ![1, e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)] ≠ ⊤ := by
    rintro (b | p)
    · exact (hT _ (hy b)).2
    · exact (hT _ ((hU p.1.1 p.1.2).2 p.2)).2
  have hp1 : ∀ o, e (w972091 y u' o) ∈ R := by
    rintro (_ | b | p)
    · show e 1 ∈ R
      rw [map_one]; exact R.one_mem
    · exact (hR _).2 (hT _ (hy b)).1
    · exact (hR _).2 (hT _ ((hU p.1.1 p.1.2).2 p.2)).1
  have w005232 : Subfield.closure (Set.range (w972091 y u')) ≤ R.comap e :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => hp1 o)
  let K0 : v896959 := v896959.gen (fun _ : Fin 0 => (0 : w687479))
  have w404670 : w901613.w733139 σ (fun _ => K0) := fun C => by
    have := σ.v277031 (f := fun _ : σ.I => (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) *
        (1 + Real.log |(NumberField.discr K0.F : ℝ)|)) (g := fun _ => 0) (p := 1) (q := 0)
      (C := (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr K0.F : ℝ)|))
      zero_le_one le_rfl (.of_forall fun _ => le_of_eq (by ring))
    rw [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
    exact this
  have w713276 : σ.w868153 (fun o => z.val (w972091 y u' o)) ≠ ⊤ := by
    have e1 : (fun o => z.val (w972091 y u' o)) =
        fun o : Option _ => o.elim 1 (fun s => e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)) := by
      funext o
      rw [w011396]
      rcases o with _ | s
      · exact map_one e
      · rfl
    rw [e1]
    exact σ.w171330 _ hp2
  have key : σ.w130151 (fun β : U => z.val (w527511 D' (u' β))) (fun β i => z.val (u' β i)) 0 :=
    σ.w260785 w713276 fun ε hε => by
      obtain ⟨G, hG, h⟩ := w901613.w983438.w706473 w901613.w983438.w041904 D' y hy' u' hu alg ε hε
      exact h σ z (fun _ => K0) w404670 (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
        have w939040 : e g ∈ R := w005232 (hG g hg)
        rw [w011396]
        exact ((hR _).1 w939040).mono fun i ⟨q, hq⟩ => hq ▸ SubfieldClass.ratCast_mem K0.F q)
  have w362322 : σ.w130151 (fun β : U => e (w527511 D' (u' β))) (fun β i => e (u' β i)) 0 := by
    simpa only [w011396] using key
  exact w362322

end

end w740347.v129527
