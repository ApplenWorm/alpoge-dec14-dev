import P.M87029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091.v747052
open Matrix Module w581521.L w581521.w063846

theorem v475459 (m0 : v132643) (w095186 : w971240) (sp : w792789) (hx : w244553) (w779923 : w293095) (comm : w294633) : w678707 := by
  intro D D' T T' σ α y y' y'' u v pa h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  have hd : ∀ a ∈ D.w481399 U, ∀ x ∈ D'.X, w776185 D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := (w984431 h).2 q
    exact w690136 h.2.2.1 ((c' a).1 p z s)
  obtain ⟨β, w168457, rk, li, -, z, r⟩ := v537254 m0 w095186 hx w779923 pa h.2.2 m m' c c' t fun a p => ⟨_, w407580 m' (hd a p)⟩
  obtain ⟨-, a', -, w144888, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, w321856, -⟩ := T'.wf _ _ _ _ m'
  obtain ⟨β', i, -⟩ := w786551 (rk.trans h.1) h.2.1
  have e : y'' = w343542 β *ᵥ y' := sub_eq_zero.1 (w128633 D'.mem (w307637 fun s x => by
    rw [show _ *ᵥ x = 0 from w922871 (W := ⊥) (fun x _ => ?_) x w889875, zero_mulVec]
    obtain ⟨a, p, b, q, f⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := β' *ᵥ x)))
    have g : α *ᵥ b = β *ᵥ b := w897329 (by
      rw [← (w880908 w321856).1 (w407580 m' (hd b q)), ← w016542, mulVec_mulVec, (w394899 w144888 w321856).1 li, ← mulVec_mulVec,
        (w880908 w144888).1 (w407580 m ((c' b).1 q)), w016542])
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ← f, mulVec_add, w969224, mulVec_add, show _ *ᵥ w729349 _ = 0 from z a p, w550753,
      sub_mulVec, show _ *ᵥ w729349 _ = 0 from w690136 w168457 ((c' b).1 q y' a'), ← g, show _ *ᵥ w729349 _ = 0 from hd b q y'' b', sub_zero,
      add_zero]
    exact zero_mem _))
  obtain ⟨hb, r⟩ := r e
  have iso : D.v463352 D' β := ⟨rk.trans h.1, h.2.1, hb⟩
  refine ⟨β, iso, li, e, fun M p => ?_⟩
  obtain ⟨M', p', d, k⟩ := (comm D D' β iso).2 (3 * M) (by omega)
  have d3 : 3 ∣ M' := (Dvd.intro _ rfl).trans d
  refine ⟨M', p', fun x x' q => ?_⟩
  obtain ⟨x₁, w087246, w105579⟩ := r M' p' x (T.wf _ _ _ _ q.choose_spec.1).1
  obtain ⟨γ, g, _, rfl, rfl⟩ := (((m0 D T σ y y' u m).2.2.2 M' x x₁ p' d3 w087246).2 x x' q).1 (v286093.w828154 _ _ rfl)
  obtain ⟨γ', g', f⟩ := k γ g
  obtain ⟨w, n, s⟩ := ((m0 D' T' σ _ _ v m').2.2.2 M' _ _ p' d3 w105579).1 M ((Dvd.intro_left _ rfl).trans d)
  obtain ⟨g1, g2⟩ := ((w229411 D' _).1 γ').1 g'
  rw [← v286093.w555126, mulVec_mulVec, ← w932100, ← f, w932100, ← mulVec_mulVec, v286093.w555126]
  refine ⟨_, ((m0 D' T' σ _ _ w n).2.2.1 γ' (((w229411 D' 3).1 γ').2 ⟨g1, w825642 (Dvd.intro _ rfl) g2⟩)).1, ?_⟩
  rw [← one_mul (v M)]
  exact w587449 (w825642 (Dvd.intro_left _ rfl) g2) s

end w581521.w234091.v747052
