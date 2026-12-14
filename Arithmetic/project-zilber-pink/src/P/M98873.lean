import P.M95768

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)

variable {D : w063846}

theorem w987861 {u u' : ℕ → w427199 D.n ℤ} (h : w696482 D u u') : w696482 D u' u :=
  ⟨fun N N' a b => (h.w555095 N N' a b).symm, fun N a x => (h.w059037 N a x).symm, fun N a => (h.inv N a).symm⟩

theorem w684541 {t z : w295602 D.n ℚ} : z ∈ D.w481399 (Submodule.span ℚ {t}) ↔ ad D.L ℚ z *ᵥ t = 0 := by
  rw [w860166, w605519, neg_eq_zero]
  refine ⟨fun h => h t (Submodule.mem_span_singleton_self t), fun h x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [w758509, smul_mulVec, h, smul_zero]

theorem w272053 (a b : w295602 D.n ℤ) : v027078 D (w684624 a) (w684624 b) = (v027078 D a b : ℤ) := by
  simp [v027078, w684624, w825663, mulVec, dotProduct]

theorem v405800 (c2 : F.w171972) (m0 : v132643) (k : K) (w265582 : w692049) (c1 : v739701) (w130284 : w825489) (pc : w516496) (w088828 : w424230) (w654577 : w706953) : w074002 := by
  intro D C σ y u U t y₁ m w109547 hw p
  obtain ⟨U', -, a1, a2, -, a3⟩ := w130284 D (w964141 C) σ y y u U (c1 D C) m w109547
  obtain ⟨u', w413722, -⟩ := (m0 D (w964141 C) σ y y u m).1
  have w144888 := w654577 D C σ y u U m w109547
  obtain rfl : U = U' := by
    have b := (k D u u' w413722 _ _ ((k D u u' w413722 U U' a1).2.1 U U w144888).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x, hx, v, mv, w560602⟩ := a3 y₁ hw
  have w321856 : v743419 v U U := fun N hN a ha => by
    obtain ⟨γ, hγ, e1, e2⟩ := w560602 N hN
    obtain ⟨b, hb, w694113⟩ := w144888 N hN a ha
    refine ⟨γ.1 *ᵥ b, (c2 D U y γ hγ w109547 e1).1.le ⟨_, hb, (v286093.w680328 _ _).symm⟩, fun i => ?_⟩
    rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
    refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
    · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
    · exact Finset.dvd_sum fun j _ => (w694113 j).mul_left _
  obtain ⟨v', w454046, -⟩ := (m0 D (w964141 C) σ y₁ x v mv).1
  obtain ⟨l1, w079641, -⟩ := w265582 D v v' w454046
  have hd := fun a h => w088828 D (w964141 C) σ y₁ x v a (pc D D C C) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (w567354 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', x, v, hx, mv, ⟨(l1 _ _ lt).2.2.2.1 U U w321856 p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : v743419 v (Submodule.span ℚ {w684624 t}) (Submodule.span ℚ {w684624 t'}) := w079641 _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (w987861 w454046) _ _ ((k D v' v (w987861 w454046) U U ((k D v v' w454046 U U w321856).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' w454046 _ _ d1).2.2.2.1).1).1
    have d3 : v743419 v (U ⊓ D.w481399 (Submodule.span ℚ {w684624 t})) (U ⊓ D.w481399 (Submodule.span ℚ {w684624 t'}) ⊓ D.w481399 (D.v804134 x)) :=
      w079641 _ _ fun b hb => by
        have e := w684541.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 U U w321856 hb.1, w684541.2 ?_⟩, (w154488 hx.1).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have w485701 := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' w454046 _ _ d3).1)
    exact (w154488 hx.1).1 (w485701.ge ⟨ha, w684541.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [w272053, w272053] at this
    exact_mod_cast this.symm

end w581521.w234091.w566471
