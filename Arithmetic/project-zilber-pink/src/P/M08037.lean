import P.M30047
import P.M31695
import P.M99357
import P.M63646
import P.M95820

set_option autoImplicit false
noncomputable section
namespace w175273.w255866
open w581521 w892357 Matrix w581521.w234091.v747052

theorem w132677 (x : w037870) {D : w063846} {γ : w473129 D.n} (h : γ ∈ D.w499190 1) (U : w508236 D.n) (y : w295602 D.n ℝ) :
    D.w668408 U y ↔ D.w668408 (U.map (w430843 γ).mulVecLin) (v089970 γ y) := by
  have f : ∀ γ ∈ D.w499190 1, ∀ U y, D.w668408 U y → D.w668408 (U.map (w430843 γ).mulVecLin) (v089970 γ y) := fun γ h U y a =>
    let n := (v286093.v159054 x.lv x.w599009 (((x.lv D 1).1 γ).1 h).1 (v286093.w115923 a)).1
    ⟨n.1, n.2.1, v286093.w035153 a.2.2⟩
  have i : w430843 γ⁻¹ * w430843 γ = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
    rw [γ.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _))
  refine ⟨f γ h U y, fun a => ?_⟩
  have := f _ (inv_mem h) _ _ a
  rwa [w234091.w303234, ← Submodule.map_comp, ← mulVecLin_mul, i, mulVecLin_one, Submodule.map_id] at this

theorem w853357 (a : w481439) (x : w037870) (y : w281848) (t : w432984) : w126327 := by
  intro g r B 𝔲 E₂ e₂ 𝔥 G γ δ hδ pd hγ sat
  obtain ⟨m1, w066881, -⟩ := a.l.w055765 g r g r
  obtain ⟨β, w747348, -, w583709⟩ := w066881 1 γ (fun _ => one_mulVec _) hγ
  obtain ⟨w643958, w391106⟩ := w228282.w648601 a.G β 𝔥
  have k : ∀ s, ∀ T ∈ w228282.w982834 g r, w228282.w668408 𝔥 (w228282.w228578 s T) ↔ w228282.w668408 w643958 (w228282.w228578 s (w810138.v089970 γ.1 T)) := fun s T hT => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((w228282.w120770 a.G a.l w747348 w391106).2.2 _ h.1).2.1 h
      rwa [w583709 s ((m1 _ _).1.1 h.1).1 T hT, w228282.v834731] at this
    · have s0 := ((m1 _ _).1.1 h.1).1
      have e := w583709 s s0 T hT
      rw [w228282.v834731] at e
      have := ((w228282.w120770 a.G a.l (w228282.w208700 a.l w747348) (w228282.w066414 β w391106)).2.2 _ h.1).2.1 h
      rwa [← e, w228282.w303234 a.G a.l w747348 ((m1 _ _).1.2 ⟨s0, hT⟩)] at this
  have i := w228282.w208700 a.l hγ
  have k' : ∀ s, ∀ T ∈ w228282.w982834 g r, w228282.w668408 𝔥 (w228282.w228578 s (w810138.v089970 γ⁻¹.1 T)) ↔ w228282.w668408 w643958 (w228282.w228578 s T) := fun s T hT => by
    have := w228282.w303234 a.G a.l i hT
    rw [inv_inv] at this
    rw [k s _ (w228282.w893910 a.G a.l i hT), this]
  obtain ⟨η, h1, -, h2, -⟩ := (t g r B).1 γ hγ δ hδ
  obtain ⟨ε, e⟩ := (y.lp _ _ _ e₂ pd).2.1 1 η
  have ac : ∀ p q, v089970 ε (w234091.v780494 e₂ p q) = w234091.v780494 e₂ p (v089970 η q) := fun p q => by rw [w196064 e, v286093.v834731]
  have l1 : ε ∈ E₂.w499190 1 := Subgroup.subset_closure ⟨⟨fun z => by
    obtain ⟨c, d, rfl⟩ := w738141 e₂ z
    rw [e, w560952, pd.1, pd.1, w832040, w832040, h1.1, Units.val_one, one_mulVec, one_mul, mul_one], Set.Subset.antisymm (by
      rintro _ ⟨z, u, rfl⟩
      obtain ⟨p, q, rfl⟩ := w738141 e₂ z
      rw [ac]
      exact (pd.2.1 _ _).2 (((pd.2.1 p q).1 u).imp_right (v286093.w688049 h1))) fun z u => by
      obtain ⟨p, q, rfl⟩ := w738141 e₂ z
      obtain ⟨q, v, rfl⟩ := h1.2.ge ((pd.2.1 p q).1 u).2
      exact ⟨_, (pd.2.1 p q).2 ⟨((pd.2.1 _ _).1 u).1, v⟩, ac p q⟩⟩, fun _ _ => one_dvd _⟩
  refine ⟨w643958, G.map (w430843 ε).mulVecLin, fun T T' h Z u Z' u' => ?_, fun p z hz => and_congr (k _ _ hz.1) ?_⟩
  · have n := ((m1 _ _).1.1 h.1).2
    exact (k' Z Z' u'.1).1 (sat T _ ((k' T T' n).2 h) Z u _ (((w228282.w120770 a.G a.l i ((a.l.w207139 g r _
      ((a.l.w051665 g r).2.2.1 _ i).1).2.1 𝔲)).2.2 T' n).2.2.1.le ⟨Z', u', rfl⟩))
  · rw [w132677 x l1, ac, (h2 z hz).2]
end w175273.w255866
