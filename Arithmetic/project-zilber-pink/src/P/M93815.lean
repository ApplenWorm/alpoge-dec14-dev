import P.M03690
import P.M13361

set_option autoImplicit false
noncomputable section
namespace w175273.w323815
open w581521 w892357 Filter Topology Matrix w175273.L
open w810138 (w300491)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w478496 {D E : w063846} {f : Fin D.n → Fin E.n} (h : w175273.L.w529675 E D f) {u : w295602 E.n ℝ} (hy : u ∘ f ∈ D.X) (m : E.w668408 (E.v804134 u) u)
    (cm : E.w296332 u) : D.w296332 (u ∘ f) := by
  have w085426 : ∀ a ∈ (E.v804134 u).map (LinearMap.funLeft ℚ ℚ f), ∀ b ∈ (E.v804134 u).map (LinearMap.funLeft ℚ ℚ f), ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    have : ad E.L ℚ a *ᵥ b = 0 := (Submodule.mem_bot ℚ).1 (cm.2.le (Submodule.subset_span ⟨a, p, b, q, rfl⟩))
    exact (h ℚ a b).symm.trans (by rw [this]; rfl)
  have le : D.v804134 (u ∘ f) ≤ (E.v804134 u).map (LinearMap.funLeft ℚ ℚ f) := sInf_le ⟨fun a p b q => by rw [w085426 a p b q]; exact zero_mem _,
    w954870.1 (w581521.L.w156905.2 (Submodule.le_comap_map _ _) m.2.2)⟩
  exact ⟨hy, le_bot_iff.1 (Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact w085426 a (le p) b (le q)))⟩
theorem w292309 (B : w892357 g) : ∃ ψ : w295602 B.w878712.n ℝ → w300491 g, ∀ τ ∈ w810138.w499241 g, ψ (B.π τ) = τ ∧ ContinuousAt ψ (B.π τ) := by
  obtain ⟨C, c, e⟩ : ∃ C : w295602 B.w878712.n ℝ → w810138.v460876 g ℝ, Continuous C ∧ ∀ τ ∈ w810138.w499241 g, C (B.π τ) = w810138.w040329 τ :=
    ⟨fun y => (2 : ℝ) • ∑ i, y i • w810138.toR (B.ρ (Pi.single i 1)), by fun_prop, fun τ h => (B.w979631.2.2.2.2.2 τ h).symm⟩
  refine ⟨fun y => ((C y).toBlocks₁₁ * (C y).toBlocks₂₁⁻¹).map Complex.ofReal + Complex.I • ((C y).toBlocks₂₁⁻¹).map Complex.ofReal,
    fun τ h => ?_⟩
  have d : IsUnit (τ.map Complex.im).det := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  constructor
  · simp only [e τ h, w810138.w040329, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ d,
      nonsing_inv_mul_cancel_right _ _ d]
    ext i j
    exact (congrArg (_ + ·) (mul_comm _ _)).trans (Complex.re_add_im (τ i j))
  have c1 : Continuous fun y => (C y).toBlocks₁₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have c2 : Continuous fun y => (C y).toBlocks₂₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have w915672 : ContinuousAt (fun y => (C y).toBlocks₂₁⁻¹) (B.π τ) := (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv', e τ h, w810138.w040329, toBlocks_fromBlocks₂₁]
    exact continuousAt_inv₀ (isUnit_nonsing_inv_det _ d).ne_zero)).comp (f := fun y => (C y).toBlocks₂₁) c2.continuousAt
  have k : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map Complex.ofReal := continuous_id.matrix_map Complex.continuous_ofReal
  have := (k.continuousAt.comp (c1.continuousAt.mul w915672)).add ((k.continuousAt.comp w915672).const_smul Complex.I)
  exact this
section
open w810138 w228282 w228282.C
theorem w732481 (G : w486896) (l : w326116) {T : w300491 (g + r)} (h : T ∈ w982834 g r) :
    ∃ V S, T = v749107 (v918804 T) V S ∧ ∀ τ, w810138.w668408 (w810138.v804134 (v918804 T)) τ → w228282.w668408 (w228282.v804134 T) (v749107 τ V S) := by
  obtain ⟨v₀, s₀, w419095, hw⟩ := (l.w717386 g r T h).1
  obtain ⟨m₁, -, mul⟩ := (l.w751528 g r T h).2.2.2 _ (w679962 l v₀ w419095)
  have pβ := w679962 l (-v₀) w419095.neg
  have e := mul _ pβ
  rw [(((l.w051665 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show v453658 (1 * 1) _ _ = v453658 1 (0 : w772616 g r ℚ) 0 by simp [w228282.w601501],
    ((l.w051665 g r).1 ℚ).2.1, ((G.f.w586532 _).2.2.1 T).1] at e
  generalize w913766 (v453658 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.w556812 g r).2.2 T₁ m₁).1
  obtain ⟨w881442, -, eq, -⟩ := (l.w717386 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, a1, a2⟩ := ((l.w717386 g r T₁ m₁).2.1 _ _ _ w881442).1.1 (eq hw ▸ am)
  have up := (w270377 l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, w796195, -⟩ := (l.w176739 g r).1 T₁ m₁
  rw [← e1, w828416 G l _ w419095.neg (τ := v918804 T₁) m₁.2 _ w796195] at e
  have w368920 : v918804 T = v918804 T₁ := (congrArg v918804 e).trans (w405555 _ _ _)
  rw [w368920]
  refine ⟨_, _, e, fun τ hτ => ?_⟩
  obtain ⟨m₂, -, e2, w694113, -⟩ := (l.w176739 g r).2.1 τ hτ.1 (w340883 T₁) _ w796195
  rw [← w828416 G l _ w419095.neg hτ.1 _ w796195]
  refine up _ (eq hw ▸ ((l.w717386 g r _ m₂).2.1 _ _ _ w881442).1.2 ?_)
  rw [w405555, e2, w694113, (l.w717386 g r T₁ m₁).2.2.2 hw]
  exact ⟨hτ, a1, a2⟩
end
theorem w338218 (a : w481439) (y : w037870) (d : w262357) : w882513 := fun g r B M c 𝒯 hg l x h => by
  obtain ⟨ψ, hψ⟩ := w292309 B
  obtain ⟨V, S, e, li⟩ := w732481 a.G a.l h.1.1
  have am : ∀ D : w063846, ∀ u ∈ D.X, D.w668408 (D.v804134 u) u := fun D u m => (y.w924829 D ⊥ u (w536226 m)).2.2.2.2.1
  have t0 : w228282.v918804 x.1 ∈ w810138.w499241 g := h.1.1.2
  let f : w295602 B.E.n ℝ → B.P r := fun u => (w228282.v749107 (ψ (u ∘ (B.e ∘ .inl))) V S, u ∘ (B.e ∘ .inr))
  have fx : x = f (B.v687841 x) := Prod.ext (by simp only [f]; rwa [w775123, (hψ _ t0).1]) (w349374 _ _).symm
  have cf : ContinuousAt f (B.v687841 x) := ((a.l.w176739 g r).2.2.2.2.2.1.continuousAt.comp
    (f := fun u : w295602 B.E.n ℝ => (ψ (u ∘ (B.e ∘ .inl)), V, S)) (((hψ _ t0).2.comp_of_eq (f := fun u : w295602 B.E.n ℝ => u ∘ (B.e ∘ .inl))
      (continuous_pi fun _ => continuous_apply _).continuousAt w775123).prodMk continuousAt_const)).prodMk
    (continuous_pi fun _ => continuous_apply _).continuousAt
  refine closure_closure.le (Set.mem_of_eq_of_mem fx
    (cf.continuousWithinAt.mem_closure ((y.w059456 B.E).2.2 _ _ (am _ _ h.2.1)) ?_))
  rintro u ⟨hu, cm⟩
  obtain ⟨u1, w780697, rfl⟩ := w738141 B.e u
  obtain ⟨m1, w066881⟩ := (B.w938532.2.1 _ _).1 hu.1
  have c1 := w478496 (w578466 B.w938532) (by rwa [w578995]) (am _ _ hu.1) cm
  have c2 := w478496 (w075962 B.w938532) (by rwa [w349374]) (am _ _ hu.1) cm
  rw [w578995] at c1
  rw [w349374] at c2
  have a0 := ((a.G.f.w613409 g).2.2.2.2 _ t0).1
  obtain ⟨d1, d2⟩ := (d g _ _ _ B.w979631).2 _ t0
  have w := w954870.1 (w581521.L.w156905.2 ((w578466 B.w938532).v804134 (y := B.v687841 x) (w775123 (x := x) ▸ w760036 h.1.1)) hu.2)
  rw [Pi.sub_comp, w775123, w578995, d1] at w
  obtain ⟨τ, w', rfl⟩ := (Set.ext_iff.1 (d2 _ a0.2.1).2.1 u1).2 ⟨m1, w⟩
  have w464246 := (li τ ⟨w'.1, a0.2.1, by simpa using add_mem w'.2 a0.2.2⟩).up (h.1.w731507 a.l) h.1.2.1
  have am' := ((a.l.w556812 g r).2.2 _ w464246.1).1
  have w419095 : w228282.w642562.w886607 (⊥ : w228282.Sub r) := fun S u => by rw [(Submodule.mem_bot ℚ).1 u]; exact isSymm_zero
  have nm := w015639 (B := B) a d ((w676723 a w419095 w464246.1).w831843 a.l)
  rw [w675808 a d w419095 w464246.1, w228282.C.w405555] at nm
  have q := ((y.w497427 _ ⊥ _ (w536226 m1)).2.1 _ nm.1 (w208748 bot_le)).2 ((((y.w059456 _).2.1 _ m1).1 c1).le.trans (Nat.zero_le _))
  simp only [f, w578995, w349374, (hψ τ w'.1).1]
  refine map_mem_closure (f := fun T => ((T, w780697) : B.P r)) (continuous_id.prodMk continuous_const) (a.b.w673660 g r M c 𝒯 hg _ _ am')
    fun T hT => ⟨⟨h.1.w784722.2 ((am'.w784722.1 hT.1).up (w464246.w731507 a.l) h.1.2.1), ?_⟩, hT.2, c2⟩
  have k := (q.ge (nm.2.2 T (w228282.w208748 le_sup_left _ hT.1))).2
  rw [w058938, Submodule.mem_bot, sub_eq_zero] at k
  show w234091.v780494 B.e (B.π (w228282.v918804 T)) w780697 ∈ _
  rw [k]
  exact w208748 (show B.E.v804134 (B.v687841 x) ≤ l.2 from sInf_le ⟨h.2.2.1, h.2.2.2⟩) hu
end w175273.w323815
