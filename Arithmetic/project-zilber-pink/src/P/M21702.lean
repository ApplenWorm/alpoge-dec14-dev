import P.M22660

set_option autoImplicit false
noncomputable section
namespace w228282.w882381
open w810138 w228282.C Filter Topology MvPolynomial Matrix
open w810138.F (w357546 v343061)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : w486896) (l : w326116) (f : w920562) {𝒯 : Finset (Finset (w529675 g M))} (b : w521616 g r M 𝒯) {𝔩 : Lie (g + r)} {T : w300491 (g + r)}
include f in
theorem w513605 {D Φ Ξ} (h : w225557 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w u =>
  w341602 f.hB1 (fun i j => h.w464246 i j w u) (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1 M
include f b in
theorem w729444 {D Φ Ξ} (h : w225557 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ c, co M (Φ w) c ≠ 0 →
    Function.Injective (fderiv ℂ (fun w => v343061 (co M) c (Φ w)) w) := fun w z c h0 => by
  have mem : ∀ w ∈ D, Φ w ∈ w982834 g r := fun w u => (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1
  have w464246 := w513605 (M := M) f h w z
  refine (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan w z).1 y ?_
  have L : HasDerivAt (fun t : ℂ => w + t • y) y 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add w
  have e0 : w = w + (0 : ℂ) • y := by simp
  have ev := (show Tendsto (fun t : ℂ => w + t • y) (𝓝 0) (𝓝 w) by simpa using L.continuousAt.tendsto).eventually
    (Eventually.and (h.op.1.mem_nhds z) ((w464246 c).continuousAt.eventually_ne h0))
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.w464246 i j w z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  have d2 := (differentiableAt_pi.2 fun i => ((w464246 i).div (w464246 c) h0).differentiableAt :
    DifferentiableAt ℂ (fun w => v343061 (co M) c (Φ w)) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) w y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (w + t • y)) i) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) i) 0) 0 := fun i => by
    have u : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm (Φ w)) :=
      (((f.hB1 g r).1 _ (mem w z)).2.2.1 _).differentiableAt
    have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm (Φ w) + t • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm (Φ w))
    exact (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, ← e0]; rfl)).congr_deriv
      (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine b.w729444 _ (mem w z) (Matrix.of Δ) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) c) 0 / co M (Φ w) c) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t u => (mem _ u.1).1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c)).congr_of_eventuallyEq (ev.mono fun t u => (div_mul_cancel₀ _ u.2).symm))]
    simp only [Function.comp, ← e0, v343061, Pi.zero_apply]
    ring
include G l b in
theorem w115587 (n : w496948 𝔩 T) (w665339 : ∀ {K}, K ⊆ w982834 g r → IsCompact K → {Z | (∃ γ, w419489 γ ∧ Z = v089970 γ.1 '' v460018 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite)
    {x c} (m : x ∈ w982834 g r) (h0 : co M x c ≠ 0) : ∃ K ⊆ w982834 g r ∩ w059429 (w457624 g r M) (v460018 𝔩 T), IsCompact K ∧
    ∀ᶠ u in 𝓝 (v343061 (co M) c x), ∀ z ∈ v460018 𝔩 T, co M z c ≠ 0 → v343061 (co M) c z = u → ∃ p ∈ K, w478944 (co M p) (co M z) := by
  obtain ⟨⟨U, hU, xU⟩, w296434⟩ := b.off x m
  choose cc hc using w296434
  have o : ∀ i, co M x i ≠ 0 → ∀ᶠ u in 𝓝 (v343061 (co M) c x), u i ≠ 0 := fun i h =>
    (continuous_apply i).continuousAt.eventually_ne (div_ne_zero h h0)
  obtain ⟨K, K1, K2, w513889⟩ := local_compact_nhds (((eventually_all_finset U).2 fun i h => o _ (Finset.prod_ne_zero_iff.1 xU i h)).and
    (eventually_all.2 fun i => o _ (hc i)))
  obtain ⟨K', s1, s2, w624511⟩ := b.proper K w513889 fun y h => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 (K2 h).1⟩, fun o => ⟨_, (K2 h).2 o⟩⟩
  refine ⟨⋃ Z ∈ {Z | (∃ γ ∈ w457624 g r M, Z = v089970 γ.1 '' v460018 𝔩 T) ∧ (Z ∩ K').Nonempty}, K' ∩ closure Z, Set.iUnion₂_subset ?_,
    Set.Finite.isCompact_biUnion ((w665339 s1 s2).subset fun _ h => ⟨h.1.imp fun _ u => ⟨w822929 l u.1, u.2⟩, h.2⟩) fun _ _ =>
      s2.inter_right isClosed_closure, Eventually.mono K1 ?_⟩
  · rintro _ ⟨⟨γ, u, rfl⟩, -⟩ y ⟨w223984, y2⟩
    obtain ⟨𝔪, e⟩ := w648601 G γ 𝔩
    have t := (w120770 G l (w822929 l u) e).2.2 T n.1
    obtain ⟨z, w617143, w020316⟩ := t.2.2.1.ge ((l.w077218 g r _ _ (t.1 n)).2.2.1 y (s1 w223984) (t.2.2.1 ▸ y2))
    exact ⟨s1 w223984, γ, u, z, w617143, w020316.symm⟩
  rintro _ h z hz - rfl
  obtain ⟨γ, u, p, hp, rfl⟩ := w624511 z hz.1 (co M z c)⁻¹ (Set.mem_of_eq_of_mem (funext fun i => (div_eq_inv_mul _ _).symm) h)
  have : p ∈ v089970 γ⁻¹.1 '' v460018 𝔩 T := ⟨_, hz, w303234 G l (w822929 l u) (s1 hp)⟩
  exact ⟨p, Set.mem_biUnion ⟨⟨_, inv_mem u, rfl⟩, p, this, hp⟩ ⟨hp, subset_closure this⟩, ((b.mem γ).1 u).2 p (s1 hp)⟩
theorem v892529 {A κ : Type} (θ : A → κ → ℂ) (x : κ → ℂ) {P : MvPolynomial (κ × κ) ℂ} {k} (h : P.IsHomogeneous k) :
    (fun y => eval (fun k => θ y k.1 * x k.2) P) ∈ w357546 θ :=
  ⟨_, _, h.aeval (fun k => X k.1 * C (x k.2)) fun k => (isHomogeneous_X ℂ k.1).mul (isHomogeneous_C _ _), fun _ => trivial,
    funext fun y => RingHom.congr_fun (g := (eval (θ y)).comp (aeval fun k : κ × κ => X k.1 * C (x k.2) : _ →ₐ[ℂ] _).toRingHom)
      (ringHom_ext (by simp) (by simp)) P⟩
include l f in
theorem w511153 (g : ℕ) : w143928 fun M => ∀ r (𝔩 : Lie (g + r)) T, w496948 𝔩 T → ∃ s, ∀ z ∈ w982834 g r,
    (∀ f ∈ w357546 (co M), (∀ y ∈ v460018 𝔩 T, f y = 0) → f z = 0) → ∃ δ : w467740 (g + r), (w496948 𝔩 (v089970 δ.1 s) ∧ w457948 𝔩 (v089970 δ.1 s) = w457948 𝔩 T) ∧
      ∃ γ ∈ w457624 g r M, v089970 γ.1 z ∈ v460018 𝔩 (v089970 δ.1 s) := w143928.mono (f.w091004 g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.w556812 g r).2.1
  have m := (q T n.1).1.w682124 l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : v482476 g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.w862524 g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, w087246, w105579⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, w915672⟩ := (w105579 z hz s s2.1).1 fun P hP => (w087246 P hP).2.elim fun k hk =>
    h _ (v892529 (co M) (co M s) hk) fun y hy => (w105579 y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [v834731, v834731]
      exact ⟨m.w784722.1 (w208748 le T hy), s2, ((l.w077218 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.w077218 g r 𝔩 _ ((((l.w556812 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.w731507 l).trans inf_le_right))).2.1 _ w915672
  have e := (l.w536013 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 w915672 c2).2.1
  rw [s2.w796677 l c2, m.w796677 l c1, ← (l.w536013 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (w529582 𝔩 c1.1)⟩
end w228282.w882381
