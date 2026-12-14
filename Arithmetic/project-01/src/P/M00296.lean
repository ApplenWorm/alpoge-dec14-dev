import P.M55950
import P.M82539
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w736679
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555 w901613.W
open w955610 (v343061 v159054 w001567)
open w901613.w885523 (w231743 w366016 w219229 Lift w703009 w854589 w028416)
noncomputable section

theorem v455516 {κ W : Type} [Field κ] [Field W] [Algebra κ W] {Ψ : W →ₐ[κ] W} {w y : Fin 2 → W} {c : W} (c0 : c ≠ 0)
    (h : Ψ ∘ w = c • y) : Ψ (w 0 / w 1) = y 0 / y 1 :=
  (map_div₀ Ψ _ _).trans ((congrArg₂ (· / ·) (congrFun h 0) (congrFun h 1)).trans (mul_div_mul_left _ _ c0))

theorem w729482 : w779884 := by
  intro _ w448229 w552296 base w609940 root κ Ω _ _ _ _ _ _ f d2 kt w453836 b m ι q φ n w884758 g ⟨M₀, h0, h3⟩
  haveI := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  haveI := v417229 g.w884758
  choose φ' hφ using fun j => v388482 (φ j) (g.w350050 j)
  obtain rfl := _root_.funext hφ
  obtain ⟨W, _, _, _, w, hw⟩ := w955610.D.v779970 (k := Ω) (ι := Fin 2) Ideal.isPrime_bot
  replace hw : AlgebraicIndependent Ω w := (RingHom.injective_iff_ker_eq_bot _).2 hw
  letI : Algebra κ W := ((algebraMap Ω W).comp (algebraMap κ Ω)).toAlgebra
  haveI : IsScalarTower κ Ω W := .of_algebraMap_eq' rfl
  haveI := charZero_of_injective_algebraMap (algebraMap Ω W).injective
  obtain ⟨t, ht⟩ : ∃ t : Fin 2 → W, t = (v957874 M₀ h0).v987712 w := ⟨_, rfl⟩
  have it : AlgebraicIndependent Ω t := ht ▸ w437624 _ hw
  have K := v233583 w448229 w453836.subtype g.w102136 h0 h3 hw ht
  have p0 := (g.w102136.pr 0).2
  have mem : v251885 f b (map (algebraMap Ω W) (q 0)) := w258576 (w051531 w448229 (IsScalarTower.toAlgHom κ Ω W) g.w102136)
  have ev : eval (v749107 (ι 0) t) (map (algebraMap Ω W) (q 0)) = 0 :=
    (eval_map _ _ _).trans ((w795709 t _).symm.trans (by rw [p0.on, map_zero]))
  have w899098 : AlgebraicIndependent κ (v749107 (ι 0) t) := algebraicIndependent_iff.2 fun G e => g.gen G (w377413 p0
    (it.eq_zero_of_aeval_eq_zero _ ((w795709 t _).trans ((aeval_map_algebraMap Ω _ G).trans e))))
  have w322294 : ∀ (L : Type) [Field L] [Algebra Ω L] (s : Fin 2 → L), v749107 (fun i => (v957874 M₀ h0).pull (ι 0 i)) s =
    v749107 (ι 0) ((v957874 M₀ h0).v987712 s) := fun L _ _ s => _root_.funext fun i => (v957874 M₀ h0).w506261 s _
  have co := fun l Ψ a ψ c => w255345 (f := f) (l := l) (Ψ := Ψ) (ψ := ψ) (c := c)
    (fun i => (v957874 M₀ h0).w295335 (p0.hom.1 i)) (Nat.mul_pos one_pos p0.v585129) hw a
  rw [w322294, ← ht] at co
  generalize v749107 (ι 0) t = x at K ev w899098 co
  generalize map (algebraMap Ω W) (q 0) = Q at K mem ev
  obtain ⟨Φ, hΦ⟩ := w955610.D.v905798 (k := κ) (y := x) (y' := f.v987712 x) (((RingHom.injective_iff_ker_eq_bot _).1 w899098).trans
    ((RingHom.injective_iff_ker_eq_bot _).1 (w437624 f w899098)).symm)
  have am : ∀ (σ : W →ₐ[κ] W) (G : v838904 κ 2), σ ∘ G.v987712 x = G.v987712 (σ ∘ x) := fun σ G =>
    _root_.funext fun _ => comp_aeval_apply _ _ _
  have w857491 : ∀ l, ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) ∘ x = (f.pow l).v987712 x := fun l => by
    induction l with
    | zero => exact (f.w529610 0 x).symm
    | succ l ih => rw [v838904.w482122, v838904.w755973, ← ih, ← am, ← hΦ, pow_succ]; rfl
  obtain ⟨w247127, w187560⟩ := w552296 κ W f d2 b x w899098
  obtain ⟨l, w702372, hl⟩ := w187560 Φ (congrFun hΦ) Φ.bijective
  have hx := w857491 l
  have hq : Q ∣ up W (f.pow l) (v182749 _ Q) := (hl Q mem ev).1
  generalize ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) = Ψ at hx hq
  have x0 := w899098.ne_zero 0
  obtain ⟨U, fin, K0⟩ := K 0
  replace K0 := fun (σ : W →ₐ[κ] W) (h : ∀ a ∈ v343061 x ∪ v325187 Q, σ a = a) => K0 σ (σ (x 0) / x 0)
    (div_ne_zero ((_root_.map_ne_zero σ).2 x0) x0) (_root_.funext fun i => by
      rw [f.w529610, Function.iterate_zero_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
        ← h _ (.inl ⟨i, 0, rfl⟩), ← map_mul, mul_div_cancel₀ _ x0]; rfl)
    ((w270837 σ mem.1.ne_zero fun c e => h c (.inr e)).elim fun c e => by rw [w972818, e.2]; exact dvd_mul_left _ _)
  have w109143 : w 0 / w 1 ∈ v510590 κ (v343061 x) := w799273 (Set.union_subset (w509514 _) fun c e => w571802.2 ((w247127 Q mem ev).1 c e))
    (w571802.2 (w611619 (fin.subset (by
      rintro _ ⟨σ, rfl⟩
      exact (K0 (σ.restrictScalars κ).toAlgHom fun c e => σ.commutes ⟨c, subset_adjoin _ _ e⟩).1))))
  obtain ⟨-, w743383, -, c₀, z₀, k₀⟩ := K0 (.id κ W) fun _ _ => rfl
  obtain ⟨_, -, K1⟩ := K l
  obtain ⟨-, w700772, d₁, c₁, z₁, k₁⟩ := K1 Ψ 1 one_ne_zero (hx.trans (one_smul _ _).symm) hq
  obtain ⟨_, -, K2⟩ := K (l + l)
  obtain ⟨-, w938284, -, c₂, z₂, k₂⟩ := K2 (Ψ.comp Ψ) 1 one_ne_zero (by
    rw [one_smul, v838904.v655958, v838904.w755973, ← hx, ← am, ← hx]; rfl) (by
    have := map_dvd (v182749 Ψ) hq
    rw [w413191, MvPolynomial.map_map] at this
    rw [v838904.v655958, w832352]
    exact hq.trans (map_dvd _ this))
  have dl : 2 ≤ (f.pow l).d := f.w302535 l ▸ d2.trans (Nat.le_self_pow w702372.ne' _)
  have w753228 : Transcendental κ (w 0 / w 1) := (w568142 hw).of_tower_top κ
  obtain ⟨L, _, _, _, j, x, ψ, rfl, li, hj, sj⟩ := v243971 (f.pow l) w899098 hx
  obtain ⟨u, hu⟩ := sj (w799273 (w450001 _) w109143)
  have w960111 : u ∈ v510590 κ (v343061 x) := (w844588 j).1 (by rwa [w341765, hu])
  have w663818 : Transcendental κ u := fun h => w753228 (hu ▸ h.algHom j)
  by_cases h : ψ u ∈ v510590 κ {u}
  · obtain ⟨θ, c, e1, e2⟩ := w566004 (κ := κ) hw ((v957874 M₀ h0).v115946 (v817012 w453836.subtype w700772)) (by
      have := (w844588 j).2 h
      rwa [Set.image_singleton, hj, hu, v455516 z₁ k₁, ht, ← v838904.w755973] at this)
    obtain ⟨R, r1, r2, w080042⟩ := co l Ψ hx θ (c / c₁) (by
      rw [e2, k₁, v838904.w755973, ← ht, smul_smul, div_mul_cancel₀ _ z₁]) w702372 (dl.trans_eq (e1.trans ((one_mul _).trans d₁)).symm)
      fun y => by
        rw [← hu, w908379, w908379]
        exact base κ L (f.pow l) dl x ψ u ⟨li, w571802.1 w960111, w663818, w571802.1 h⟩ y
    have z := g.fx l θ R M₀⁻¹ r1 (isUnit_nonsing_inv_det _ h0.isUnit).ne_zero fun s => by
      have := r2 (M₀⁻¹ *ᵥ s)
      rwa [w322294, w733088, mulVec_mulVec, mul_nonsing_inv _ h0.isUnit, one_mulVec] at this
    exact (w397032 w753228 (w799273 (w450001 _) w109143) fun y => w080042 y fun s P hP => by rw [z P hP, map_zero]).elim
  have x0 := li.ind.ne_zero 0
  refine root κ _ kt f.d _ l f.F (f.pow l).F w884758 ⟨d2, f.hom, f.w721993⟩ w702372 (_root_.funext (f.w529610 l))
    (w609940 κ _ (Fin 2) L kt _ _ x ψ ![ψ u, u] w884758 ⟨dl, (f.pow l).hom, (f.pow l).w721993⟩ li (fun r hr => ?_)
      (w372124 j (w715738 it w453836.subtype g.w715738 ?_)))
  · rw [range_cons, range_cons_empty, Set.singleton_union]
    refine w571802.1 (v224196 (mt w654703.1 w663818) h (Set.Subset.trans ?_ (w799273 (w452341 x0))))
    rintro _ (rfl | rfl | rfl)
    exacts [w509514 _ hr, w799273 (w221474 (f.pow l) x0) (by
      have := (w844588 ψ).2 w960111
      rwa [w341765, show ψ ∘ x = (f.pow l).v987712 x from _root_.funext li.app] at this), w960111]
  · have e1 : j (ψ u) = _ := (hj u).trans ((congrArg Ψ hu).trans (v455516 z₁ k₁))
    exact Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨⟨w700772, e1⟩, w743383, hu.trans (v455516 z₀ k₀)⟩, Fin.forall_fin_two.2
      ⟨⟨w938284, (hj _).trans ((congrArg Ψ ((hj u).trans (congrArg Ψ hu))).trans (v455516 z₂ k₂))⟩, w700772, e1⟩⟩

end
end w901613.w736679
