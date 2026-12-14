import P.M33790

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.v129527
open w581521 w581521.w063846 w581521.w240050 w581521.w240050.w298079 Matrix Complex Filter Topology
open w810138 (w478944)
open w964983 (v930430 w379299)
open w964983.P (w350410)
open v783488.w851393 (w206181)

section
variable {D : w063846} {K : w151962 D} (H : w947202) {k w r M : ℕ} {θ θ' θ₂ : w295602 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : w295602 D.n ℝ → w295602 D.n ℝ} {J J₂ f f' : w585939 D}
  {x y : w295602 D.n ℝ} {z z' : ℂ × w295602 D.n ℂ} {ξ : w295602 D.n ℂ} {d d₂ : w773707 D} {g e : w427199 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : w473129 D.n}
theorem w976354 (li : w013658) (Λ : w427199 r ℂ) {O : ValuationSubring ℂ} {π : ℂ} (p0 : π ≠ 0) (p1 : O.valuation π < 1)
    (s : ⊤ ≤ Submodule.span ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}) :
    (∀ (f : _ → ℂ) a, AnalyticAt ℂ f 0 → f 0 ≠ 0 → (∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) → ∀ᶠ v in 𝓝 0, f v = f 0) ∧
      ∀ Φ, AnalyticAt ℂ Φ 0 → (∀ᶠ v in 𝓝 0, Φ (Λ *ᵥ v) = Λ *ᵥ Φ v) → ∃ L : w295602 r ℂ →L[ℂ] w295602 r ℂ, Φ =ᶠ[𝓝 0] L := by
  obtain ⟨t, t1, t2, w823203⟩ := exists_linearIndependent ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}
  let b₀ := Module.Basis.mk w823203 (by rwa [Subtype.range_coe, t2])
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin r) ℂ (w295602 r ℂ), ∀ i, b i ∈ t := ⟨b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ _)), by simp [b₀]⟩
  choose l l1 w079641 using fun i => t1 (hb i)
  let T := b.equivFunL
  have e : ∀ v, T.symm (l * v) = Λ *ᵥ T.symm v := fun v => by
    refine (b.equivFun_symm_apply _).trans (.trans ?_ (congrArg _ (b.equivFun_symm_apply v).symm))
    simp [mulVec_sum, mulVec_smul, w079641, smul_smul, mul_comm]
  have z : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' _ _ (map_zero _)
  have k := fun (f : _ → ℂ) a (u : AnalyticAt ℂ f 0) (v : ∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) => li r l (f ∘ T.symm) O π a p0 p1 l1
    (u.comp_of_eq (T.symm.analyticAt 0) (map_zero _)) (((T.symm.continuous.tendsto' _ _ (map_zero _)).eventually v).mono fun v m =>
      (congrArg f (e v)).trans m)
  refine ⟨fun f a u n v => (z.eventually ((k f a u v).1 ?_)).mono fun v m => by simpa using m, fun Φ u v => ⟨T.symm.toContinuousLinearMap ∘L
    .pi (fun i => fderiv ℂ ((fun v => T (Φ v) i) ∘ T.symm) 0) ∘L T.toContinuousLinearMap, (z.eventually (eventually_all.2 fun i =>
      (k (fun v => T (Φ v) i) (l i) (analyticAt_pi_iff.1 ((T.analyticAt _).comp u) i) (v.mono fun v m => ?_)).2 (l1 i))).mono fun v m =>
        T.eq_symm_apply.2 (funext fun i => by simpa using m i)⟩⟩
  · simpa [n] using v.self_of_nhds.symm
  · rw [m, ← T.symm_apply_apply (Φ v), ← e, T.apply_symm_apply, T.apply_symm_apply]; rfl
theorem v722287 (a : w379299 D g) : g.map ofReal * g⁻¹.map ofReal = 1 := by rw [← v888293, mul_nonsing_inv g a.1.1]; simp
theorem w623267 {κ : Type} {j a : ℕ} {u : _ → κ → ℂ} (a0 : 0 < a) (p : w309431 D (fun z => σ z = z) j θ (w644741 D a u)) (hx : x ∈ D.X) (hy : y ∈ D.X)
    (n : u x ≠ 0) : w478944 (σ ∘ θ y) (θ x) → w478944 (σ ∘ u y) (u x) := fun ⟨s, _, e⟩ => by
  obtain ⟨t, P, t0, p⟩ := p
  refine w070321 (t := t * s ^ j / σ t) a0 n fun I => ((p I).2.2 x hx).trans ?_
  have := (map_prod σ _ _).symm.trans ((congrArg σ ((p I).2.2 y hy)).trans ((map_mul _ _ _).trans
    (congrArg _ (MvPolynomial.map_eval (σ : ℂ →+* ℂ) _ _))))
  rw [show MvPolynomial.map _ (P I) = P I from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p I).2.1 m)] at this
  erw [this, e, ← hom (p I).1, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero σ).2 t0)]
  rfl
theorem w391493 {κ : Type} {a : ℕ} {u u' : _ → κ → ℂ} (j : K.w031389 d k u u') : K.w031389 d (k * a) (w644741 D a u) (w644741 D a u') := fun I => by
  simpa [w644741] using w856074 K d j (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ (I l))
include H
theorem w562150 {κ : Type} {j : ℕ} {u : _ → κ → ℂ} (h : K.w031389 d k θ θ') (e : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ θ' y = J y • θ (ψ y))
    (p : w309431 D (fun z => d.σ z = z) j θ u) : ∃ t : ℂ, t ≠ 0 ∧ K.w031389 d (k * j) u fun y i => t * J y ^ j * u (ψ y) i := by
  obtain ⟨t, P, t0, p⟩ := p
  refine ⟨d.σ t / t, div_ne_zero ((map_ne_zero _).2 t0) t0, fun i => ((w957165 H (w400646.w317114 H.w648164 (w400646.w713768 H.w648164 (w856074 K d h (p i).1) t)
    (fun x m => ((p i).2.2 x m).symm) fun _ _ => rfl)).2.2 _).2 (e.mono fun y m => ?_)⟩
  rw [show MvPolynomial.map _ (P i) = P i from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p i).2.1 m)]
  simp only [Pi.smul_apply, smul_eq_mul, m.2, (p i).2.2 _ m.1]
  erw [← hom (p i).1]
  field_simp
theorem w118672 (a : d₂.σ = d.σ) (b : d₂.y = d.y) (c : d₂.y' = d.y') (e : d₂.h = d.h) (j : K.J d₂ k f f') : K.J d k f ((d₂.s / d.s) ^ k • f') := by
  obtain ⟨u, u1, w780697, w991243, u4, w801816, w287050⟩ := (H.w648164 D K d).2.2.2.2.2.1 _ (div_ne_zero d₂.ok.2.2.2.1 d.ok.2.2.2.1)
  rw [mul_div_cancel₀ _ d.ok.2.2.2.1] at w801816
  obtain rfl : d₂ = u := by cases d₂; cases u; simp_all
  exact (w287050 _ _ _).1 j
theorem w009563 {a : ℕ} {t : ℂ} (a0 : 0 < a) (t0 : t ≠ 0) (j : K.w031389 d k θ θ') (u : K.w031389 d (k * a) (w644741 D a θ) fun y I => t * w644741 D a θ y I)
    (h : ∀ i, w608761 D (θ · i) d.y') (n : θ d.y' ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ K.w031389 d k θ fun y => s • θ y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have c := fun f o => ((H.it D f).2.1 _ d.ok.2.1 o).1.tendsto
  have v := ((eventually_all.2 fun I => ((w957165 H (w391493 j I)).2.2 _).1 (u I)).and ((c _ (h i)).eventually_ne n)).mono fun y m =>
    And.intro m (show (θ' y i / θ y i) ^ a = t by simpa [w644741, div_pow, div_eq_iff (pow_ne_zero a m.2)] using m.1 fun _ => i)
  have z : ∀ {y}, (θ' y i / θ y i) ^ a = t → θ' y i / θ y i ≠ 0 := fun e o => t0 (by rw [← e, o, zero_pow a0.ne'])
  refine ⟨_, z (v.self_of_nhdsWithin d.ok.2.1).2, fun l => ((w957165 H (j l)).2.2 _).2 ((v.and (v485831 a0 ((c _ (w957165 H (j i)).2.1).div (c _ (h i)) n)
    (v.mono fun _ m => m.2))).mono fun y m => ?_)⟩
  obtain ⟨s, -, e⟩ := w070321 a0 (fun o => z m.1.2 (by rw [o]; simp)) m.1.1.1
  simp only [← m.2, Pi.div_apply, e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ m.1.1.2]
theorem w991196 (d : w773707 D) (K : w151962 D) (a : w379299 D g) (hy : y ∈ D.X) (h : w608761 D f (g *ᵥ y)) : w608761 D (v276258 D g k f) y :=
  let ⟨_, _, e, _, _, j⟩ := w528086 (K := K) H d a hy; e ▸ (w957165 H (j k f h)).1
theorem w859874.v481252 (l : w859874 K k θ θ' ψ J x) (d : w773707 D) (a : w379299 D g) : ∃ J', w859874 K k (fun y i => v276258 D g k (θ · i) y) θ' (g⁻¹ *ᵥ ψ ·) J' x ∧
    ∀ᶠ y in 𝓝[D.X] x, ∀ w f, v504839 w ψ J f y = v504839 w (g⁻¹ *ᵥ ψ ·) J' (v276258 D g w f) y := by
  have b := ((H.cn D).2.1 g a).1
  have m := b.2 _ l.v509008
  have e : ∀ᶠ y in 𝓝[D.X] x, ∀ w f, v504839 w ψ J f y = v504839 w (g⁻¹ *ᵥ ψ ·) (v504839 1 ψ J (v276258 D g⁻¹ 1 1)) (v276258 D g w f) y := l.e.mono fun y u w f => by
    rw [v504839, ← w240050.K.w944984 H.cn (k := w) (f := f) u.1, ← mul_nonsing_inv g a.1.1, ← w240050.K.w736954 H.cn g b u.1]
    simp only [v504839, v276258, Pi.one_apply]
    ring
  refine ⟨_, ⟨l.m, l.w499379 (w991196 H d K b l.v509008 ⟨1, analyticAt_const, .of_forall fun _ => rfl⟩), fun i => ?_, (l.e.and e).mono fun y u =>
    ⟨b.2 _ u.1.1, funext fun i => (congrFun u.1.2 i).trans (u.2 k (θ · i))⟩, mul_ne_zero (pow_ne_zero _ l.n)
      (one_div_ne_zero (pow_ne_zero _ (w240050.K.w692588 H.cn b l.v509008).1))⟩, e⟩
  convert l.w499379 (w := 0) (w991196 (k := 0) (f := (K.cd · i)) H d K b l.v509008 ((w102694 K m).2 ((analyticAt_pi_iff.1 analyticAt_id i).congr
    (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ m).1) fun v o => (congrFun (K.bij.1 v o).2 i).symm)))) using 2
  simp [v504839, v276258]
theorem v598741 (K : w151962 D) {α} (hx : x ∈ D.X) (n : w625294 D x α) : ∃ g β, w379299 D g ∧ w379299 D β ∧ g *ᵥ D.y₀ = x ∧ β *ᵥ D.y₀ = D.y₀ ∧ w343542 α * g = g * β ∧
    (∀ u a, w608761 D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀) ∧
    ∀ φ : _ → w295602 D.n ℝ, (∀ i, w608761 D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : w295602 K.N ℂ →L[ℂ] w295602 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y) := by
  obtain ⟨v, -, e, -⟩ := ((H.gp D).2.2.2.2 _ w350410).2.2.1 x hx
  obtain ⟨g, a, rfl⟩ : ∃ g, w379299 D g ∧ x = g *ᵥ D.y₀ := ⟨_, L.w445618 D v, e⟩
  obtain ⟨q, -, f, O, π, p0, p1, s⟩ := n
  have m : ∀ {g h}, w379299 D g → w379299 D h → w379299 D (g * h) := fun u v =>
    ⟨⟨by rw [det_mul]; exact u.1.1.mul v.1.1, L.w954675.mul u.1.2 v.1.2⟩, fun y o => by rw [← mulVec_mulVec]; exact u.2 _ (v.2 y o)⟩
  have b := m ((H.cn D).2.1 g a).1 (m (w240050.K.w011259 q.1) a)
  have w747348 : (g⁻¹ * (w343542 α * g)) *ᵥ D.y₀ = D.y₀ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, show w343542 α *ᵥ _ = _ from f, mulVec_mulVec, nonsing_inv_mul g a.1.1, one_mulVec]
  have w583709 : g⁻¹ * (w343542 α * g) * g⁻¹ = g⁻¹ * w343542 α := by rw [← mul_assoc, mul_nonsing_inv_cancel_right _ _ a.1.1]
  refine ⟨g, _, a, b, rfl, w747348, (mul_nonsing_inv_cancel_left _ _ a.1.1).symm, ?_⟩
  generalize g⁻¹ * (w343542 α * g) = β at *
  have w462446 := (L.w801708 β _).symm.trans (congrArg v337716 w747348)
  have c : ∀ y ∈ D.X, K.cd (β *ᵥ y) = (K.A * β.map ofReal * K.B) *ᵥ K.cd y := fun y o => by
    rw [← w587547 K (K.cd _), (K.bij.2 _ (b.2 y o)).2.2, v169275.w674619.w900572 (w864430 b.1).2 (v722287 b) w462446 (L.w801708 β y).symm, ← mulVec_mulVec,
      ← mulVec_mulVec, (K.bij.2 y o).2.2]; rfl
  have z : K.cd D.y₀ = 0 := K.op.2.2.2.1 (((K.bij.2 _ w350410).2.2.trans w598952).trans (mulVec_zero _).symm)
  have z' : K.pt 0 = D.y₀ := z ▸ (K.bij.2 _ w350410).2.1
  have o : ∀ᶠ v in 𝓝 0, K.cd (K.pt v) = v ∧ K.pt ((K.A * β.map ofReal * K.B) *ᵥ v) = β *ᵥ K.pt v :=
    mem_of_superset (K.op.1.mem_nhds (z ▸ (K.bij.2 _ w350410).1)) fun v o => let ⟨p, q⟩ := K.bij.1 v o
      ⟨q, (congrArg K.pt ((c _ p).trans (congrArg _ q)).symm).trans (K.bij.2 _ (b.2 _ p)).2.1⟩
  obtain ⟨l1, w079641⟩ := w976354 H.li (K.A * β.map ofReal * K.B) p0 p1 fun w _ => by
    have := (s.trans (iSup₂_le fun l u v o => (Submodule.mem_comap (f := (K.A * g⁻¹.map ofReal).mulVecLin)).2 (Submodule.subset_span
      (s := {v | ∃ l, O.valuation l = O.valuation π ∧ (K.A * β.map ofReal * K.B) *ᵥ v = l • v}) ⟨l, u, by
        rw [mulVecLin_apply, ← mulVec_smul, ← show v083616 D α *ᵥ v = _ from Module.End.mem_eigenspace_iff.1 o, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc _ K.B, ← Matrix.mul_assoc K.B, K.w085426.2, Matrix.mul_assoc, ← mul_assoc, (v169275.w674619.w429912 (w864430 b.1).2 w462446).1, ← K.w085426.2,
          mul_assoc, ← v888293, w583709, v888293, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.w085426.1, Matrix.one_mul, v083616]⟩)))
      ⟨g.map ofReal *ᵥ K.B *ᵥ w, rfl⟩
    rwa [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec _ (D.pm _), ← (v169275.w674619.w429912 (w864430 a.1).2 (L.w801708 g _).symm).1,
      ← mulVec_mulVec _ _ (D.pm _), v567050, mulVec_mulVec, Matrix.mul_assoc _ _ (g.map ofReal), mul_eq_one_comm.1 (v722287 a), Matrix.mul_one, mulVec_mulVec, K.w085426.1,
      one_mulVec] at this
  simp only [Ab.w889202 K.tow122178 w350410, w102694 K w350410, z]
  refine ⟨fun u t p n q => z' ▸ l1 _ t p (z'.symm ▸ n :) ((q.and o).mono fun v m => (congrArg u m.2.2).trans m.1), fun φ p q =>
    (w079641 _ (analyticAt_pi_iff.2 p) ((q.and o).mono fun v m => ?_)).imp fun L u => (u.and o).mono fun v m => m.2.1.symm ▸ m.1⟩
  rw [m.2.2, m.1.2, c _ m.1.1]
theorem w957241 (c2 : w599659) : w922431 := fun D α u a c hc n h n0 e => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨g, β, p, q, rfl, -, s, l, -⟩ := v598741 H K hc n
  have b := ((H.cn D).2.1 g p).1
  have i : ∀ v, g *ᵥ g⁻¹ *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv g p.1.1, one_mulVec]
  have t := w600076 b hc
  rw [mulVec_mulVec, nonsing_inv_mul g p.1.1, one_mulVec] at t
  simpa [v276258, i] using t.eventually (l (v276258 D g 0 u) a (w991196 H ⟨.refl ℂ, _, _, 1, 1, hc, hc, ⟨by simp, by simp⟩, one_ne_zero, by
    simpa using v783488.w851393.w078241 (w964983.P.v749107 hc)⟩ K p w350410 h) (by simpa [v276258] using n0) (((w600076 p w350410).eventually e).mono fun y m => by
      simpa [v276258, ← s] using (congrArg u (mulVec_mulVec y (w343542 α) g)).symm.trans m))
end

end w399838.w561525.v129527
