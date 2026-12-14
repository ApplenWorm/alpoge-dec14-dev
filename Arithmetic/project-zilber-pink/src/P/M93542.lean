import P.M40130

set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

theorem w028185 {σ : Type} (K : Subfield ℂ) (β : σ →₀ ℕ) : Over K (monomial β 1) :=
  v109832.2 ⟨monomial β 1, by simp⟩
theorem w012068 {A κ ι : Type} (θ : A → κ → ℂ) {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) (K : Subfield ℂ) :
    F.w704162 (fun T => v454453 α (θ T)) K ⊆ F.w704162 θ K := by
  rintro _ ⟨k, P, a, b, rfl⟩
  exact ⟨_, bind₁ (fun i => monomial (α i) 1) P, a.aeval _ fun i => isHomogeneous_monomial _ (h i),
    w890535 b _ fun i => w028185 K _, funext fun T => by simp only [w979088, w678438, one_mul]; rfl⟩
theorem w141389 {κ ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {K : Subfield ℂ} {x : κ → ℂ}
    (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) : v454453 α x i / v454453 α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [w909157 (w225183 h (x := fun k => x k / x c) ⟨x c, hc, funext fun k => (mul_div_cancel₀ _ hc).symm⟩)]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
theorem w995024 (D : v974137 g r M 𝔲) : ∃ N, ∀ i, degree (D.α i) = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
open Classical in
theorem w348061 {H ι : Type} [Monoid H] (s : Finset ι) (a : ι → ℂ) (ψ : ι → H →* ℂ) (h : ∀ x, ∑ i ∈ s, a i * ψ i x = 0)
    (f) (hf : f ∈ s.image ψ) : ∑ i ∈ s with ψ i = f, a i = 0 :=
  linearIndependent_iff'.1 (linearIndependent_monoidHom H ℂ) _ (fun f => ∑ i ∈ s with ψ i = f, a i) (funext fun x => by
    rw [Finset.sum_apply, Pi.zero_apply, ← h x, ← Finset.sum_fiberwise_of_maps_to fun i => Finset.mem_image_of_mem ψ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]) f hf
def v034202 (𝔲 : Sub r) (β : w247873 g r M →₀ ℕ) : Multiplicative (w821985 ℂ 𝔲) →* ℂ where
  toFun S := ex (v945348 β S.toAdd.1)
  map_one' := (congrArg ex (map_zero _)).trans w287139
  map_mul' _ _ := (congrArg ex (map_add _ _ _)).trans (w958366 _ _)
theorem w437471 {β β' : w247873 g r M →₀ ℕ} (d : degree β = degree β') (h : v034202 𝔲 β = v034202 𝔲 β') : w843587 𝔲 β β' :=
  w794473.2 ⟨d, fun S m => by_contra fun n => by
    obtain ⟨k, hk⟩ := w623490 (DFunLike.congr_fun h (.ofAdd ⟨_, Submodule.subset_span
      ⟨_, 𝔲.smul_mem (w619114 β S - w619114 β' S)⁻¹ m, rfl⟩⟩))
    simp only [toAdd_ofAdd, w193530, ← w598381, map_smul, smul_eq_mul] at hk
    rw [← Rat.cast_sub, ← sub_div, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 n)] at hk
    have : (1 : ℚ) = 2 * k := by
      have : (1 / 2 : ℚ) = k := by exact_mod_cast hk
      linarith
    norm_cast at this
    omega⟩
theorem w097953 {σ τ : Type} {K : Subfield ℂ} {b : σ → ℂ} (hb : AlgebraicIndependent K b) {R : MvPolynomial (τ ⊕ σ) ℂ}
    (o : Over K R) (h : ∀ t : τ → ℂ, (∀ i, t i ≠ 0) → eval (Sum.elim t b) R = 0) : R = 0 := by
  obtain ⟨Q, rfl⟩ := v109832.1 o
  let Φ : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ (MvPolynomial σ K) :=
    eval₂Hom (RingHom.comp C C) (Sum.elim X fun i => C (X i))
  have e1 : (eval₂Hom (rename (R := K) Sum.inr).toRingHom fun i => X (Sum.inl i)).comp Φ = RingHom.id _ :=
    ringHom_ext (fun a => by simp [Φ]) (by rintro (i | i) <;> simp [Φ])
  have e2 : ∀ t, ((eval t).comp (map (aeval b).toRingHom)).comp Φ = (eval (Sum.elim t b)).comp (map K.subtype) :=
    fun t => ringHom_ext (fun a => by simp [Φ]; rfl) (by rintro (i | i) <;> simp [Φ])
  have : Φ Q = 0 := map_injective (aeval b).toRingHom hb (by
    rw [map_zero]
    exact funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun t ht =>
      (RingHom.congr_fun (e2 t) Q).trans ((h t fun i => ht i trivial).trans (map_zero _).symm))
  rw [show Q = 0 from (RingHom.congr_fun e1 Q).symm.trans (by rw [RingHom.comp_apply, this, map_zero]), map_zero]
theorem w711746 {κ ι : Type} [Fintype ι] (A B : ι → κ →₀ ℕ) (h : ∀ i, degree (A i) = degree (B i)) :
    ∃ (α : Option ι → κ →₀ ℕ) (N : ℕ), (∀ i, degree (α i) = N) ∧ ∀ x, (∀ i, w097175 x (B i) ≠ 0) →
      v454453 α x none ≠ 0 ∧ ∀ i, v454453 α x (some i) / v454453 α x none = w097175 x (A i) / w097175 x (B i) := by
  classical
  refine ⟨fun o => o.elim (∑ i, B i) fun i => A i + ∑ j ∈ Finset.univ.erase i, B j, degree (∑ i, B i), ?_, fun x n =>
    ⟨(w017025 _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i), fun i => ?_⟩⟩
  · rintro (_ | i)
    · rfl
    · change degree (_ + _) = _
      rw [map_add, h, ← map_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  · change w097175 x (_ + _) / w097175 x (∑ i, B i) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), w127881, w127881,
      mul_div_mul_right _ _ ((w017025 _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i))]
theorem w007641 (hR : w771037) (K : Subfield ℂ) {n : ℕ} {y : Option (Fin n) → ℂ} (h : y none = 1) : v857391 K y ≤ n := by
  have c : y none ≠ 0 := h ▸ one_ne_zero
  have w253539 : y ≠ 0 := fun e => c (congrFun e _)
  obtain ⟨j, hj⟩ := ((hR _ _ K y y w253539 w253539).1 none c _).1 le_rfl
  simpa [Nat.lt_succ_iff] using Fintype.card_lt_of_injective_of_notMem j (fun a b e => hj.injective (by simp only [e]))
    (b := none) fun ⟨i, e⟩ => hj.transcendental i (by simpa only [e, div_self c] using isAlgebraic_one)

variable (G : w486896) (l : w326116) (k : w582045) (w747348 : w971503)
include G w747348 in
theorem w833989 {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c 𝒯) (b : w521616 g r M 𝒯) (w481204 : w775030)
    (D : v974137 g r M 𝔲) {W : Set (w300491 (g + r))} (h : ∀ T ∈ W, ∃ 𝔥, w668408 𝔥 T ∧ v460018 𝔥 T ⊆ W) : F.w174506 D.θ F.w340002 W := by
  obtain ⟨N, hN⟩ := w995024 D
  refine w754098 G.f.w177008 (fun i T a => (h T a).elim fun _ a => (w835930 w747348 a.1.1 _).continuousAt.continuousWithinAt)
    (fun T a => (h T a).elim fun _ a => D.v164908 a.1.1) fun T a => ?_
  obtain ⟨𝔥, a, s⟩ := h T a
  refine closure_mono (fun x m => ?_) (w481204 g r M c 𝒯 hg 𝔥 T a)
  exact ⟨s m.1, w141389 hN (w875545 b m.1.1) m.2⟩

include G l k w747348 in
theorem w357936 (w841755 : w701186) (w481204 : w775030) : w665054 := by
  intro g r M c 𝒯 hg 𝔲 D
  classical
  have b := w841755 g r M c 𝒯 hg
  obtain ⟨N, hN⟩ := w995024 D
  have d0 : F.w174506 D.θ F.w340002 (w982834 g r) :=
    w833989 G w747348 hg b w481204 D fun T h => ⟨_, ((l.w556812 g r).2.2 T h).1, fun _ a => a.1⟩
  have pu : ∀ T ∈ w982834 g r, ∀ x ∈ v460018 (v482476 g 𝔲) T, w478944 (D.θ T) (D.θ x) := fun T h x a =>
    (D.sep T h x a.1).2 (w884074 _ a)
  refine ⟨d0, fun K => ⟨w012068 _ hN K, fun W => ⟨?_, ?_⟩, fun T hT => ?_⟩, fun γ hγ => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    exact ⟨⟨𝒮, s.trans (w012068 _ hN K), rfl⟩, fun T h x a =>
      ⟨a.1, fun f m => (w858241 (s m) (pu T h.1 x a)).2 (h.2 f m)⟩⟩
  · rintro ⟨⟨𝒮, s, e⟩, st⟩
    refine ⟨{f ∈ F.w704162 D.θ K | ∀ x ∈ W, f x = 0}, fun _ h => h.1, Set.Subset.antisymm
      (fun x h => ⟨(e.le h).1, fun f a => a.2 x h⟩) fun x h => e.ge ⟨h.1, fun f hf => ?_⟩⟩
    obtain ⟨m, P, hP, o, rfl⟩ := s hf
    have ev : ∀ y, eval y P = ∑ β ∈ P.support, P.coeff β * w097175 y β := fun y => eval_eq _ _
    have w237790 : ∀ β ∈ P.support, degree β = m := fun β a => by_contra fun n => mem_support_iff.1 a (hP.coeff_eq_zero n)
    refine (ev _).trans ((Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem (v034202 𝔲)) _).symm.trans
      (Finset.sum_eq_zero fun f w187845 => ?_))
    obtain ⟨δ, n, n0, hj⟩ := D.gen x h.1 (P.support.filter fun β => v034202 𝔲 β = f) fun β a β' a' =>
      w437471 ((w237790 _ (Finset.mem_filter.1 a).1).trans (w237790 _ (Finset.mem_filter.1 a').1).symm)
        ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 a').2.symm)
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.v164908 h.1)
    have : Nonempty (Fin D.n) := ⟨i₀⟩
    choose! j hj using hj
    have e1 : ∀ y, eval (D.θ y) (∑ β ∈ P.support with v034202 𝔲 β = f, C (P.coeff β) * ∏ i, X (j β i)) =
        (∑ β ∈ P.support with v034202 𝔲 β = f, P.coeff β * w097175 (co M y) β) * w097175 (co M y) δ := fun y => by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β a => ?_
      rw [mul_assoc, ← w127881, hj β a, w017025, map_mul, eval_C, map_prod]
      simp only [eval_X]; rfl
    refine (mul_eq_zero.1 ((e1 x).symm.trans (h.2 _ ⟨⟨n, _, IsHomogeneous.sum _ _ _ fun β _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ (fun i => X (j β i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _) _,
      v109832.2 ⟨∑ β ∈ P.support with v034202 𝔲 β = f, C ⟨P.coeff β, o β⟩ * ∏ i, X (j β i), by simp⟩, rfl⟩,
      fun y hy => (e1 y).trans (mul_eq_zero_of_left (w348061 _ _ _ (fun S => ?_) f w187845) _)⟩))).resolve_right (w646339.2 n0)
    rw [← (e.le (st y hy ((w251867 l D.symm (e.le hy).1).ge ⟨_, S.toAdd.2, rfl⟩))).2 _ hf, ev]
    exact Finset.sum_congr rfl fun β _ => by
      rw [w494767 l w747348 (e.le hy).1 (w173464 D.symm S.toAdd.2), mul_assoc, mul_comm (w097175 _ _)]; rfl
  · have x0 := w875545 b hT
    have t0 := D.v164908 hT
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 t0
    choose cc hcc using (b.off T hT).2
    obtain ⟨Z, w512847⟩ := w218645 D.symm cc
    replace w512847 := w512847 T hT hcc
    have up : v857391 K (co M T) ≤ v857391 K (D.θ T) + Module.finrank ℚ 𝔲 := by
      let y : Option _ → ℂ := fun o => o.elim 1 fun i => w097175 (co M T) (Z.β i) / w097175 (co M T) (Z.β' i)
      have := (w604793 k.hRK (x := y) (fun e => one_ne_zero (congrFun e none)) x0 (w605797 D Z w512847 le_sup_left
        fun i => (div_one (y (some i))).subst (motive := (· ∈ w397363 (w397363 K (D.θ T)) y)) (w178309 _ y none (some i)))).trans
          (w007641 k.hRK (w397363 K (D.θ T)) rfl)
      have := (k.hRK _ _ K _ _ t0 x0).2.1
      omega
    refine ⟨w604793 k.hRK x0 t0 fun i j => w885977 (w141389 hN x0 (w178309 K _) i j), up, fun a =>
      eq_of_forall_le_iff fun n => ((((G.f.w508321 _ _ _ _ _ D.model).2 d0 K a T hT).2 c₀ hc).2 n).trans
        ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc n).symm, fun s => up.antisymm ?_⟩
    obtain ⟨j, hj⟩ := ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc _).1 le_rfl
    obtain ⟨α, n, hn, hα⟩ := w711746 (Sum.elim Z.β fun i => D.α (j i)) (Sum.elim Z.β' fun _ => D.α c₀) (by
      rintro (i | i)
      exacts [Z.deg i, (D.hom _ _).1])
    have a0 := (hα (co M T) (by rintro (i | i); exacts [(w512847.2 i).2, hc])).1
    have w253539 : v454453 α (co M T) ≠ 0 := fun e => a0 (congrFun e _)
    obtain ⟨S, h1, h2⟩ := w393312 Z
    rw [add_comm]
    refine (((k.hRK _ _ K _ _ w253539 w253539).1 none a0 _).2 ⟨fun i => some (finSumFinEquiv.symm i),
      AlgebraicIndependent.comp (x := fun i => v454453 α (co M T) (some i) / v454453 α (co M T) none)
        (w390991.2 fun R o e => w097953 hj o fun t ht => ?_) _ finSumFinEquiv.symm.injective⟩).trans
      (w604793 k.hRK x0 w253539 fun i j => w885977 (w141389 hn x0 (w178309 K _) i j))
    choose a ha using fun i => (⟨_, w967139 (div_ne_zero (ht i) (div_ne_zero (w512847.2 i).1 (w512847.2 i).2))⟩ : ∃ a, ex a = _)
    have m := (h1 _).2 ⟨a, rfl⟩
    have w871141 := w494767 (M := M) l w747348 hT (w173464 D.symm m)
    have w := (w251867 l D.symm hT).ge ⟨_, m, rfl⟩
    obtain ⟨a1, a2⟩ := hα (co M (T + v394629 g (∑ j, a j • S j))) (by
      rintro (i | i) <;> rw [w871141]
      exacts [mul_ne_zero (w714227 _) (w512847.2 i).2, mul_ne_zero (w714227 _) hc])
    rw [← w693976 (X := w982834 g r) (θ := fun x => v454453 α (co M x)) ⟨w.1, fun f h => (s w).2 f (w012068 _ hn K h)⟩
      a1 some o e]
    congr 2
    funext i
    refine .symm ((a2 i).trans ?_)
    rcases i with i | i
    · rw [Sum.elim_inl, Sum.elim_inl, w871141, w871141, h2, add_comm, w958366, mul_assoc, mul_div_mul_left _ _ (w714227 _),
        mul_div_assoc, ha]
      exact div_mul_cancel₀ _ (div_ne_zero (w512847.2 i).1 (w512847.2 i).2)
    · exact w909157 (pu T hT _ w) _ _
  · have fwd : ∀ γ, w419489 γ → ∀ f ∈ D.w357546, ∃ f' ∈ D.w357546, ∀ T ∈ w982834 g r, f T = 0 ↔ f' (v089970 γ.1 T) = 0 := by
      rintro γ hγ _ ⟨m, P, hP, -, rfl⟩
      obtain ⟨e, e0, h⟩ := b.mono
      obtain ⟨π, ζ, h1, h2, h3⟩ := h γ hγ
      choose ι hι using D.perm (π none)
      refine ⟨_, ⟨_, bind₁ (fun i => C (w097175 ζ (D.α i))⁻¹ * X (ι i)) P, hP.aeval _ fun i => isHomogeneous_C_mul_X _ _,
        fun _ => trivial, rfl⟩, fun T hT => ?_⟩
      obtain ⟨s, -, hs⟩ := h3 T hT
      have s0 : s ≠ 0 := fun z => w875545 b (w893910 G l hγ hT) (funext fun i => by
        simpa [z] using hs (i.1, (π i.1).symm i.2))
      have : (fun i => eval (D.θ (v089970 γ.1 T)) (C (w097175 ζ (D.α i))⁻¹ * X (ι i))) = s ^ N • D.θ T := funext fun i => by
        rw [map_mul, eval_C, eval_X, inv_mul_eq_iff_eq_mul₀ (w646339.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
        change w097175 _ _ = _ * (_ * w097175 _ _)
        rw [hι, w154265, ← hN i, ← w430333, ← w568339]
        congr 1
        funext k
        rw [← h2 k.1]
        exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)
      simp only [w979088, this, w145791 hP]
      simp [s0]
    refine ⟨fun T T' h => ⟨h.1, h.2 ▸ w893910 G l hγ h.1⟩, fun T h => ⟨_, h, rfl⟩, fun T h =>
      ⟨_, w893910 G l (w208700 l hγ) h, by simpa using (w303234 G l (w208700 l hγ) h).symm⟩, fun f h =>
        (fwd γ hγ f h).imp fun f' a => ⟨a.1, fun T T' h => h.2 ▸ a.2 T h.1⟩, fun f h =>
        (fwd _ (w208700 l hγ) f h).imp fun f' a => ⟨a.1, fun T T' h => ?_⟩⟩
    rw [h.2, a.2 _ (w893910 G l hγ h.1), w303234 G l hγ h.1]

end w228282.C
