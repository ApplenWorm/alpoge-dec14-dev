import P.M59891
import P.M01250

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.Ab
open Matrix Complex Filter Topology w581521.w964983.P
open MvPolynomial (eval isHomogeneous_one isHomogeneous_zero)
open w964983 (v930430)
open v783488.w851393 (w206181)
variable {D : w063846} (K : w151962 D) (w648164 : w410158) {d : w773707 D} {ι : Type}

theorem w964459 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → E → ℂ} {v : E} (a : ∀ i, AnalyticAt ℂ (F i) v)
    (s : Finset ι) (h : ∀ᶠ w in 𝓝 v, ∏ i ∈ s, F i w = 0) : ∃ i, F i =ᶠ[𝓝 v] 0 := by
  induction s using Finset.cons_induction with
  | empty => exact (one_ne_zero h.self_of_nhds).elim
  | cons i s m ih =>
    simp only [Finset.prod_cons] at h
    exact (v202846 (a i) (Finset.analyticAt_fun_prod s fun i _ => a i) h).elim (⟨i, ·⟩) ih
theorem w851052 {S : Set (w295602 D.n ℝ)} (o : v522024 D S) {x : w295602 D.n ℝ} (h : x ∈ S) : 𝓝[S] x = 𝓝[D.X] x :=
  le_antisymm (nhdsWithin_mono _ fun z e => (o z e).1) (nhdsWithin_le_of_mem (o x h).2)
theorem w544476 (c : v783488.w122178 D) {S : Set (w295602 D.n ℝ)} (o : v522024 D S) : LocallyPathConnectedSpace S :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (f := fun x : S => c.cd x) (c.w464246.2.mono fun z e => (o z e).1).restrict
    (fun x z e => Subtype.ext ((c.bij.2 _ (o x x.2).1).2.1.symm.trans ((congrArg c.pt e).trans (c.bij.2 _ (o z z.2).1).2.1)))
    (.of_nhds_le fun x W m => (((w889202 c (o x x.2).1).1 (w851052 o x.2 ▸ (w606434 x (p := fun z => c.cd z ∈ W)).2 m)).and
      (c.op.1.eventually_mem (c.bij.2 _ (o x x.2).1).1)).mono fun v e => (c.bij.1 v e.2).2 ▸ e.1)).locallyPathConnectedSpace

include w648164
theorem w874966 {k : ι → ℕ} {f f' : ι → w585939 D} (h : ∀ i, K.J d (k i) (f i) (f' i)) (s : Finset ι) :
    K.J d (∑ i ∈ s, k i) (fun y => ∏ i ∈ s, f i y) fun y => ∏ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_one, mul_zero, Finset.sum_empty, Finset.prod_empty] using
      (w648164 D K d).2.2.2.2.1 Empty 0 0 0 0 1 (fun i => i.elim) (isHomogeneous_one _ _)
  | cons i s m ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (((w648164 D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).1
theorem w348759 {k : ℕ} {f f' : ι → w585939 D} (h : ∀ i, K.J d k (f i) (f' i)) (s : Finset ι) :
    K.J d k (fun y => ∑ i ∈ s, f i y) fun y => ∑ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_zero, one_mul, Finset.sum_empty] using
      (w648164 D K d).2.2.2.2.1 Empty 1 k 0 0 0 (fun i => i.elim) (isHomogeneous_zero _ _ _)
  | cons i s m ih =>
    have := (((w648164 D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).2 rfl
    rw [map_one, one_smul, one_smul] at this
    simp only [Finset.sum_cons]
    exact this

omit w648164 in
theorem v500975 (cn : w964983.w731612) (w537118 : w964983.w388141) [Fintype ι] {k : ι → ℕ} {f : ι → w585939 D} (h : ∀ i, w879198 D (k i) (f i)) :
    ∃ (B : Type) (_ : Fintype B) (ρ : B → w473129 D.n), (∀ b, ρ b ∈ D.w499190 3 ∧ ∀ i, w879198 D (k i) (w964983.v276258 D (ρ b) (k i) (f i))) ∧
      (∀ γ ∈ D.w499190 3, ∃ b, ∀ i, ∀ y ∈ D.X, w964983.v276258 D γ (k i) (f i) y = w964983.v276258 D (ρ b) (k i) (f i) y) ∧
      (∀ b b', (∀ i, ∀ y ∈ D.X, w964983.v276258 D (ρ b) (k i) (f i) y = w964983.v276258 D (ρ b') (k i) (f i) y) → b = b') ∧
      ∀ w : B ⊕ B → ι, D.w387038 3 (∑ t, k (w t)) fun y => ∑ b, ∏ t, w964983.v276258 D (ρ b) (k (w t)) (f (w t)) y := by
  let Ψ := fun γ i (y : D.X) => w964983.v276258 D γ (k i) (f i) y
  have w379032 : (Ψ '' D.w499190 3).Finite := (Set.Finite.pi' fun i => (h i).2).subset (by rintro _ ⟨γ, a, rfl⟩ i; exact ⟨γ, a, rfl⟩)
  have := w379032.fintype
  choose ρ w288486 w468430 using fun b : Ψ '' D.w499190 3 => b.2
  have w457948 := fun b i => ((w537118 D).2.2 _ (k i) _ (w206181 (w288486 b))).1 (h i).1
  have c1 : ∀ γ ∈ D.w499190 3, ∃ b, ∀ i, ∀ y ∈ D.X, w964983.v276258 D γ (k i) (f i) y = w964983.v276258 D (ρ b) (k i) (f i) y := fun γ a =>
    ⟨⟨_, γ, a, rfl⟩, fun i y hy => (congrFun (congrFun (w468430 ⟨_, γ, a, rfl⟩) i) ⟨y, hy⟩).symm⟩
  have c2 : ∀ b b', (∀ i, ∀ y ∈ D.X, w964983.v276258 D (ρ b) (k i) (f i) y = w964983.v276258 D (ρ b') (k i) (f i) y) → b = b' := fun b b' e =>
    Subtype.ext ((w468430 b).symm.trans ((funext fun i => funext fun y : D.X => e i y y.2).trans (w468430 b')))
  refine ⟨_, this, ρ, fun b => ⟨w288486 b, fun i => ⟨w457948 b i, (h i).2.subset ?_⟩⟩, c1, c2, fun w => ⟨w473002 _ fun b =>
    Finset.prod_fn Finset.univ (fun t => w964983.v276258 D (ρ b) (k (w t)) (f (w t))) ▸ (w902096 D).prod_mem fun t _ => w457948 b _,
      fun δ a y hy => ?_⟩⟩
  · rintro _ ⟨γ, a, rfl⟩
    exact ⟨_, mul_mem (w288486 b) a, funext fun y : D.X => (w681958 cn a y.2).symm⟩
  choose π hπ using fun b => c1 _ (mul_mem (w288486 b) a)
  have e : ∀ b i, ∀ y ∈ D.X, w964983.v276258 D (ρ b) (k i) (f i) (v089970 δ y) = D.w825404 (v930430 D δ) y ^ k i * w964983.v276258 D (ρ (π b)) (k i) (f i) y :=
    fun b i y hy => by
      rw [← hπ b i y hy, ← w681958 cn a hy]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (w733844 cn (w206181 a) hy).1)).symm
  have w723868 : Function.Bijective π := Finite.injective_iff_bijective.1 fun b b' p => c2 b b' fun i y hy => by
    have m := w893910 (w206181 (inv_mem a)) hy
    rw [← w303234 δ⁻¹ y, inv_inv, e b i _ m, e b' i _ m, p]
  simp only [e _ _ y hy, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  exact congrArg _ (w723868.sum_comp fun b => ∏ t, w964983.v276258 D (ρ b) (k (w t)) (f (w t)) y)

omit K in
theorem w401165 (cn : w964983.w731612) (w537118 : w964983.w388141) (w040329 : w650551) (f670928 : w612598) (id : w291498) (pf : w682469) (w309973 : w775187) (un : w747509) : w705571 :=
    fun D K k r θ w069716 c θ' S ι _ j f o _ ex m w707046 rk => by
  have := w544476 K.tow122178 o
  obtain ⟨e, w140793, -⟩ := f670928 D
  let J : Option ι → ℕ := fun i => i.elim 0 j
  let F : Option ι → w585939 D := fun i => i.elim 1 f
  have s1 : ∀ γ, w964983.v276258 D γ (k * J none) (F none) = 1 := fun γ => funext fun y => (congrArg (1 / ·) (pow_zero _)).trans (div_one _)
  have w371417 : ∀ i, w879198 D (k * J i) (F i) := Option.rec ⟨(w902096 D).one_mem, (Set.finite_singleton 1).subset (by
    rintro _ ⟨γ, -, rfl⟩; exact funext fun y => congrFun (s1 γ) y)⟩ rk
  obtain ⟨B, _, ρ, r1, r2, w080042, w773159⟩ := v500975 cn w537118 w371417
  have : Nonempty B := (r2 1 (one_mem _)).nonempty
  simp only [← Finset.mul_sum] at w773159
  choose P hP w188036 using fun w => w069716.2.2.2.2 _ _ (w773159 w)
  have w391106 := fun (d : w773707 D) i f h => (w309973 D K _ f _ d.ok.1 ((pf D K k r θ w069716 _ d.ok.1 i).1 f h)).1 d rfl
  have w145165 := fun (d : w773707 D) k f f' h => ((w648164 D K d).2.2.2.1 k f f' h).2.2.2.1
  let w161820 := fun x (G : w295602 D.n ℝ → Option ι → ℂ) => ∃ d, w588642 K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * J i) (F i) (G · i)
  have cg : ∀ x, ∀ g g', w161820 x g → g =ᶠ[𝓝[D.X] x] g' → w161820 x g' := fun x g g' ⟨d, a, b⟩ h =>
    ⟨d, a, fun i => (w145165 d _ _ _ (b i) _).2 (a.2.1 ▸ h.mono fun z p => congrFun p i)⟩
  have w156992 : ∀ x ∈ S, ∃ g : B → w295602 D.n ℝ → Option ι → ℂ, (∀ b i, w608761 D (g b · i) x) ∧ (∀ᶠ z in 𝓝[D.X] x, (∀ b, g b z none = 1) ∧
      ∀ w : B ⊕ B → Option ι, ∑ b, ∏ t, g b z (w t) = eval (θ' z) ((P w).map (c.σ : ℂ →+* ℂ))) ∧ (∀ b, w161820 x (g b)) ∧
      (∀ h, w161820 x h → ∃ b, g b =ᶠ[𝓝[D.X] x] h) ∧ ∀ b b', g b =ᶠ[𝓝[D.X] x] g b' → b = b' := fun x hx => by
    obtain ⟨d, d1, rfl, d3⟩ := ex x hx
    choose g hg using fun b i => w391106 d _ _ ((r1 b).2 i)
    refine ⟨fun b z i => g b i z, fun b i => ((w648164 D K d).2.2.2.1 _ _ _ (hg b i)).2.1, (eventually_all.2 fun b =>
      (w145165 d _ _ _ (hg b none) 1).1 ?_).and (eventually_all.2 fun w => (w145165 d _ _ _ (w348759 K w648164 (fun b => w874966 K w648164
        (fun t => hg b (w t)) Finset.univ) Finset.univ) _).1 ?_), fun b => ?_, fun h ⟨d', a, p⟩ => ?_, fun b b' p => w080042 b b' fun i => ?_⟩
    · rw [s1]
      exact w874966 K w648164 (k := fun i : Empty => 0) (f := 0) (f' := 0) (fun i => i.elim) ∅
    · rw [← Finset.mul_sum, ← d1]
      exact (w399097 K w648164 ((w648164 D K d).2.2.2.2.1 _ _ _ _ _ _ d3 (hP w))).2 (eventually_mem_nhdsWithin.mono fun z p => (w188036 w z p).symm)
    · obtain ⟨d', a1, a2, a3⟩ := w731930 K cn w040329 w648164 d (r1 b).1
      exact ⟨d', ⟨a1.trans d1, a2, fun i => a3 _ _ _ ((w399097 K w648164 (d3 i)).2 (eventually_mem_nhdsWithin.mono fun z p =>
        (w666471 cn (w069716.2.2.1 i) (r1 b).1 p).symm))⟩, fun i => a3 _ _ _ (hg b i)⟩
    · obtain ⟨-, β, w747348, -, -, w583709⟩ := un D K k r θ w069716 e d d' θ' w140793 d3 (a.1.trans d1.symm) a.2.1 a.2.2
      obtain ⟨b, q⟩ := r2 β w747348
      exact ⟨b, (eventually_all.2 fun i => (w145165 d _ _ _ (hg b i) _).1 ((w399097 K w648164 ((w583709 _ _ _).1 (p i))).2
        (eventually_mem_nhdsWithin.mono (q i)))).mono fun z => funext⟩
    · exact (id D _).2.2 _ D.X (fun z p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
        (fun z p => ⟨(id D _).1.1 ((r1 b).2 i).1.1 z p, (id D _).1.1 ((r1 b').2 i).1.1 z p⟩) _ d.ok.1
        ((w399097 K w648164 ((w145165 d _ _ _ (hg b i) _).2 (p.mono fun z q => congrFun q i))).1 (hg b' i))
  choose h₀ hh using fun i => w391106 c _ _ (w371417 i)
  obtain ⟨G, g1, g2⟩ := mono (w161820 := w161820) (B := B) (fun x hx g g' a b => cg x g g' a (w851052 o hx ▸ b)) (fun x₀ hx₀ => by
    obtain ⟨g₀, a1, a2, -⟩ := w156992 x₀ hx₀
    refine ⟨g₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (w851052 o hx₀).le (eventually_eventually_nhdsWithin.2 a2), (w851052 o hx₀).le
      (eventually_all.2 fun b => eventually_all.2 fun i => ((id D _).2.1 _ (o _ hx₀).1 (a1 b i)).2.1)] with x hx a2 a1
    obtain ⟨g, w747348, w583709, w462446, w810668, w623347⟩ := w156992 x hx
    have w382937 := (o x hx).1
    have : ∀ b, ∃ b', g b =ᶠ[𝓝[D.X] x] g₀ b' := fun b => by
      by_contra! n
      choose i hi using fun b' => not_forall.1 fun p : ∀ i, ∀ᶠ z in 𝓝[D.X] x, g b z i = g₀ b' z i =>
        n b' ((eventually_all.2 p).mono fun z => funext)
      obtain ⟨b', p⟩ := w964459 (fun b' => ((w821142 K.tow122178 w382937).1 (w747348 b (i b'))).sub ((w821142 K.tow122178 w382937).1 (a1 b' (i b'))))
        Finset.univ (((w889202 K.tow122178 w382937).1 (w583709.and a2)).mono fun v ⟨p, q⟩ =>
          (w664351 _ _ p.1 q.1 (fun w => (p.2 w).trans (q.2 w).symm) b).elim fun b' p =>
            Finset.prod_eq_zero (Finset.mem_univ b') (sub_eq_zero.2 (congrFun p _)))
      exact hi b' ((w889202 K.tow122178 w382937).2 (p.mono fun v => sub_eq_zero.1))
    choose π hπ using this
    have sj := Finite.injective_iff_surjective.1 fun b b' (p : π b = π b') => w623347 b b' ((hπ b).trans (p ▸ (hπ b').symm))
    rw [w851052 o hx]
    refine ⟨sj.forall.2 fun b => cg _ _ _ (w462446 b) (hπ b), fun h p => ?_⟩
    obtain ⟨b, q⟩ := w810668 h p
    exact ⟨π b, (hπ b).symm.trans q, sj.forall.2 fun b' q' => congrArg π (w623347 _ _ ((hπ b').trans (q'.trans q.symm)))⟩)
    m (g₀ := fun z i => h₀ i z) ⟨c, ⟨rfl, rfl, w707046⟩, hh⟩
  exact ⟨fun i z => G z (some i), fun i => (w145165 c _ _ _ (hh (some i)) _).2 (w851052 o m ▸ g1.mono fun z p => congrFun p _),
    fun x hx => (g2 x hx).imp fun d a => ⟨a.1, fun i => a.2 (some i)⟩⟩

end w581521.w240050.Ab
