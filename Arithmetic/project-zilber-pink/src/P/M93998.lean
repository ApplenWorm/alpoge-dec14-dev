import P.M35156
import P.M31658
import P.M02252

set_option autoImplicit false
noncomputable section
namespace w175273.w574571
open Matrix Complex w810138 Filter Topology w228282 w228282.w642562 w228282.w642562.w231710
open MvPolynomial (aeval eval X C rename bind₁ aeval_X aeval_rename aeval_bind₁)
variable {g r M : ℕ} {𝔲 : w228282.Sub r} {ι κ : Type}

theorem w846707 [Fintype κ] {k : w870640} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  (Finset.sum_nonneg fun i _ => w307508 (y i)).trans (w231710.w711638 y).ge
theorem spec {F : MvPolynomial (ι ⊕ κ) ℤ} {k : ℕ} (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ) :
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous k ∧ ∀ x, eval x P = aeval (Sum.elim a x) F := by
  refine ⟨aeval (Sum.elim (fun i => C (a i)) X) F, ?_, fun x => ?_⟩
  · rw [F.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [MvPolynomial.aeval_monomial, ← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial κ ℂ)]
    refine (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
    beta_reduce
    rw [smul_eq_mul, mul_comm]
    cases i
    exacts [(MvPolynomial.isHomogeneous_C _ _).pow _, (MvPolynomial.isHomogeneous_X _ _).pow _]
  · refine (MvPolynomial.comp_aeval_apply _ (eval x).toIntAlgHom F).trans (congrArg (aeval · F) (funext ?_))
    exact Sum.rec (fun _ => MvPolynomial.eval_C _) fun _ => MvPolynomial.eval_X _
theorem w294847 {F : MvPolynomial (ι ⊕ κ) ℤ} (h : ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ)
    {x y : κ → ℂ} (e : w478944 x y) : aeval (Sum.elim a x) F = 0 ↔ aeval (Sum.elim a y) F = 0 := by
  obtain ⟨s, s0, rfl⟩ := e
  obtain ⟨P, p1, p2⟩ := spec h.choose_spec a
  rw [← p2, ← p2, w145791 p1, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

def w142202 (D : w228282.v974137 g r M 𝔲) (𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)) (a : ι → ℂ) : Set (w300491 (g + r)) :=
  {p ∈ w982834 g r | ∀ F ∈ 𝒢, aeval (Sum.elim a (D.θ p)) F = 0}
theorem w709681 (D : w228282.v974137 g r M 𝔲) (c₀ : w570889 r → w810138.w529675 g M) {T₀ : w300491 (g + r)} (h : T₀ ∈ w982834 g r) : ∃ (e : Fin D.n → w570889 r → ℤ)
    (φ : Fin D.n → MvPolynomial (w247873 g r M ⊕ Fin D.n) ℤ), (∀ i, w728383 𝔲 (e i)) ∧ ∀ T, (∀ o, w228282.co M T (o, c₀ o) ≠ 0) →
      w478944 (fun i => aeval (w902116 c₀ e T) (φ i)) (D.θ T) := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.model.ne _ h)
  let b : Fin D.n → w570889 r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i), fun i => ?_, fun T w713276 => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [w485238, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have n1 : ∀ i, ∏ o, w228282.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (w713276 o)
  refine ⟨_, n1 i₀, funext fun i => ?_⟩
  have w422123 : D.θ T i = ∏ k, w228282.co M T k ^ D.α i k := Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have w570428 : ∏ k : w247873 g r M, w228282.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, w228282.co M T (o, c₀ o) ^ b i o := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (w228282.co M T (o, c₀ o))
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, aeval_X, w902116, Sum.elim_inl,
    Sum.elim_inr, div_pow, zpow_sub₀ (w713276 _), zpow_natCast, Finset.prod_div_distrib, w422123, w570428]
  rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
theorem w810068 (w743280 : w008834) {D : w228282.v974137 g r M 𝔲} {𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)}
    (h : ∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) {c₀ : w570889 r → w810138.w529675 g M}
    {ψ : w300491 (g + r) → Fin D.n → ℂ} (hψ : ∀ T, (∀ o, w228282.co M T (o, c₀ o) ≠ 0) → w478944 (ψ T) (D.θ T)) {a : ι → ℂ} {T Δ : w300491 (g + r)}
    (hT : T ∈ w142202 D 𝒢 a) (ne : ∀ o, w228282.co M T (o, c₀ o) ≠ 0) {S : w300491 r} (h1 : Δ.IsSymm) (h2 : v918804 Δ = 0) (h3 : S.IsSymm)
    (w173738 : w740649 𝔲 (w142202 D 𝒢 a) T) (h4 : ∀ F ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (ψ (w754461 T Δ S s))) F = 0) {Y : Type}
    {e : Y → w570889 r → ℤ} (he : ∀ χ, w728383 𝔲 (e χ)) (j) : ∀ᶠ s in 𝓝 (0 : ℂ), w902116 c₀ e (w754461 T Δ S s) j = w902116 c₀ e T j := by
  obtain ⟨_, 𝒢', -, k⟩ := v477196 w743280 g r M 𝔲 D ⊤ (w142202 D 𝒢 a) c₀ ⟨(fun F p => aeval (Sum.elim a (D.θ p)) F) '' 𝒢,
    Set.forall_mem_image.2 fun F m => (spec (h F m).choose_spec a).elim fun P u => ⟨_, P, u.1, fun _ => trivial,
      funext fun p => (u.2 _).symm⟩, Set.ext fun p => and_congr_right fun _ => ⟨fun u _ ⟨F, m, e⟩ => e ▸ u F m, fun u F m => u _ ⟨F, m, rfl⟩⟩⟩
  have ac := w329186 (M := M) hT.1 h1 h2 h3
  have w309973 : ∀ o c, Differentiable ℂ fun s => w228282.co M (w754461 T Δ S s) (o, c) := fun o c => by
    simp only [fun s => (ac s).2 o c]
    exact (w915305 hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  refine (k T hT ne).2 Δ S h1 h2 h3 w173738 (fun f m => ?_) Y e he j
  filter_upwards [(eventually_all_finset 𝒢).2 h4, eventually_all.2 fun o =>
    (w309973 o (c₀ o)).continuous.continuousAt.eventually_ne (by rw [w486723]; exact ne o)] with s s1 s2
  exact (k _ ⟨(ac s).1, fun F u => (w294847 (h F u) a (hψ _ s2)).1 (s1 F u)⟩ s2).1 f m

theorem w742258 (flow : w499508) [Fintype ι] [Fintype κ] {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (hK : ∀ a ∈ (⊥ : Subfield ℂ), δ (v387176 𝒰 fun _ => a) = 0)
    {a : ℕ → ι → ℂ} (ha : ∀ i, δ (v387176 𝒰 (a · i)) = 0) {x : ℕ → ℂ → κ → ℂ} (tr : ∀ j, (fun s m => x m s j) ∈ w062698 δ)
    {𝒟 : κ → MvPolynomial κ ℚ} (w875373 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j, HasDerivAt (x m · j) (aeval (x m s) (𝒟 j)) s) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : MvPolynomial (ι ⊕ κ) ℤ, (∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0) →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (x m s)) f = 0 := by
  replace w875373 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (fun s => Sum.elim (a m) (x m s)) (fun j => aeval (Sum.elim (a m) (x m s))
      (Sum.elim (fun _ => 0) (fun j => rename .inr (MvPolynomial.map (algebraMap ℚ (⊥ : Subfield ℂ)) (𝒟 j))) j)) s := fun m =>
    (w875373 m).mono fun s hs => hasDerivAt_pi.2 (Sum.rec (fun i => (hasDerivAt_const s (a m i)).congr_deriv (map_zero _).symm) fun j =>
      (hs j).congr_deriv (by simp only [Sum.elim_inr, aeval_rename, Sum.elim_comp_inr, MvPolynomial.aeval_map_algebraMap]))
  replace tr : ∀ j, (fun s m => Sum.elim (a m) (x m s) j) ∈ w062698 δ := Sum.rec (fun i => w282048 (ha i)) tr
  refine (flow 𝒰 ⊥ _ (fun m => Sum.elim (a m) (x m 0)) _ (δ.restrictScalars ℤ) {f | ∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0} hK
    (fun j => w194181 (tr j) (.of_forall fun m => hasDerivAt_pi.1 (w875373 m).self_of_nhds j)) fun _ h => h).mono fun m hm f hf => ?_
  simpa only [MvPolynomial.aeval_map_algebraMap] using hm _ (analyticAt_iff_eventually_differentiableAt.2 ((w875373 m).mono
    fun s h => h.differentiableAt)) rfl (w875373 m) (MvPolynomial.map (algebraMap ℤ _) f) fun m =>
      (MvPolynomial.aeval_map_algebraMap _ _ _).trans (hf m)
theorem w861866 {Y : Type} [Fintype Y] [Fintype ι] {S : w334845} {D : w704127 S (w570889 r) (w810138.w529675 g M) Y} {T : ℕ → w300491 (g + r)} {𝒟} (L : w528174 D T 𝒟)
    (hD : D.v364617) [Nonempty (w810138.w529675 g M)] (h0 : v019152) (w730566 : w661951) (w290733 : w590347) (flow : w499508) (tan : w759575 g M)
    (hK : ∀ a ∈ (⊥ : Subfield ℂ), v387176 S.𝒰 (fun _ => a) ∈ D.k₀) (a : ℕ → ι → ℂ) (ha : ∀ i, v387176 S.𝒰 (a · i) ∈ D.k₀)
    (h : ∀ m (Δ : w300491 (g + r)) (Z : w300491 r), Δ.IsSymm → v918804 Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (ι ⊕ (w247873 g r M ⊕ Y)) ℤ,
      (∀ m, aeval (Sum.elim (a m) (w902116 D.c₀ D.e (T m))) f = 0) →
        ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (w902116 D.c₀ D.e (w754461 (T m) Δ Z s))) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), w902116 D.c₀ D.e (w754461 (T m) Δ Z s) j = w902116 D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.v537254 h0 w730566 w290733
  obtain ⟨Δ, G⟩ := L.v075571 tan δ
  obtain ⟨Z, w512847, tr⟩ := L.w033404 G h1 h2
  have ci := fun m => w098676 D.c₀ D.e (L.mem m) (G.1 m) (w512847 m)
  have ev := w742258 flow δ (fun a ha => w704127.w484959 δ (hK a ha)) (fun i => w704127.w484959 δ (ha i)) (x := fun m => w321856 D.c₀ D.e (T m) (Δ m) (Z m)) tr
    (𝒟 := v687841 D.c₀ D.e 𝒟 D.W) fun m => (eventually_all.2 fun o => w584159 (L.mem m).2 _ (w226452 (Δ m) o) (L.w286277.2 (L.ne m o))).mono
      fun s hs => w064944 _ _ (L.mem m) (G.1 m) (w512847 m) (L.w636601 m) hs
  have e : ∀ m s (f : MvPolynomial (ι ⊕ (w247873 g r M ⊕ Y)) ℤ), aeval (Sum.elim (a m) (w321856 D.c₀ D.e (T m) (Δ m) (Z m) s))
      (rename (Sum.map id w136914) f) = aeval (Sum.elim (a m) (w902116 D.c₀ D.e (w754461 (T m) (Δ m) (Z m) s))) f := fun m s f => by
    rw [aeval_rename, Sum.elim_comp_map, ci, Function.comp_id]
  have w069996 : (fun s m => w902116 D.c₀ D.e (w754461 (T m) (Δ m) (Z m) s) j) ∈ w062698 δ := by
    simp only [← ci]
    exact tr (w136914 j)
  have := w194181 (d := 0) w069996 (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq (h m _ _ (G.1 m).1 (G.1 m).2 (w512847 m)
    (fun f hf => (hm _ fun m => (e m 0 f).trans (by rw [w486723, hf])).mono fun s u => (e m s f).symm.trans u) j))
  simp only [w486723, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (w254167 (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (w254167 (L.l χ))).trans this)

theorem w539633 (𝔞 : w481439) (sz : w092648) (u1 : w383021) (w730566 : w661951) (flow : w499508) (w324956 : w642562.w078078) (w177334 : w564309) (tan : w856818) (w674115 : w315270)
    (w290733 : w590347) : w683756 := by
  classical
  intro g
  have h0 := 𝔞.h0
  have good := 𝔞.b.w043067
  have w841755 := 𝔞.b.w860498
  refine w228282.w143928.mono (w228282.w143928.v873474 (w228282.w143928.v873474 (sz g) (tan g)) (w228282.w143928.v873474 (w228282.w143928.v873474 (w674115 g) (good g))
    (show w143928 fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨w779472, sz⟩, tan⟩, ⟨w674115, c, 𝒯, hg⟩, h4⟩ r 𝔲 D ι _ 𝒢 h𝒢
  suffices H : ∀ θ, ∃ C : ℝ, ∀ a (p : w544874 D ⊥ (w142202 D 𝒢 a) θ) (α : ι → p.k), (∀ i, (α i : ℂ) = a i) →
      ht p.y ≤ C * (w909225 p.k + p.t + Module.finrank ℚ p.k + ht α) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun k k₁ _ _ α V hV T hT y t a2 a3 w560602 ⟨s, c, w747348, w583709, w462446⟩ w531508 w142267 => ?_⟩
    subst hV
    have w182631 := w846707 α
    choose c' hc' using ((w841755 g r M _ 𝒯 hg).off T w560602.1).2
    obtain ⟨p1, p2, w042049⟩ := w708056 k w142267
    refine (hC (s, fun o => if w228282.co M T (o, c o) = 0 then c' o else c o, {j | w228282.co M T j = 0}) _
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, bot_le, a2, a3, w560602, w531508, w142267, w747348, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩ α fun _ => rfl).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg w583709, if_neg ((w462446 μ hμ).trans_ne w583709), w462446 μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose a p α hα hp using fun m : ℕ => hn ((m : ℝ) + 1)
  clear hn
  have w862949 := fun m => w846707 (α m)
  have w358612 := fun m => w708056 _ (p m).wt
  have q0 : ∀ m, 0 < w909225 (p m).k + (p m).t + Module.finrank ℚ (p m).k + ht (α m) := fun m => by
    linarith [(w358612 m).1, (w358612 m).2.1, (w358612 m).2.2, w862949 m]
  have w627172 := fun a C a0 ha => w578772 (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : w334845 := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).w086941, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    w627172 _ 1 (fun m => add_nonneg (w358612 m).1 (w358612 m).2.2.le) fun m => by linarith [(w358612 m).2.1, w862949 m]⟩
  obtain ⟨k₀, k₁, u1, w780697, w991243, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := w344779 r 𝔲 s (p 0).bij
  obtain ⟨e₂, φ, he₂, hφ⟩ := w709681 D c₀ (p 0).w715738.1
  have pp : ∀ χ, w728383 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ w982834 g r := fun m => (p m).w715738.1
  have w919495 := fun m c => w450894 (fun e => (w674115 r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => w521492 (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : w247873 g r M ⊕ (w892880 r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = w902116 c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, w919495 m c₀ j⟩, fun _ _ => rfl⟩
  have w594299 : ∀ o c m, (z (.inl (o, c)) m : ℂ) = w228282.co M (p m).T (o, c) / w228282.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, w902116, Sum.elim_inl]
  have w872534 : ∀ c m, (z (.inl (none, c)) m : ℂ) = v455516 M (c₀ none) (v918804 (p m).T) c := fun c m => by
    rw [w594299, cn, cn, v455516]
  have w592866 : ∀ c, w721260 S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (w769369.2 (w627172 (fun m => w877789 (z (.inl (none, c)) m)) |w779472| (fun m => w307508 _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : w810138.w529675 g M × w810138.w529675 g M → (p m).k,
        ∀ c, (y c : ℂ) = w814753 M (v918804 (p m).T) c.1 / w814753 M (v918804 (p m).T) c.2 :=
      ⟨fun c => ⟨w814753 M (v918804 (p m).T) c.1 / w814753 M (v918804 (p m).T) c.2, by
        have := w919495 m (fun _ => c.2) (.inl (none, c.1))
        rwa [w902116, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [w872534, hy, v455516])]
    exact (w100778 y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(w358612 m).2.1, w862949 m]) (add_nonneg (w358612 m).1 (w358612 m).2.2.le) (abs_nonneg _)))
  have w220534 : ∀ a (h : ∀ m, a ∈ (p m).k), w721260 S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (w213528 k₀ (((v387176 S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have w482155 : ∀ m o, w317680 M (v918804 (p m).T) (c₀ o) (w226452 (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (w210605 (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := w177334 g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (v918804 (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (w226452 (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (w482155 m o)
    (fun c => ⟨w872534 c m, by rw [w594299, w210605 (hT m).1, w210605 (hT m).1, mul_div_mul_right _ _ (w994896.w714227 _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W w513829 using w324956 g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let w063846 : w704127 S (w570889 r) (w810138.w529675 g M) (w892880 r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => v261831 M 𝔲 (p m).T,
    fun m => (p m).t, fun m => w393554 (c₀ none) (p m).T (p m).k⟩
  have L : w528174 w063846 (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, w872534, hA, fun m c₁ => w513829 c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).w095070 (none, c) :))
      fun h => (p m).ne none (((p m).w095070 _).2 h), w220534 _ fun m => (p m).ζ, w592866⟩
  have hg := fun m => w407805 (c₀ := c₀) h0 (p m).w715738.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, w063846.gen j = w721260 S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (w810138.w529675 g M) := ⟨c₀ none⟩
  refine w861866 L (L.v014755 tan w177334 h4 hM u1 u4 (fun a ha => w780697.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => w991243 x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, w627172 _ 1 (fun m => (w358612 m).2.1) fun m => by linarith [(w358612 m).1, (w358612 m).2.2, w862949 m]⟩
    (fun j m m' h h' => h (((p m).w095070 j).2 (((p m').w095070 j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 w730566 w290733 flow tan
    (fun a ha => w220534 a fun m => bot_le (a := (p m).k.toSubfield) ha) a (fun i => w254167 (S := S) (hα · i) ▸ u1.ge (w769369.2
      (w627172 (fun m => w877789 (α m i)) 1 (fun m => w307508 _) fun m => by linarith [(w358612 m).1, (w358612 m).2.1, (w358612 m).2.2, w100778 (α m) i])))
    fun m Δ Y a1 a2 a3 w560602 => w810068 𝔞.l.w556812 h𝒢 hφ (p m).mem (p m).ne a1 a2 a3 (p m).w754461 (fun f hf => ?_) pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact w780697.ge (w572864 fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => w877789 (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : w063846.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (w769369 (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (w247873 g r M × w247873 g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, w231710.w711638 (z · m), Finset.sum_div]
  · have e : ∀ a (T : w300491 (g + r)), aeval (Sum.elim a (w902116 c₀ (Sum.elim e₁ e₂) T)) (bind₁ (Sum.elim (fun i => X (.inl i))
        fun i => rename (.inr ∘ Sum.map id .inr) (φ i)) f) = aeval (Sum.elim a fun i => aeval (w902116 c₀ e₂ T) (φ i)) f := fun a T => by
      rw [aeval_bind₁]
      refine congrArg (aeval · f) (funext (Sum.rec (fun i => aeval_X _ _) fun i => (aeval_rename _ _ _).trans ?_))
      exact congrArg (aeval · _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    exact (w560602 _ fun m => (e _ _).trans ((w294847 (h𝒢 f hf) _ (hφ _ (p m).ne)).2 ((p m).mem.2 f hf))).mono
      fun s u => (e _ _).symm.trans u

end w175273.w574571
