import P.M28213

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w494574.w561867
open v256363 w823593 Complex
open w459383 (w514462)

private theorem w257284 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem w291468 {X : Type} [TopologicalSpace X] {Ω : Set X} (w976298 : IsClopen Ω)
    {f : ℝ → X} (hf : Continuous f) {a : ℝ} (ha : f a ∈ Ω) (b : ℝ) : f b ∈ Ω := by
  have h : f ⁻¹' Ω = univ := (w976298.preimage hf).eq_univ ⟨a, ha⟩
  have hb : b ∈ f ⁻¹' Ω := h ▸ mem_univ b
  exact hb

private theorem w198657 {a : ℕ → ℝ} (ha : StrictMono a) {z : ℝ} {s t : ℕ}
    (hs : z ∈ Ioo (a s) (a (s + 1))) (ht : z ∈ Ioo (a t) (a (t + 1))) : s = t := by
  by_contra w713276
  rcases Nat.lt_or_gt_of_ne w713276 with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private theorem w159969 {n : ℕ} {y z : Fin n → ℂ}
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) (p : Fin n) : ∃ i, y p = z i := by
  have w432456 : (∏ i, (X - C (z i))).eval (y p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at w432456
  obtain ⟨i, -, hi⟩ := w432456
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

variable {k d n : ℕ}

private theorem w702061 {u : ℂ → w490443 k d n} {r : ℝ} {x : ℝ → w514595 k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem w479840 {u : ℂ → w490443 k d n} {r : ℝ} {x : ℝ → w514595 k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem w085180 (w265778 : w897473) (w778486 : w514462) (w248515 : w237409)
    (w461863 : w924574) (w512771 : w020273) (w925447 : w610639) (Q : w653334 k d n)
    (A : v298554 (w514595 k (d + 2) n)) (Ω : Set (w514595 k (d + 2) n)) (v : Fin k) (hQ : Q.w163708 A Ω v)
    (u : ℂ → w490443 k (d + 2) n) (hu : AnalyticAt ℂ u 0) (hgen : (u 0).w206673) (hn : ¬(u 0).v645707)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).w767388) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (w469651 : w164579 (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → w514595 k (d + 2) n, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬v296056 A x 1 := by
  classical
  have w513829 := w248515 k (d + 2) n (d + n + 2) Q.pos (by omega)
  have hb : AnalyticAt ℂ (fun s => w802733 (d + n + 2) (u s)) 0 := (w513829.1 (u 0) (mem_univ _)).comp hu
  obtain ⟨N, y, hN, hy, w728137⟩ := w265778.w531746 (d + n + 2) (fun s => w802733 (d + n + 2) (u s)) hb
    (hg.mono fun s hs => (w513829.2 (u s)).2.1 hs)
  have w034449 : v730958 (w802733 (d + n + 2) (u 0)) = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using w728137.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => by
    have w432456 : (v730958 (w802733 (d + n + 2) (u 0))).eval (y 0 i) = 0 := by
      rw [w034449, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [(w513829.2 (u 0)).1, eval_mul, mul_eq_zero] at w432456
    rcases w432456 with h | h
    · exact w469651.1.2.2 (y 0 i) (Or.inr h)
    · rw [eval_prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨p, -, hp⟩ := h
      obtain ⟨t, ht, w167635⟩ := w469651.2 p
      refine ⟨t, ht, ?_⟩
      rw [← w167635]
      simpa [sub_eq_zero] using hp
  choose τ w781119 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    w198657 w469651.1.1 (w469651.1.2.1 t ht) (h ▸ w469651.1.2.1 t' ht')
  have w462571 : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [w462571.eventually hg, nhdsWithin_le_nhds w728137] with s hs hps
    have h := (w513829.2 (u (s ^ N))).2.1 hs
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have w795422 : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (w781119 i) _ (w781119 j) h]
  obtain ⟨ω, hω⟩ := w265778.nested (d + n + 2) Q.R' y hy hinj w795422
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact w469651.1.2.1 _ (w781119 i)))
  obtain ⟨O, hO, w415848⟩ := w512771 k d n Q (u 0) L a β w469651
  obtain ⟨O', w494166, hNN⟩ := w925447 k d n Q (u 0) L a β w469651
  have w752278 : ∀ᶠ s in 𝓝 (0 : ℂ), (u s ∈ O ∧ u s ∈ O') ∧ ContinuousAt u s :=
    ((hu.continuousAt.eventually_mem hO).and (hu.continuousAt.eventually_mem w494166)).and
      (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
  have w432456 : Tendsto (fun r : ℝ => r ^ (N : ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Real.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg N))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))] at h
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _
  filter_upwards [w432456.eventually (hω.and (w257284 (w728137.and hcol))),
    w257284 w752278, self_mem_nhdsWithin] with r hρ hr hr0 x hx0 hx w139471
  obtain ⟨w901278, w645889⟩ := hρ
  have w821099 : (r ^ (N : ℝ)⁻¹) ^ N = r := Real.rpow_inv_natCast_pow (le_of_lt hr0) hN.ne'
  have hxc := w702061 hx fun θ => (hr θ).2
  have hxp := w479840 hx
  have w174560 : v296056 A (fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) 1 := by
    simpa using ((w265778.w081456 _ A 1).1 x hxc).2 hxp w139471 (N * ω) (N * k.factorial)
  have w720275 : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have w561916 := w291468 hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have w206123 : Continuous fun θ => Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) :=
    (w461863 k d n Q).1.comp w720275
  obtain ⟨φ, hφ, -⟩ := ((w265778.w535803 _ _ Q.R'.K Q.R'.cocycle).1 _ w206123).1
  have hfix := ((hQ.2 _ φ 1 w720275 w561916 hφ w174560).1).1 rfl
  have w565823 : ∀ θ : ℝ, v730958 (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ))).1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (w645889 (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, w821099] at h
    rw [Q.all_eq, hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, w895881, hl, w159470⟩ := w901278 k.factorial _ φ w565823 hφ
  have hclosed := w778486.w542300 (d + n) (Fin k) _ k.factorial col ψ l (Nat.factorial_pos k) (by simp) hmono w895881
    hl (hφψ ▸ hfix)
  have w668671 : (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O ∧
      (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O' := by
    rw [hx]
    exact (hr _).1
  obtain ⟨w296623, w539611⟩ := (w415848 _ w668671.1).1
  have w036682 : ∀ p, ∃ i, Q.R'.y (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0))) p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ w296623 p = τ i := fun p => by
    obtain ⟨i, hi⟩ := w159969 ((Q.R'.prod _).symm.trans (w565823 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, w198657 w469651.1.1 ((w539611.2 p).2) ?_⟩
    rw [hi]
    exact (w645889 ω).2 i
  have w789555 : ∀ p q, col p = col q ↔ w296623 p = w296623 q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := w036682 p
    obtain ⟨j, hj, w226671⟩ := w036682 q
    rw [w159470 p q i j hi hj, hpi, w226671, hτ i, hτ j]
    exact ⟨fun h => hβ _ (w781119 i) _ (w781119 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have w150941 : ∀ p, v108763 w296623 p = v108763 col p := fun p => by
    ext j
    simp [v108763, w789555]
  exact hn ((hNN _ w668671.2 w296623 w539611).2 hgen fun p w => w150941 p ▸ hclosed p w)

theorem w669164 : w260977 := by
  intro w265778 w778486 w248515 w141233 w461863 w075442 w512771 w925447 k d n Q A Ω v hQ u hu hgen hn hg
  obtain ⟨η, L, a, β, w469651⟩ := w075442 k (d + 2) n (u 0) Q.pos
  have hS := w141233 k (d + 2) n
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have w926297 : ∀ (κ : ℂ) (w : w490443 k (d + 2) n), κ ≠ 0 → ((w.v563462 κ).w767388 ↔ w.w767388) := fun κ w hκ =>
    ((hS.2 w κ).2.2.1 hκ).2.1
  have w286148 : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => (u s).v563462 (Complex.exp (η * Complex.I))) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × w490443 k (d + 2) n => w.2.v563462 w.1)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) w286148
  have w728969 : ((u 0).v563462 (Complex.exp (η * Complex.I))).w206673 := ((hS.2 (u 0) _).2.2.1 hκ).2.2.2 hgen
  have hn' : ¬((u 0).v563462 (Complex.exp (η * Complex.I))).v645707 := fun h =>
    hn (((hS.2 (u 0) _).2.2.1 hκ).1.1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ((u s).v563462 (Complex.exp (η * Complex.I))).w767388 :=
    hg.mono fun s hs => (w926297 _ _ hκ).2 hs
  have hA := w085180 w265778 w778486 w248515 w461863 w512771 w925447 Q A Ω v hQ _ hu' w728969 hn'
    hg' w469651
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, w257284 hE] with r hr hc x g hx0 hx w139471 hg1
  subst hg1
  have hxc := w702061 hx hc
  let H : ℝ × ℝ → w514595 k (d + 2) n := fun p =>
    ⟨(x p.1).1.v563462 (Complex.exp ((p.2 * η : ℝ) * Complex.I)), (w926297 _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have w069535 : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × w490443 k (d + 2) n => w.2.v563462 w.1) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have w049415 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := w479840 hx 0
    rw [zero_add] at h
    simp only [H, h]
  have w152520 : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have w714409 := (w265778.w081456 _ A 1).2 H w069535 w049415 (w152520 ▸ w139471)
  have w235660 : H (0, 1) ∈ Ω := w291468 hQ.1 (f := fun t => H (0, t))
    (w069535.comp (by fun_prop)) (a := 0) (by simpa only [w152520] using congrFun w152520 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) w235660 (fun θ => by simp [H, hx]) w714409

end w439130.w705092.w494574.w561867
