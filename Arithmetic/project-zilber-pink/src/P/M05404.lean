import P.M78183
import P.M47058
import P.M96150
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology w810138
open w810138.w468798 (w541248 sym w074208)
open MvPolynomial (X aeval rename)

theorem w014145 {𝒰 : Ultrafilter ℕ} (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) {ζ : ℂ} {n : ℕ}
    (h : ζ ^ (n + 1) = 1) : δ (fun _ => ζ : ℕ → ℂ) = 0 := by
  let G := w656176 𝒰 fun _ => RingHom.id ℂ
  have a1 := δ.leibniz_pow (G ζ) (n + 1)
  rw [← map_pow, h, map_one, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_pow,
    ← map_natCast G, ← map_mul] at a1
  refine (mul_eq_zero.1 a1.symm).resolve_left ((_root_.map_ne_zero G).2 (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
    (pow_ne_zero _ ?_)))
  rintro rfl
  simp at h

theorem w381336 {M : ℕ} (M0 : 0 < M) : w642562.w882505 M ^ (8 * M ^ 2 - 1 + 1) = 1 := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  rw [Nat.sub_add_cancel (show 0 < 8 * M ^ 2 by positivity), w642562.w882505, ex, ← Complex.exp_nat_mul]
  refine Eq.trans (congrArg exp ?_) Complex.exp_two_pi_mul_I
  push_cast
  field_simp

theorem w360568 (w079641 : v972529) (w367541 : w468798.w153466) (w266215 : w468798.w490032) (w030712 : w468798.w710860) (c0 : w468798.v458626) (ci : w468798.w218678) (dq : w527224.w721935) (w066881 : w867821)
    (w894543 : w907858) (w743280 : w008834) (w747348 : w971503) (good : w101002) (w841755 : w701186) (gc : w475022) (cl : w473844) : w856818 := by
  intro g
  obtain ⟨M₀, h₀, hM⟩ := good g
  refine ⟨M₀, h₀, fun M M0 hd r 𝒰 T w173161 δ hT h1 h2 => ?_⟩
  obtain ⟨c', 𝒯, w113447⟩ := hM M M0 hd
  have b := w841755 g r M c' 𝒯 w113447
  have U := w139439.w317477 w079641 w367541 w030712 w066881 w894543 w747348 b
  obtain ⟨𝔭, -, hp⟩ := (w743280 g r).2.1
  obtain ⟨c₀, hc₀⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun m => (b.off _ (hT m)).2 none)
  obtain ⟨𝓔, w926895, E2⟩ := w139439.v294300 dq (Y := w982834 g r) (θ := w228282.co M) (ζ := w642562.w882505 M)
    (O := fun x => w932892 𝒯 x) (fun x o => (hp _ (hT 0)).2.1 ▸
      (cl g r M c' 𝒯 w113447 𝔭 _ (hp _ (hT 0)).1).2.2.2 x o) (fun σ u p v => (gc g r M w113447.w441847.1 w113447.w670872 σ (by
        rw [w954241.w317357, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2) (none, c₀)
  have hz : δ (fun _ => w642562.w882505 M : ℕ → ℂ) = 0 := w014145 δ (w381336 M0)
  have w427780 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ k, w228282.co M (T m) k ≠ 0 → ∀ᶠ m' in (𝒰 : Filter ℕ), w228282.co M (T m') k ≠ 0 :=
    eventually_all.2 fun k => (𝒰.em fun m => w228282.co M (T m) k ≠ 0).elim (fun h => .of_forall fun _ _ => h)
      fun h => h.mono fun _ a a' => absurd a' a
  filter_upwards [hc₀, w427780, w888596 (δ := δ) c0 (fun m (o : Option (w247873 g r M × w247873 g r M)) => o.elim (w642562.w882505 M) (w022064 (w228282.co M (T m))))
    (fun m o => o.elim 0 (w173161 m)) {none} (by rintro (_ | j); exacts [hz, h1 j]) (by rintro _ rfl m; rfl)]
    with m n0 pm ⟨x, x1, w838305, w862646, w023185, w330657⟩
  have w605006 : sym (w074208 (T m)) = T m := w954241.w809892 (hT m).1
  have v0 : w074208 (T m) ∈ {v : w541248 (g + r) | sym v ∈ w982834 g r} := show sym _ ∈ w982834 g r by rw [w605006]; exact hT m
  let y : ℂ → w247873 g r M → ℂ := fun s k => x s (some (k, (none, c₀)))
  have xa := analyticAt_pi_iff.1 x1
  have w223984 : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun k => xa _
  have w253539 : ∀ k, y 0 k = w228282.co M (T m) k / w228282.co M (T m) (none, c₀) := fun k => congrFun w838305 _
  have on : w139439.w662836 {v : w541248 (g + r) | sym v ∈ w982834 g r} (fun v => w228282.co M (sym v)) (none, c₀) (w074208 (T m)) (y 0) :=
    ⟨v0, by simpa only [w605006] using n0, funext fun k => by simp only [F.v343061, w605006, w253539]⟩
  obtain ⟨ψ, w997924, w693812, w587725⟩ := U.lift ci w266215 on
  have w155750 : ψ (y 0) = w074208 (T m) := on.2.2 ▸ w693812.self_of_nhds
  have ne : ∀ k, w228282.co M (T m) k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((w253539 k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, w932892 𝒯 (y s) := by
    obtain ⟨⟨V, hV, a1⟩, a2⟩ := b.off _ (hT m)
    choose c hc using a2
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (hc o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c o, s2 o⟩⟩
  have w228561 : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (x s) (rename (Option.map (·, (none, c₀))) f) = 0 :=
    𝓔.eventually_all.2 fun f hf => w330657 _ (hc₀.mono fun m' hm' => by
      rw [MvPolynomial.aeval_rename, ← w926895 _ (hT m') hm' f hf]
      congr 2
      funext o; cases o <;> rfl)
  have w384715 : ∀ᶠ s in 𝓝 0, w139439.w662836 {v : w541248 (g + r) | sym v ∈ w982834 g r} (fun v => w228282.co M (sym v)) (none, c₀) (ψ (y s)) (y s) := by
    filter_upwards [off, w228561, w023185, w223984.continuousAt.eventually w587725] with s s1 s2 w624511 w886459
    obtain ⟨τ, t1, t2, w823203⟩ := E2 (y s) (fun f hf => by
      rw [← s2 f hf, MvPolynomial.aeval_rename]
      congr 2
      funext o
      cases o
      exacts [(w624511 none rfl).symm, rfl]) s1
    have := w954241.w809892 t1.1
    exact w886459 ⟨w074208 τ, show sym _ ∈ w982834 g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.v343061, this] using congrFun w823203 k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (w997924.comp w223984).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => w074208 (T m) + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (w074208 (T m))
  have sl : ∀ s : ℂ, sym (w074208 (T m) + s • w) = T m + s • sym w := fun s =>
    ((w954241.w574846 _).map_add _ _).trans (congrArg₂ (· + ·) w605006 ((w954241.w574846 _).map_smul _ _))
  have w032096 := analyticAt_pi_iff.1 (U.w464246 _ v0)
  have main : ∀ j : w247873 g r M × w247873 g r M, w228282.co M (T m) j.2 ≠ 0 →
      HasDerivAt (fun s : ℂ => w022064 (w228282.co M (T m + s • sym w)) j) (w173161 m j) 0 := fun j hj => by
    have a1 := ((w032096 j.1).fun_div (w032096 j.2) (by simpa only [w605006] using hj)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw w155750.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    have w560602 : HasDerivAt (fun s => x s (some j)) (w173161 m j) 0 := hasDerivAt_pi.1 w862646 (some j)
    rw [← (a2.congr_of_eventuallyEq ?_).unique w560602]
    · simp only [Function.comp_def, sl] at a3
      exact a3
    filter_upwards [w384715, ne _ hj, w330657 (X (some j) * X (some (j.2, (none, c₀))) - X (some (j.1, (none, c₀))))
      ((pm _ hj).mono fun m' hm' => by
        simp only [map_sub, map_mul, MvPolynomial.aeval_X, Option.elim, w022064]
        rw [div_mul_div_cancel₀ hm', sub_self])] with s s1 s2 w624511
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at w624511
    show _ = w228282.co M (sym (ψ (y s))) j.1 / w228282.co M (sym (ψ (y s))) j.2
    rw [congrFun s1.eq j.1, congrFun s1.eq j.2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ s1.2.1, eq_div_iff s2]
    exact sub_eq_zero.1 w624511
  refine ⟨sym w, w143684 w, ?_, main⟩
  have d0 := (w032096 (none, c₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => w228282.co M (sym v) (none, c₀)) (w074208 (T m)) w = D at d0
  refine w113447.base.w729444 (v918804 (T m)) (hT m).2 _ (D / w228282.co M (T m) (none, c₀)) ((w143684 w).submatrix _) fun i => ?_
  have a1 := (main ((none, i), (none, c₀)) n0).fun_mul d0
  rw [h2, zero_mul, zero_add, zero_smul, add_zero] at a1
  rw [← (((w747348 g r).1 _ (hT m)).2.2.2 M (none, i)).2, div_mul_comm]
  refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
  filter_upwards [ln.continuousAt.eventually_mem (U.op.mem_nhds (by simpa using v0)),
    d0.continuousAt.eventually_ne (by simpa using n0)] with s s1 s2
  have w624511 : T m + s • sym w ∈ w982834 g r := sl s ▸ s1
  rw [w022064, div_mul_cancel₀ _ s2, (((w747348 g r).1 _ w624511).2.2.2 M (none, i)).2]
  rfl

end w228282.w642562
