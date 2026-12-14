import P.M83199
import P.M64927
import P.M86612
import P.M25060
import P.M28618
import P.M47489
import P.M49650

open MvPolynomial Matrix Filter Topology
open scoped LaurentSeries

namespace w439130.w705092.w151119

open w438592.w643926.w092378

private theorem w126513 {k : ℕ} (P : MvPolynomial (Fin k) ℂ) {W : Fin k → ℂ⸨X⸩}
    (hW : ∀ j, W j ∈ v758082) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    aeval W P ∈ v758082 ∧ w021680 (aeval W P) s = eval (fun j => w021680 (W j) s) P := by
  let W' : Fin k → v758082 := fun j => ⟨W j, hW j⟩
  have h1 : aeval W P = v758082.val (aeval W' P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  refine ⟨h1 ▸ (aeval W' P).2, ?_⟩
  rw [h1]
  have h2 := w032054 s hs hs1 (aeval W' P)
  have h3 : (fun i => w583739 s hs hs1 (W' i)) = fun j => w021680 (W j) s :=
    funext fun j => w032054 s hs hs1 (W' j)
  rw [Subalgebra.coe_val, ← h2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h3, aeval_def,
    Algebra.algebraMap_self]
  rfl

private theorem w018350 {f : ℂ⸨X⸩} (hf : f ∈ v758082) (w029106 : f ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), w021680 f s ≠ 0 := by
  have ht := w438592.w643926.w263397.w591979 hf f.order
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  have w713276 : f.coeff f.order ≠ 0 := fun h => w029106 (HahnSeries.coeff_order_eq_zero.mp h)
  filter_upwards [ht.eventually_ne w713276] with s hs h0
  exact hs (by simp only [w021680] at h0; rw [h0, zero_mul])

private theorem w406326 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ p s := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
    simpa using hs
  obtain ⟨s, hs1, w344415, w874173⟩ := (h1.and (h.and self_mem_nhdsWithin)).exists
  exact ⟨s, w874173, hs1, w344415⟩

private theorem w165609 {a b : ℂ⸨X⸩} (ha : a ∈ v758082) (hb : b ∈ v758082) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : w021680 (a * b) s = w021680 a s * w021680 b s := by
  have := map_mul (w583739 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [w032054, w032054, w032054] at this

private theorem w964777 {a b : ℂ⸨X⸩} (ha : a ∈ v758082) (hb : b ∈ v758082) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : w021680 (a - b) s = w021680 a s - w021680 b s := by
  have := map_sub (w583739 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [w032054, w032054, w032054] at this

private theorem w217427 {a : ℂ⸨X⸩} (ha : a ∈ v758082) (k : ℕ) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : w021680 (a ^ k) s = w021680 a s ^ k := by
  have := map_pow (w583739 s hs hs1) ⟨a, ha⟩ k
  rwa [w032054, w032054] at this

private theorem w952164 {u v : Fin 3 → ℂ⸨X⸩} (hu : ∀ j, u j ∈ v758082)
    (w573381 : ∀ j, v j ∈ v758082) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (∀ j, (u ⨯₃ v) j ∈ v758082) ∧
      (fun j => w021680 ((u ⨯₃ v) j) s) = (fun j => w021680 (u j) s) ⨯₃ (fun j => w021680 (v j) s) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp only [cross_apply] <;>
      exact sub_mem (mul_mem (hu _) (w573381 _)) (mul_mem (hu _) (w573381 _))
  · ext j
    fin_cases j <;> simp only [cross_apply] <;>
      simp [w964777 (mul_mem (hu _) (w573381 _)) (mul_mem (hu _) (w573381 _)) hs hs1,
        w165609 (hu _) (w573381 _) hs hs1]

private theorem v601609 {k : ℕ} (v : Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) : aeval v p = eval v p := by
  rw [aeval_def, Algebra.algebraMap_self]; rfl

private theorem w254229 (s : ℂ) : w021680 0 s = 0 := by simp [w021680]

theorem w218761 : w587632 := by
  intro _ w035544 δ a n G H H' x X ρ c y z m hδ hG w391614 hx w751357 hy hz hyw hzw hc w562137 hH w837062 w231329 w117876 w564680
  obtain ⟨w162600, w966046, w435011, w001101, w168253⟩ := w751357
  rcases le_or_gt m 0 with hm | hm
  · have : 0 ≤ ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ := by positivity
    nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 3 := ⟨δ - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at w564680 ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxi : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  have w263560 : ∀ j, ∀ n < 0, (X j).coeff n = 0 := fun j n hn => (w966046 j).2 n hn
  have hyc : y ∈ v758082 := w010071 y hyw
  have w100591 : z ∈ v758082 := w010071 z hzw
  set W : Fin 3 → ℂ⸨X⸩ := c • X with w591657
  have w292249 : ∀ j, W j ∈ v758082 := fun j =>
    Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption) (w562137 j)
  have w040182 : ∀ j, LaurentSeries.derivative ℂ (W j) ∈ v758082 := fun j => by
    have := w292249 j
    rw [w569713] at this ⊢
    exact fun s hs hs1 => w438592.w643926.w263397.w517615 this hs hs1
  have w541321 : aeval W G = 0 := by
    rw [w591657, w438592.w643926.v178736.w465852 hG, w162600, mul_zero]
  have w676292 : y * aeval W H' = z * aeval W H := by
    rw [w591657, w438592.w643926.v178736.w465852 hH,
      w438592.w643926.v178736.w465852 w837062]
    linear_combination c ^ n * w117876
  have w473465 : aeval W H' ≠ 0 := by
    rw [w591657, w438592.w643926.v178736.w465852 w837062]
    exact mul_ne_zero (pow_ne_zero _ hc) w231329
  have w937052 : (fun j => LaurentSeries.derivative ℂ (W j)) =
      LaurentSeries.derivative ℂ c • X + c • fun j => LaurentSeries.derivative ℂ (X j) := by
    funext j
    simp only [w591657, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact w438592.w643926.w876944.v269615 c (X j)
  have w537714 : w466165 G W = c ^ (e + 2) • w466165 G X := by
    funext j
    simp only [w466165, w591657, Pi.smul_apply, smul_eq_mul]
    rw [w438592.w643926.v178736.w465852 (hG.pderiv (i := j))]
    rfl
  have w797203 : W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j)) = (c ^ 2 * ρ) • w466165 G X := by
    rw [w937052, w591657]
    simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, w168253, smul_zero, zero_add,
      smul_smul]
    ring_nf
  set σ : ℂ⸨X⸩ := ρ * X i ^ e with w978826
  set P : Fin 3 → ℂ⸨X⸩ := fun j =>
    (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e with w799076
  have hPQ : ∀ j, P j = σ * w466165 G W j := by
    intro j
    show (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e = σ * w466165 G W j
    rw [w797203, w537714]
    simp only [w591657, Pi.smul_apply, smul_eq_mul, w978826]
    ring
  have hσ : σ = aeval ![ρ, X i] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) ℂ) := by
    simp [w978826]
  have w632798 : ∀ k : Fin 2, ∀ n < 0, (![ρ, X i] k).coeff n = 0 := by
    intro k n hn
    fin_cases k
    · exact w435011 n hn
    · exact w263560 i n hn
  have w769806 : ∀ n < 0, σ.coeff n = 0 := fun n hn => by
    rw [hσ]; exact w438592.w643926.v178736.w363335 _ _ w632798 hn
  have w732630 : σ.coeff 0 = ρ.coeff 0 * x i ^ e := by
    rw [hσ, w438592.w643926.v178736.w692738 _ _ w632798]
    simp [(w966046 i).1]
  have w416328 : x i ≠ 0 := by
    intro h0
    apply hx
    have : ‖x‖ = 0 := by rw [← hxi, h0, norm_zero]
    exact norm_eq_zero.mp this
  have w626891 : σ.coeff 0 ≠ 0 := by
    rw [w732630]; exact mul_ne_zero w001101.ne_zero (pow_ne_zero _ w416328)
  have w355918 : σ ≠ 0 := fun h => w626891 (by rw [h, HahnSeries.coeff_zero])
  have w266987 : σ.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero w626891) (le_of_not_gt fun h => ?_)
    exact w355918 (HahnSeries.coeff_order_eq_zero.mp (w769806 _ h))
  have hfx : (fun j => (X j).coeff 0) = x := funext fun j => (w966046 j).1
  have w895189 : eval x G = 0 := by
    have := w438592.w643926.v178736.w692738 G X w263560
    rw [w162600, HahnSeries.coeff_zero, hfx] at this
    exact this.symm
  obtain ⟨j, hj⟩ : ∃ j, eval x (pderiv j G) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (w391614 ℂ (RingHom.id ℂ) x w895189 hcon)
  have w868916 : (w466165 G X j).coeff 0 ≠ 0 := by
    have := w438592.w643926.v178736.w692738 (pderiv j G) X w263560
    rw [hfx] at this
    simp only [w466165]
    rw [this]
    exact hj
  have w759951 : w466165 G W j ≠ 0 := by
    rw [w537714, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hc) fun h => w868916 (by rw [h, HahnSeries.coeff_zero])
  have w305288 : (w466165 G W j).coeff (w466165 G W j).order ≠ 0 := fun h =>
    w759951 (HahnSeries.coeff_order_eq_zero.mp h)
  have w407867 : P j ≠ 0 := by rw [hPQ]; exact mul_ne_zero w355918 w759951
  have w966223 : (P j).order = (w466165 G W j).order := by
    rw [hPQ, HahnSeries.order_mul w355918 w759951, w266987, zero_add]
  have w248363 : (P j).coeff (w466165 G W j).order = σ.coeff 0 * (w466165 G W j).coeff (w466165 G W j).order := by
    have := HahnSeries.coeff_mul_order_add_order σ (w466165 G W j)
    rw [w266987, zero_add, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, w266987, ← hPQ] at this
    exact this
  have w117673 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have w175855 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have w308144 := (w952164 w292249 w040182 w117673 w175855).1
  have w544475 : ∀ k, w466165 G W k ∈ v758082 := fun k => (w126513 (pderiv k G) w292249 w117673 w175855).1
  have w022361 : ∀ k, P k ∈ v758082 := fun k => mul_mem (w308144 k) (pow_mem (w292249 i) e)
  set w696482 : ℂ → Fin 3 → ℂ := fun s k => w021680 (W k) s with w546115
  have w203237 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, HasDerivAt (fun t => w021680 (W k) t)
      (w021680 (LaurentSeries.derivative ℂ (W k)) s) s :=
    fun s hs hs1 k => w438592.w643926.w263397.v691828 (w292249 k) hs hs1
  have hderiv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      deriv w696482 s = fun k => w021680 (LaurentSeries.derivative ℂ (W k)) s := by
    intro s hs hs1
    rw [deriv_pi fun k => (w203237 s hs hs1 k).differentiableAt]
    funext k; exact (w203237 s hs hs1 k).deriv
  have w460178 : DifferentiableOn ℂ w696482 {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (differentiableAt_pi.2 fun k => (w203237 s hs.1 hs.2 k).differentiableAt).differentiableWithinAt
  have w973269 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, w466165 G (w696482 s) k = w021680 (w466165 G W k) s := by
    intro s hs hs1 k
    show aeval (w696482 s) (pderiv k G) = w021680 (aeval W (pderiv k G)) s
    rw [(w126513 (pderiv k G) w292249 hs hs1).2]
    exact v601609 _ _
  have hPf : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k,
      (w696482 s ⨯₃ deriv w696482 s) k * w696482 s i ^ e = w021680 (P k) s := by
    intro s hs hs1 k
    rw [hderiv s hs hs1, ← (w952164 w292249 w040182 hs hs1).2]
    simp only [w799076]
    rw [w165609 (w308144 k) (pow_mem (w292249 i) e) hs hs1, w217427 (w292249 i) e hs hs1]
  have w606179 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → eval (w696482 s) G = 0 := by
    intro s hs hs1
    rw [← (w126513 G w292249 hs hs1).2, w541321, w254229]
  have w031074 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k l,
      (w696482 s ⨯₃ deriv w696482 s) k * w696482 s i ^ (e + 3 - 3) * w466165 G (w696482 s) l =
        (w696482 s ⨯₃ deriv w696482 s) l * w696482 s i ^ (e + 3 - 3) * w466165 G (w696482 s) k := by
    intro s hs hs1 k l
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hPf s hs hs1, w973269 s hs hs1, w973269 s hs hs1,
      ← w165609 (w022361 k) (w544475 l) hs hs1, ← w165609 (w022361 l) (w544475 k) hs hs1, hPQ, hPQ, mul_right_comm]
  have hlim : Tendsto (fun s => (w696482 s ⨯₃ deriv w696482 s) j * w696482 s i ^ (e + 3 - 3) / w466165 G (w696482 s) j)
      (𝓝[≠] 0) (𝓝 (σ.coeff 0)) := by
    have w038255 := w438592.w643926.w263397.w591979 (w022361 j) (w466165 G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (w966223 ▸ hn))
    have w342257 := w438592.w643926.w263397.w591979 (w544475 j) (w466165 G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
    have ht := w038255.div w342257 w305288
    rw [w248363, mul_div_cancel_right₀ _ w305288] at ht
    refine ht.congr' ?_
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
      simpa using hs
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, w973269 s hs hs1]
    exact mul_div_mul_right _ _ (zpow_ne_zero _ hs)
  have w016095 : aeval W H' ∈ v758082 := (w126513 H' w292249 w117673 w175855).1
  have w403411 : aeval W H ∈ v758082 := (w126513 H w292249 w117673 w175855).1
  have w779559 : DifferentiableOn ℂ (w021680 (aeval W H')) {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (w438592.w643926.w263397.v691828 w016095 hs.1 hs.2).differentiableAt.differentiableWithinAt
  have w767044 := w406326 (w018350 w016095 w473465)
  have w655769 : W i ≠ 0 := by
    simp only [w591657, Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc fun h => w416328 ?_
    rw [← (w966046 i).1, h, HahnSeries.coeff_zero]
  have w339715 : ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ < 1 ∧ w696482 s ≠ 0 := by
    obtain ⟨s, hs, hs1, w217322⟩ := w406326 (w018350 (w292249 i) w655769)
    exact ⟨s, hs, hs1, fun h => w217322 (congrFun h i)⟩
  have w545903 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      w021680 y s * eval (w696482 s) H' = w021680 z s * eval (w696482 s) H := by
    intro s hs hs1
    rw [← (w126513 H' w292249 hs hs1).2, ← (w126513 H w292249 hs hs1).2,
      ← w165609 hyc w016095 hs hs1, ← w165609 w100591 w403411 hs hs1, w676292]
  have hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 →
      w021680 (aeval W H') s ≠ 0 → w021680 (aeval W H') t ≠ 0 →
      w696482 s ≠ 0 → w696482 t ≠ 0 → w696482 s ⨯₃ w696482 t = 0 → s = t := by
    intro s t hs w281954 ht w579674 w136683 w774704 hWs _ hst
    have hs1 : ‖s‖ < 1 := by linarith
    have w038255 : ‖t‖ < 1 := by linarith
    obtain ⟨τ, hτ⟩ := w438592.w643926.v178736.w413891 hWs hst
    rw [(w126513 H' w292249 hs hs1).2] at w136683
    rw [(w126513 H' w292249 ht w038255).2] at w774704
    have e1 := w545903 s hs hs1
    have e2 := w545903 t ht w038255
    have w890153 : ∀ (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous n →
        eval (w696482 t) Q = τ ^ n * eval (w696482 s) Q := by
      intro Q hQ
      rw [hτ, ← v601609, ← v601609,
        w438592.w643926.v178736.w465852 hQ]
    rw [w890153 H' w837062, w890153 H hH] at e2
    rw [w890153 H' w837062] at w774704
    have w147330 : τ ^ n ≠ 0 := left_ne_zero_of_mul w774704
    have w694113 : w021680 y t * eval (w696482 s) H' = w021680 z t * eval (w696482 s) H := by
      apply mul_left_cancel₀ w147330
      linear_combination e2
    refine w438592.w643926.w582178.w345241 hy.1 hy.2 hz.1 hz.2 hyw hzw
      hs w281954 ht w579674 ?_
    apply mul_right_cancel₀ w136683
    change w021680 y s * w021680 z t * _ = w021680 y t * w021680 z s * _
    linear_combination w021680 z t * e1 - w021680 z s * w694113
  have hb := w438592.w643926.w857697.w045383 (e + 3) hδ G hG w391614 m hm w564680 w696482 w460178
    w606179 w339715 i (σ.coeff 0) w031074 j hlim (w021680 (aeval W H')) w779559 w767044 hinj w035544
  rw [w732630, norm_mul, norm_pow, hxi] at hb
  have hpi := Real.pi_gt_three
  have w190203 : 0 ≤ ‖x‖ ^ e * ‖ρ.coeff 0‖ * m := by positivity
  have w423175 : (‖x‖ ^ e * ‖ρ.coeff 0‖ * m) ^ 2 ≤ 40000 * ((e + 3 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 ≤
        Real.pi * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 := by
      gcongr
    nlinarith
  have hd : (3 : ℝ) ≤ ((e + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  nlinarith

end w439130.w705092.w151119
