import Mathlib
import P.M45041
import P.M09811

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w123888

open w733392.w556726 w733392.w556726.Z Filter Topology

noncomputable section

theorem w802126 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have hs : (L.lattice : Set ℂ) ⊆
      Set.range (fun q : ℤ × ℤ => (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), e⟩
  exact (Set.countable_range _).mono hs

theorem w035705 : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

theorem w678225 (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((w802126 L).isConnected_compl_of_one_lt_rank w035705).isPreconnected

theorem w502233 (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

theorem w351660 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L w) w := by
  have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
    (L.differentiableOn_weierstrassP w hw).differentiableAt ((w502233 L).mem_nhds hw)
  have h := hd.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at h

theorem w828868 (L : PeriodPair) (c : ℂ) :
    ¬ ∀ w ∉ L.lattice, PeriodPair.weierstrassP L w = c := by
  intro h
  have w472461 := L.order_weierstrassP 0 (zero_mem _)
  have heq : PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    refine h w fun w188908 => hw ⟨w188908, hw0⟩
  rw [meromorphicOrderAt_congr heq, (analyticAt_const).meromorphicOrderAt_eq] at w472461
  revert w472461
  cases analyticOrderAt (fun _ : ℂ => c) (0 : ℂ) with
  | top =>
    intro hn
    exact absurd hn (by decide)
  | coe n =>
    intro hn
    have : ((n : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by simpa using hn
    have := WithTop.coe_injective this
    omega

theorem w704796 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) w := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := w502233 L
  have w223204 : ∀ u ∈ U, HasDerivAt (PeriodPair.derivWeierstrassP L)
      (deriv (PeriodPair.derivWeierstrassP L) u) u := fun u hu =>
    ((L.differentiableOn_derivWeierstrassP u hu).differentiableAt (hUo.mem_nhds hu)).hasDerivAt
  let h : ℂ → ℂ := fun u =>
    deriv (PeriodPair.derivWeierstrassP L) u - (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2)
  have w036682 : ∀ u ∈ U, PeriodPair.derivWeierstrassP L u * h u = 0 := by
    intro u hu
    have hF : HasDerivAt (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        (2 * PeriodPair.derivWeierstrassP L u * deriv (PeriodPair.derivWeierstrassP L) u -
          (4 * (3 * PeriodPair.weierstrassP L u ^ 2 * PeriodPair.derivWeierstrassP L u) -
            L.g₂ * PeriodPair.derivWeierstrassP L u)) u := by
      have h1 := (w223204 u hu).pow 2
      have h2 := w351660 L hu
      have h3 := ((h2.pow 3).const_mul 4).sub (h2.const_mul L.g₂) |>.sub_const L.g₃
      exact (h1.sub h3).congr_deriv (by ring)
    have hF0 : (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hu] with x hx
      rw [PeriodPair.derivWeierstrassP_sq L x hx]
      ring
    have := hF.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hF0)
    simp only [h]
    linear_combination this / 2
  have han : AnalyticOnNhd ℂ (PeriodPair.derivWeierstrassP L) U :=
    L.analyticOnNhd_derivWeierstrassP
  have w270960 : ∀ u ∈ U, ContinuousAt h u := by
    intro u hu
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u :=
      (han.deriv u hu).continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u := (w351660 L hu).continuousAt
    exact h1.sub ((h2.pow 2).const_mul 6 |>.sub continuousAt_const)
  have w767044 : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra w713276
    have w000881 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 u] 0 := by
      filter_upwards [(w270960 u hu).eventually_ne w713276, hUo.mem_nhds hu] with x hx hxU
      have := w036682 x hxU
      simpa [hx] using this
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (w678225 L) hu w000881
    apply w828868 L (PeriodPair.weierstrassP L u)
    intro x hx
    refine hUo.is_const_of_deriv_eq_zero (w678225 L) L.differentiableOn_weierstrassP
      ?_ hx hu
    intro y hy
    rw [PeriodPair.deriv_weierstrassP]
    exact hz hy
  have := w223204 w hw
  have e : deriv (PeriodPair.derivWeierstrassP L) w =
      6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2 := sub_eq_zero.1 (w767044 w hw)
  rwa [e] at this

theorem w714660 (L : PeriodPair) (c x : ℂ) :
    (Polynomial.derivative (w069397 L c)).eval x = 3 * (x + c / 3) ^ 2 - L.g₂ / 4 := by
  simp only [w069397, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_mul]
  simp

theorem w816929 {l : ℂ} (Λ : v885827 l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : w815209 Λ (z + t • v))
    (k : Fin 8) :
    HasDerivAt (fun s : ℂ => Λ.v034202 (z + s • v) k)
      (MvPolynomial.aeval (Λ.v034202 (z + t • v)) (Λ.w269440 v (MvPolynomial.X k))) t := by
  have hsplit : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
    have := k.isLt
    by_cases hk : (k : ℕ) < 4
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hsplit
  · have hi : z i + t * v i ∉ (Λ.w683382 i).lattice := by simpa using ht i
    have w660186 : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((w351660 _ hi).comp t w660186).sub_const   (v150566 l / 3)
    have e : MvPolynomial.X (Fin.castAdd 4 i) = w139685 i := rfl
    rw [e, w813909, show (fun s : ℂ => Λ.v034202 (z + s • v) (Fin.castAdd 4 i)) =
      fun s => Λ.v617636 i (z i + s * v i) from funext fun s => by rw [w832023]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, map_mul, w491099, MvPolynomial.aeval_X, w125841, v885827.v325544, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, map_ofNat]
    ring
  · have hi : z i + t * v i ∉ (Λ.w683382 i).lattice := by simpa using ht i
    have w660186 : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((w704796 _ hi).comp t w660186).div_const   2
    have e : MvPolynomial.X (Fin.natAdd 4 i) = w491099 i := rfl
    rw [e, w853439, show (fun s : ℂ => Λ.v034202 (z + s • v) (Fin.natAdd 4 i)) =
      fun s => Λ.v325544 i (z i + s * v i) from funext fun s => by rw [w125841]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, ← Polynomial.aeval_algHom_apply,  w139685, MvPolynomial.aeval_X, w832023,
      v885827.v617636, v885827.w249014, Polynomial.coe_aeval_eq_eval, w714660, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem w080072 {l : ℂ} (Λ : v885827 l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : w815209 Λ (z + t • v))
    (b : w704041) :
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.v034202 (z + s • v)) b)
      (MvPolynomial.aeval (Λ.v034202 (z + t • v)) (Λ.w269440 v b)) t := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have h0 : Λ.w269440 v (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    simp only [MvPolynomial.aeval_C, h0, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add]
    exact h
  | mul_X p k hp =>
    have hk := w816929 Λ z v t ht k
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hk).congr_deriv (by ring)

def w842157 {l : ℂ} (Λ : v885827 l) (z v : Fin 4 → ℂ) (b : w704041) (s : ℂ) : ℂ :=
  MvPolynomial.aeval (Λ.v034202 (z + s • v)) b

theorem w195139 {l : ℂ} (Λ : v885827 l) (z v : Fin 4 → ℂ) :
    IsOpen {s : ℂ | w815209 Λ (z + s • v)} := by
  have e : {s : ℂ | w815209 Λ (z + s • v)} =
      ⋂ i, (fun s : ℂ => z i + s * v i) ⁻¹' ((Λ.w683382 i).lattice : Set ℂ)ᶜ := by
    ext s
    simp [w815209]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (w502233 (Λ.w683382 i)).preimage (by fun_prop)

theorem w391867 {l : ℂ} (Λ : v885827 l) (z v : Fin 4 → ℂ) (hz : w815209 Λ z) :
    IsPreconnected {s : ℂ | w815209 Λ (z + s • v)} := by
  have hs : {s : ℂ | w815209 Λ (z + s • v)}ᶜ ⊆
      ⋃ i, (fun w : ℂ => (w - z i) / v i) '' ((Λ.w683382 i).lattice : Set ℂ) := by
    intro s hs
    have hs' : ¬ w815209 Λ (z + s • v) := hs
    simp only [w815209, not_forall, not_not, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs'
    obtain ⟨i, hi⟩ := hs'
    refine Set.mem_iUnion.2 ⟨i, z i + s * v i, hi, ?_⟩
    by_cases w731994 : v i = 0
    · exact absurd (by simpa [w731994] using hi) (hz i)
    · simp only
      rw [add_sub_cancel_left, mul_div_assoc, div_self w731994, mul_one]
  have hc := (Set.countable_iUnion fun i => (w802126 (Λ.w683382 i)).image
    (fun w : ℂ => (w - z i) / v i)).mono hs
  simpa using (hc.isConnected_compl_of_one_lt_rank w035705).isPreconnected

theorem w203652 {l : ℂ} (Λ : v885827 l) (z v : Fin 4 → ℂ) (b : w704041) (s : ℂ)
    (hs : s ∈ {s : ℂ | w815209 Λ (z + s • v)}) :
    HasDerivAt (w842157 Λ z v b) (w842157 Λ z v (Λ.w269440 v b) s) s :=
  w080072 Λ z v s hs b

theorem w518740 {l : ℂ} (Λ : v885827 l) (z v : Fin 4 → ℂ) (b : w704041) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (w842157 Λ z v b)) (w842157 Λ z v ((Λ.w269440 v)^[n] b))
      {s : ℂ | w815209 Λ (z + s • v)} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have w000881 : iteratedDeriv n (w842157 Λ z v b) =ᶠ[𝓝 s] w842157 Λ z v ((Λ.w269440 v)^[n] b) :=
      Filter.eventuallyEq_of_mem ((w195139 Λ z v).mem_nhds hs) ih
    rw [w000881.deriv_eq]
    exact (w203652 Λ z v _ s hs).deriv

theorem w029557 {l : ℂ} (Λ : v885827 l) (p : Ideal w704041) (v : Fin 4 → ℂ) (w573381 : v ∈ Stab Λ p)
    (n : ℕ) : ∀ b ∈ p, (Λ.w269440 v)^[n] b ∈ p := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact w573381 _ (ih b hb)

theorem w622626 {l : ℂ} (Λ : v885827 l) (i : Fin 4) :
    (Λ.v617636 i '' ((Λ.w683382 i).lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  have hcont : ContinuousOn (Λ.v617636 i) ((Λ.w683382 i).lattice : Set ℂ)ᶜ := fun w hw =>
    ((w351660 (Λ.w683382 i) hw).continuousAt.sub continuousAt_const).continuousWithinAt
  have hpre := (w678225 (Λ.w683382 i)).image _ hcont
  have hsub := hfin.countable.isTotallyDisconnected _ subset_rfl hpre
  apply w828868 (Λ.w683382 i) (PeriodPair.weierstrassP (Λ.w683382 i) ((Λ.w683382 i).ω₁ / 2))
  intro w hw
  have h := hsub ⟨w, hw, rfl⟩ ⟨(Λ.w683382 i).ω₁ / 2, (Λ.w683382 i).ω₁_div_two_notMem_lattice, rfl⟩
  simpa [v885827.v617636] using h

end

end w733392.w556726.w123888

namespace w733392.w556726

open w733392.w556726.w123888 w733392.w556726.Z Filter Topology

theorem w255300 : w733392.w556726.Z.w685392 := by
  intro l Λ z v t b ht
  exact w080072 Λ z v t ht b

theorem w151180 : w733392.w556726.Z.w929137 := by
  intro l Λ p z v hz w573381 w525928
  refine ⟨w525928, fun b hb => ?_⟩
  have hUo := w195139 Λ z v
  have hUc := w391867 Λ z v hz.1
  have h0 : (0 : ℂ) ∈ {s : ℂ | w815209 Λ (z + s • v)} := by
    show w815209 Λ (z + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hz.1
  have h1 : (1 : ℂ) ∈ {s : ℂ | w815209 Λ (z + s • v)} := by
    show w815209 Λ (z + (1 : ℂ) • v)
    rw [one_smul]
    exact w525928
  have han : AnalyticOnNhd ℂ (w842157 Λ z v b) {s : ℂ | w815209 Λ (z + s • v)} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (w203652 Λ z v b s hs).differentiableAt.differentiableWithinAt) hUo
  have w000881 : w842157 Λ z v b =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt (w842157 Λ z v b) 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0 h0)]
      intro i _
      rw [w518740 Λ z v b i h0]
      have := hz.2 _ (w029557 Λ p v w573381 i b hb)
      simpa [w842157] using this
    exact analyticOrderAt_eq_top.1 htop
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 w000881 h1
  simpa [w842157] using h

theorem w934738 : w733392.w556726.Z.w413734 := by
  intro l Λ p F hF w608906 w713276 htop
  obtain ⟨z0, w333658⟩ := w713276
  have w264725 : ∀ w : Fin 4 → ℂ, w815209 Λ w → MvPolynomial.eval (fun i => Λ.v617636 i (w i)) F = 0 := by
    intro w hw
    have w573381 : w - z0 ∈ Stab Λ p := by
      rw [htop]
      exact Submodule.mem_top
    have e : z0 + (w - z0) = w := by abel
    have hmem := w151180 l Λ p z0 (w - z0) w333658 w573381 (by rw [e]; exact hw)
    rw [e] at hmem
    have h := hmem.2 _ w608906
    rw [w843103, MvPolynomial.aeval_rename,
      show (Λ.v034202 w ∘ Fin.castAdd 4) = fun i => Λ.v617636 i (w i) from funext fun i => w832023 Λ w i]
      at h
    simpa using h
  apply hF
  classical
  choose T hT hcard using fun i => (w622626 Λ i).exists_subset_card_eq (F.degreeOf i + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F T (fun i => by rw [hcard]; omega) ?_
  intro x hx
  choose w hw hwx using fun i => hT i (Finset.mem_coe.2 (hx i))
  rw [show x = fun i => Λ.v617636 i (w i) from funext fun i => (hwx i).symm]
  exact w264725 w hw

end w733392.w556726
