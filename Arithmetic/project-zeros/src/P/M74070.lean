module

public import P.M92190
public import P.M87535
public import P.M91008
public import P.M03691
public import P.M59085

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w629701

open w883580 w883580.Cone w357961 w357961.w080701 w903466 w904492 w920300.w502244 w920300.v307400

theorem w780310 {p : ℕ} (hW : w356041) {hi : ℝ} (hhi : hi < p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (μ : ℝ) (hμ : μ ≠ 1) : w883580.v036057 p γ μ = γ μ := by
  unfold w883580.v036057
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [Set.indicator_apply, h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨lt_of_le_of_ne h1 (Ne.symm hμ), by linarith⟩) γ

theorem w307263 {p : ℕ} (hW : w356041) {γ : ℝ → ℝ≥0} {μ : ℝ} (h : w883580.v036057 p γ μ ≠ 0) :
    1 < μ ∧ μ < p := by
  unfold w883580.v036057 at h
  rw [hW.1 p] at h
  exact (Set.mem_of_indicator_ne_zero h : μ ∈ Set.Ioo (1 : ℝ) p)

theorem w331284 : ∀ᵐ μ : ℝ ∂volume, μ ≠ 1 := by
  simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℝ)) (1 : ℝ))

theorem w023063 {p : ℕ} [Fact p.Prime] (hW : w356041) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (hb : ∀ m μ, b m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    w883580.Cone.v376252 p n a b = w081091 n a b := by
  rcases hhi with rfl | hhi
  · simp [w883580.Cone.v376252, w081091]
  unfold w883580.Cone.v376252 w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold w357961.w560388.w025060
  rw [w694499 (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae w331284] with μ hμ
    rw [w780310 hW hhi (ha m) μ hμ, w780310 hW hhi (hb m) μ hμ]
  · have h1 : w883580.v036057 p (a m) μ ≠ 0 := by
      intro h
      simp [h] at hμ
    exact w307263 hW h1

theorem w130422 {p : ℕ} [Fact p.Prime] (hW : w356041) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    w883580.Cone.v296260 p n a = w604244 n a := by
  rcases hhi with rfl | hhi
  · simp [w883580.Cone.v296260, w604244]
  unfold w883580.Cone.v296260 w604244
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold w357961.w560388.w254600
  rw [w694499 (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae w331284] with μ hμ
    rw [w780310 hW hhi (ha m) μ hμ]
  · exact w307263 hW (p := p) (γ := a m) (by exact_mod_cast hμ)

theorem w053910 (n : ℕ) (r : ℝ≥0) : w849085 n (w398937 n fun _ => r) := by
  refine ⟨fun m => ?_, ⟨r, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold w398937; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact le_rfl
    · simp
  · unfold w398937; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold w398937; simp [show ¬ m < n by omega]

theorem w044523 (n : ℕ) (t : ℝ≥0) : (t • w398937 n fun _ => (1 : ℝ≥0)) = w398937 n fun _ => t := by
  funext j μ
  simp only [w398937, Pi.smul_apply]
  split_ifs <;> simp

open Classical in
theorem w667355 (w : w883580.w178017) (sc : w816080) {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ]
    [DecidableEq σ] (e : w561867 Pl w776805 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, w849085 sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (w618899 : w535324 e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (w733617 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n)) (hE : w369767 fun o α => E α o)
    (N : Finset (OnePoint (ZMod (P : ℕ)))) (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v ∈ N, ∃ w012213 : (w.core P).W'.M.F, w406324 w012213 ∧
      zc v = σ' • (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213))
    (hzi : ∃ w070244 : (w.core P).W'.M.F, w406324 w070244 ∧
      zc OnePoint.infty = hi.toNNReal • (w381257 Finset.univ (Sum.elim
        (fun π => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ w070244))
    (s : OnePoint (ZMod (P : ℕ))) (hs : s ∉ insert OnePoint.infty N)
    {w048350 : ℝ} (w051239 : ∀ v ∈ insert OnePoint.infty N, w225675 (zc v) ≤ w048350)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi ≤ (P : ℕ))
    (w903077 : 8 * √(sc.n : ℝ) * ((N.card + 1) * w048350) ≤ (P : ℕ)) :
    N.card * σ' * w249205 sc.n st + hi * w849750 e sc.n st - 2 * Fintype.card Pl ≤
      w530770 (v812354 (P : ℕ) (insert OnePoint.infty N) zc s)
        (w381257 Finset.univ (Sum.elim
          (fun π => w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) s)
          (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  have w206306 : 1 ≤ lo := le_trans (by exact_mod_cast hσ1) w733617
  have w971163 : 0 ≤ lo := by linarith
  have w094699 : 0 ≤ hi := by linarith
  have w378106 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ w971163
  have w790181 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ w094699
  have w194454 : sc.n = 0 ∨ hi < ((P : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos sc.n with h | h
    · exact Or.inl h
    · right
      have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast h
      have hn2 : (1 : ℝ) ≤ (sc.n : ℝ) ^ 2 := by nlinarith
      have hc3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
      have h5 : (16 : ℝ) * 1 * 5 * hi ≤ 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi := by
        gcongr
        linarith
      linarith
  have w450268 : ∀ α j μ, st α j μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi := fun α j μ h =>
    ⟨le_trans w206306 (hsupp α j μ h).1, (hsupp α j μ h).2⟩
  have w413653 : ∀ α, w369767 (E α) := fun α =>
    hE.comp (w904530 (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hud : ∀ π, e.up π ≠ e.lo π := fun π h => by
    have h' := e.injective h
    simp at h'
  have w655835 : ∀ π, w369767 (v908891 (E (e.up π)) (E (e.lo π))) := fun π =>
    hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.lo π)))
      fun y => ⟨fun α => if α = e.up π then y.1 else y.2, by simp [(hud π).symm]⟩)
  let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →
      (Pl → ZMod ((P : ℕ) ^ sc.n)) × (Pl → ZMod ((P : ℕ) ^ sc.n)) × (w776805 → ZMod ((P : ℕ) ^ sc.n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, w561867.up, w561867.lo]
  have w303042 : w369767 fun o =>
      ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (w546029 (Equiv.ofBijective f hfb))
  have hz' : ∀ v ∈ N, ∃ w012213 : (w.core P).W'.M.F, w406324 w012213 ∧
      zc v = w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) sc.n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => w255659 (w.sys P w134757) sc.n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213 := by
    intro v w573381
    obtain ⟨w012213, ⟨I, hI⟩, w525928⟩ := hz v w573381
    refine ⟨σ' • w012213, ⟨I, w565168.w979112 hI σ'⟩, ?_⟩
    rw [w525928, w658576, w357961.w080701.w024786]
    congr 2
    funext x
    rcases x with π | i
    · exact (w569116.w487934 (w.sys P w134757) (hst _) (hst _) σ' (w655835 π) v).symm
    · exact (w524991 (w.sys P w134757) (hst _) σ' (w413653 _)).symm
  have w028282 : ∃ w070244 : (w.core P).W'.M.F, w406324 w070244 ∧
      zc OnePoint.infty = w381257 Finset.univ (Sum.elim
        (fun π => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => hi.toNNReal) (E (e.lo π)))
        (fun i => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => hi.toNNReal) (E (e (Sum.inr i))))) ⊞₂ w070244 := by
    obtain ⟨w070244, ⟨I, hI⟩, w525928⟩ := hzi
    refine ⟨hi.toNNReal • w070244, ⟨I, w565168.w979112 hI _⟩, ?_⟩
    rw [w525928, w658576, w357961.w080701.w024786]
    congr 2
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← w524991 (w.sys P w134757) (w053910 sc.n 1) _ (w413653 _), w044523]
    · simp only [Sum.elim_inr]
      rw [← w524991 (w.sys P w134757) (w053910 sc.n 1) _ (w413653 _), w044523]
  have w136683 : 8 * √(sc.n : ℝ) * w225675 (v812354 (P : ℕ) (insert OnePoint.infty N) zc s) ≤ (P : ℕ) := by
    have h1 := w642899.w931272 (insert OnePoint.infty N) zc s
    have h2 : ∑ v ∈ insert OnePoint.infty N, w225675 (zc v) ≤ (N.card + 1) * w048350 := by
      have h := Finset.sum_le_card_nsmul (insert OnePoint.infty N) (fun v => w225675 (zc v)) w048350 w051239
      rw [Finset.card_insert_of_notMem w814082, nsmul_eq_mul] at h
      exact_mod_cast h
    have h3 : 0 ≤ 8 * √(sc.n : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) h3).trans w903077
  have key := w392379.w476583 (w.sys P w134757) w.w012600 (n := sc.n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(w618899 π m μ).1, (w618899 π m μ).2.1⟩) (fun π m μ => (w618899 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, w378106]; simpa using w206306)
    (Real.toNNReal_le_toNNReal hlh) (by rw [w378106, w790181]; exact hhi)
    (fun π m μ h => by rw [w378106, w790181]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [w378106, w790181]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) w303042 N w814082 hk
    (σ := σ') (by rw [← NNReal.coe_le_coe, w378106]; exact w733617) (by rw [w790181]; exact hp) zc
    hz' w028282 s hs w136683
  have hg : ∀ α, v376252 (P : ℕ) sc.n (st α) (st α) = w081091 sc.n (st α) (st α) :=
    fun α => w023063 w.w012600 w194454 (w450268 α) (w450268 α)
  have hm : ∀ α, w883580.Cone.v296260 (P : ℕ) sc.n (st α) = w604244 sc.n (st α) :=
    fun α => w130422 w.w012600 w194454 (w450268 α)
  have w156420 : ∑ π, w548253 (P : ℕ) sc.n (st (e.up π)) (st (e.lo π)) +
      ∑ i, v376252 (P : ℕ) sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = w249205 sc.n st := by
    unfold w249205 w548253
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, w561867.up, w561867.lo]
  have w749115 : ∑ π, w883580.Cone.v296260 (P : ℕ) sc.n (st (e.lo π)) +
      ∑ i, w883580.Cone.v296260 (P : ℕ) sc.n (st (e (Sum.inr i))) = w849750 e sc.n st := by
    unfold w849750
    simp only [hm]
  beta_reduce at key
  rw [w156420, w749115, w790181] at key
  exact key

end w920300.v307400.w629701

