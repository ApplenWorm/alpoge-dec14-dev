import P.M39739
import P.M61288
import P.M32277

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial w341306

namespace w675311.w776185
namespace w752523

theorem w980181 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] [DecidableEq ι] {M : B → Matrix ι ι ℂ}
    {x : B} (h : ∀ i j, AnalyticAt ℂ (fun q => M q i j) x) : AnalyticAt ℂ (fun q => (M q).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem w653691 {N k d : ℕ} {U : Set (E k)} (o : IsOpen U) {f : E k → w704041 N} (h : w577132 U f)
    (hd : ∀ y ∈ U, (f y).IsHomogeneous d) (q : E N × E k) (m : q.2 ∈ U) (i : Fin N) :
    AnalyticAt ℂ (fun q : E N × E k => eval q.1 (pderiv i (f q.2))) q := by
  refine w468464.w464246 (d := d - 1) (f := fun y => pderiv i (f y)) o (fun α y hy => ?_) (fun y hy => (hd y hy).pderiv) q m
  simp only [coeff_pderiv]
  exact (h _ y hy).mul analyticAt_const

end w752523

open w752523 in
theorem w283619 : w496235 := by
  intro σ J J' p U G G' P hc y hy x β
  have o := hc.base.isOpen
  have w766643 : ∀ y ∈ U, ((P y).h β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).1
  have w012213 : ∀ y ∈ U, ((P y).u β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).2.1
  have w208323 : ∀ i j, ∀ y ∈ U, ((P y).ψ β i j).IsHomogeneous σ.e := fun i j y hy => (((hc.patch y hy).hom β).2.2 i).2 j
  have w877789 := w468464.w464246 o (hc.holo β).1 w766643 (x, y) hy
  have w109143 := w468464.w464246 o (hc.holo β).2.1 w012213 (x, y) hy
  have w262425 := fun i j => w468464.w464246 o ((hc.holo β).2.2 i j) (w208323 i j) (x, y) hy
  have w117276 := w653691 o (hc.holo β).1 w766643 (x, y) hy
  have w655906 := fun i j => w653691 o ((hc.holo β).2.2 i j) (w208323 i j) (x, y) hy
  refine ⟨w877789, fun a ha => ⟨w864864.w481299 (w766643 y hy) a x, ?_⟩, fun h0 => ⟨fun i => ?_, fun w => ?_⟩⟩
  · funext i j
    show eval (a • x) ((P y).ψ β i j) / eval (a • x) ((P y).h β) = eval x ((P y).ψ β i j) / eval x ((P y).h β)
    rw [w864864.w481299 (w766643 y hy), w864864.w481299 (w208323 i j y hy), mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  · exact AnalyticAt.pi fun j => (w262425 i j).div w877789 h0
  · have B : ∀ {g : E σ.N' × E p → ℂ}, AnalyticAt ℂ g (x, y) →
        AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => g q.1) ((x, y), w) := fun h =>
      AnalyticAt.comp (f := Prod.fst) (x := ((x, y), w)) h analyticAt_fst
    have W : ∀ a m, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => q.2 a m) ((x, y), w) :=
      fun a m => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.N' => ℂ) m).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.r × Fin σ.n => E σ.N') a).analyticAt _).comp analyticAt_snd)
    unfold w689945.v489398
    simp only [eval₂_id, map_sub, map_mul]
    refine (B (w109143.div w877789 h0)).mul (w980181 fun a b => ?_)
    simp only [Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun m _ => AnalyticAt.mul ?_ (W a m)
    exact B (((w877789.mul (w655906 _ _ m)).sub ((w262425 _ _).mul (w117276 m))).div (w877789.pow 2) (pow_ne_zero 2 h0))

end w675311.w776185
