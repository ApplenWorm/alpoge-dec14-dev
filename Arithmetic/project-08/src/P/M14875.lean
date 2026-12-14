module
public import P.M64584

@[expose] public section

namespace w387988.w875162.w683573

open w351061

private lemma w913313 (Λ : PeriodPair) {w : ℂ} (hw : w ∉ Λ.lattice) :
    AnalyticAt ℂ Λ.weierstrassP w :=
  Λ.differentiableOn_weierstrassP.analyticAt (Λ.isClosed_lattice.isOpen_compl.mem_nhds hw)

theorem w816946 : w028707 := by
  intro p _ Λ c z hz
  have factor : ∀ (i : Fin 2) (a : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun w : Fin 2 → ℂ => Λ.weierstrassP (w i + w030968 Λ a)) z := by
    intro i a
    have affine : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w i + w030968 Λ a) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z |>.add
        analyticAt_const
    exact AnalyticAt.comp (f := fun w : Fin 2 → ℂ => w i + w030968 Λ a)
      (w913313 Λ (hz i a)) affine
  unfold w233411
  exact Finset.analyticAt_fun_sum _ fun m _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => factor i (m i))

end w387988.w875162.w683573
