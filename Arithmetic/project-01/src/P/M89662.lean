import P.M21129

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace w675311.w776185

theorem w564252.w433793 {n N : ℕ} {p Y : E n → E N} {z : E n} (hp : AnalyticAt ℂ p z) (hY : AnalyticAt ℂ Y z) : ContDiffAt ℝ ∞ (fun z => w530770 (p z) (Y z)) z :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => Complex.conjCLE (p z i) * Y z i) fun i _ => (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_pi.1 (hp.contDiffAt.restrict_scalars ℝ) i)).mul
    (contDiffAt_pi.1 (hY.contDiffAt.restrict_scalars ℝ) i)

theorem w564252.w717619 {n : ℕ} (l : Fin n) (f : E n → ℂ) (z : E n) : v024928 l (fun z => -f z) z = -v024928 l f z := by
  simp only [v024928, fderiv_fun_neg, neg_apply, smul_eq_mul]
  ring

theorem w085466 : w162955 → w313805 → w938512 → w605949 → w133938 → w943419 → w368264 := by
  rintro w163234 fl w855738 w161593 w654577 cf n N d J _ θ ⟨m, Γ, Z, ε, K, h⟩ k U G F y hy v h0
  have pr : ∀ t ∈ U, v547096 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h _ (w855738 n N k d 1 0 J U G F t ht)).1
  obtain ⟨b, ι, fr, hθ⟩ := (h _ (w855738 n N k d 1 0 J U G F y hy)).2 _ rfl
  obtain ⟨μ, hμ⟩ := (w161593.2 n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  obtain ⟨e, γ, -, hγ⟩ := F.canonical
  obtain ⟨Ω, w802905, w538570⟩ := w654577 n N d e J (G y) _ _ (γ y) (pr y hy) (hγ y hy)
  have z : w718061 b ((K (G y)).w076561 μ) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  obtain ⟨w, f, hw⟩ := w163234 n _ Γ _ (K (G y)) _ b fr μ Ω w802905 w538570 z fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((w161593.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
    obtain ⟨p, hp⟩ := ((pr y hy).w499379 c).1 hc x hx
    obtain ⟨Y, hY⟩ := hμ.2.1 c p x hc hp
    have w470490 := (pr y hy).metric c p x hc hp
    refine ⟨c, -w142141 p Y, w250974 p, fun z => -(w530770 (p z) (Y z) / w530770 (p z) (p z)), hμ.2.2 c p Y x hY, ?_, ?_⟩
    · filter_upwards [(fl n N p Y _ hp.2.self_of_nhds.1).2.2.1, w470490] with z h1 h2
      rwa [h2]
    · filter_upwards [hp.2, w470490, hY.2.2.1.eventually_analyticAt] with z h1 h2 h3
      refine ⟨ContDiffAt.neg ?_, fun l => ?_⟩
      · simp only [div_eq_mul_inv]
        exact (w564252.w433793 h1.1.1 h3).mul ((w564252.w433793 h1.1.1 h1.1.1).inv fun e => h1.2.1.1 (dotProduct_star_self_eq_zero.1 e))
      · rw [w564252.w717619, ((fl n N p Y z h1.1).2.2.2.2.2.2.1 h3).1 l, h2]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact cf n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end w675311.w776185
