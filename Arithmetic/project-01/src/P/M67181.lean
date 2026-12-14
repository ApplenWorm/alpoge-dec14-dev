import P.M91209
import P.M12702
set_option autoImplicit false

namespace w341306
open MvPolynomial w439130 w439130.w772194 Filter Topology

theorem w594454 : w823593 → w316825 → w041309 → w817885 → w752521 → w521420 := by
  intro sh w499379 w511153 w485833 w015032 k E ι _ _ _ _ _ p A _ τ δ ξ u w097175 fg w288625 hδ ex w170424
  have := (algebraMap k ℂ).charZero
  choose D' hD' using ex
  obtain ⟨D, hD⟩ := (w015032 k E).2.1 p ξ w170424.1
  have d' : ∀ a b, D' a (τ b) = if a = b then 1 else 0 := fun a b => by rw [← hD', hδ]; split_ifs <;> rfl
  have f1 : ∀ j x, D j x = ∑ i, D' i x * D j (τ i) := fun j => ((w015032 k E).2.2 E).2 p _ D' w288625 d' (D j)
  have f2 : ∀ i x, D' i x = ∑ j, D j x * D' i (ξ j) := fun i => ((w015032 k E).2.2 E).2 p ξ D w170424 hD (D' i)
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 fg
  obtain ⟨t, Δ, Z, w512847, hS⟩ := w511153 k E (ι ⊕ (s ⊕ Fin p × s) ⊕ Fin p × Fin p ⊕ Fin p × Fin p) p ξ
    (Sum.elim u (Sum.elim (Sum.elim (fun a => a.1.1) fun q => D q.1 q.2.1.1) (Sum.elim (fun q => D q.1 (τ q.2)) fun q => D' q.1 (ξ q.2)))) w097175 w170424
  let v := Polynomial.aevalTower (aeval ξ : MvPolynomial (Fin p) k →ₐ[k] E) t
  let e := fun q : v506607 p × ℂ => Polynomial.aevalTower (aeval q.1 : MvPolynomial (Fin p) k →ₐ[k] ℂ) q.2
  have w221971 : ∀ q S, e q S = w021680 (w379750 S) q := fun q S => w824680.w382967 S q.1 q.2
  have w427383 : v (Polynomial.C Δ) = aeval ξ Δ := Polynomial.aevalTower_C _ _ _
  have w644468 : ∀ q, e q (Polynomial.C Δ) = eval q.1 Z.w739387 := fun q => (Polynomial.aevalTower_C _ _ _).trans (by rw [w512847.1, eval_map, aeval_def])
  obtain ⟨R, hR, pt⟩ := w824680.v807956 v (c := Polynomial.C Δ) (w427383 ▸ (map_ne_zero_iff _ w170424.1).2 fun z => Z.w176771 (by rw [w512847.1, z, map_zero]))
  rw [w427383] at hR pt
  have w189535 : ∀ q ∈ Z.w715738, ∃ ev : R →ₐ[k] ℂ, ∀ (x : R) (n : ℕ) S, v S = aeval ξ Δ ^ n * x → ev x = e q S / e q (Polynomial.C Δ) ^ n := fun q hq => by
    obtain ⟨P, hP, -, w269440⟩ := w512847.2.1
    refine pt (e q) (fun S z => ?_) (w644468 q ▸ hq.2)
    obtain ⟨T, rfl⟩ := (w269440 S).1 z
    rw [map_mul, w221971, ← hP, hq.1, zero_mul]
  have : Nonempty (R →ₐ[k] ℂ) := (sh p 0 0 Z fun _ => 0).1.elim fun q hq => (w189535 q hq).nonempty
  choose! ev w000881 using w189535
  have w566685 := fun i => (hR _).2 ⟨1, (hS i).imp fun S h => h.trans (congrArg (· * _) (pow_one _).symm)⟩
  have h : A ≤ R := fun x hx => (Algebra.adjoin_le (S := R.comap A.val) fun a ha => w566685 (.inr (.inl (.inl ⟨a, ha⟩)))) (hs.ge (Algebra.mem_top (x := ⟨x, hx⟩)))
  have one : ∀ q ∈ Z.w715738, ∀ (x : R) S, w492717 ξ t S = aeval ξ Δ * x → ev q x = w021680 (w379750 S) q / eval q.1 Z.w739387 := fun q hq x S a => by
    rw [w000881 q hq x 1 S (by rw [pow_one]; exact a), pow_one, w644468, w221971]
  have z0 : ∀ S, v S = aeval ξ Δ ^ 0 * w492717 ξ t S := fun S => by rw [pow_zero, one_mul]; rfl
  refine ⟨t, Δ, Z, R, h, ev, w512847, fun i => ⟨w566685 (.inl i), hS (.inl i)⟩, fun S => ⟨(hR _).2 ⟨0, S, z0 S⟩, fun q hq => ?_⟩, fun U σ hU => ?_⟩
  · exact (w000881 q hq ⟨_, (hR _).2 ⟨0, S, z0 S⟩⟩ 0 S (z0 S)).trans (by rw [pow_zero, div_one, w221971])
  have w464246 : ∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U := fun a y hy => by
    obtain ⟨n, S, b⟩ := (hR a).1 a.2
    have w834037 := ((w499379 p U hU.1).1 σ hU.2.1).1 y hy
    have ne : e (y, σ y) (Polynomial.C Δ) ^ n ≠ 0 := pow_ne_zero n ((w644468 (y, σ y)).trans_ne (hU.2.2 y hy).2)
    exact ((w824680.w464246 S w834037).div ((w824680.w464246 (Polynomial.C Δ) w834037).pow n) ne).congr (mem_of_superset (hU.1.mem_nhds hy) fun z hz => (w000881 _ (hU.2.2 z hz) a n S b).symm)
  let V : Fin p → Fin p → R := fun j i => ⟨D j (τ i), w566685 (.inr (.inr (.inl (j, i))))⟩
  let W : Fin p → Fin p → R := fun i j => ⟨D' i (ξ j), w566685 (.inr (.inr (.inr (i, j))))⟩
  refine ⟨w464246, fun y => .of fun j i => ev (y, σ y) (V j i), w824680.v046139 fun j i => (w464246 (V j i)).continuousOn, fun y hy => ⟨?_, fun a j => ?_⟩⟩
  · exact w824680.w375192 _ V W fun i l => (f2 i (τ l)).symm.trans (d' i l)
  · refine w824680.w107538 (fun y => (ev (y, σ y)).comp (Subalgebra.inclusion h)) δ (fun i => ev (y, σ y) (V j i)) (w984732 j) 
      (fun a => (w464246 (Subalgebra.inclusion h a) y hy).differentiableAt) hs (fun a ha => ?_) a
    obtain ⟨S, b⟩ := hS (.inr (.inl (.inl ⟨a, ha⟩)))
    obtain ⟨S', b'⟩ := hS (.inr (.inl (.inr (j, ⟨a, ha⟩))))
    have c : (fun y => ev (y, σ y) (Subalgebra.inclusion h a)) =ᶠ[𝓝 y] fun z => w021680 (w379750 S) (z, σ z) / eval z Z.w739387 :=
      mem_of_superset (hU.1.mem_nhds hy) fun z hz => one _ (hU.2.2 z hz) (Subalgebra.inclusion h a) S b
    have r : ((∑ i, V j i * Subalgebra.inclusion h (δ i a) : R) : E) = D j a :=
      (w824680.v015092 _ _).trans ((f1 j a).trans (Finset.sum_congr rfl fun i _ => congrArg (· * D j (τ i)) (hD' i a).symm)).symm
    refine (DFunLike.congr_fun (c.fderiv_eq (𝕜 := ℂ)) (w984732 j)).trans ((w485833 k E p ξ t Δ Z (D j) j a S S' w512847 (fun i => (hD j i).trans (if_congr eq_comm rfl rfl)) b b' U σ hU y hy).trans
      ((one _ (hU.2.2 y hy) (∑ i, V j i * Subalgebra.inclusion h (δ i a)) S' (b'.trans (congrArg (aeval ξ Δ * ·) r.symm))).symm.trans ?_))
    simp only [map_sum, map_mul, AlgHom.comp_apply]
end w341306
