module
public import P.M58536
public import P.M81211

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w704063 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    {f g : WittVector p (v129527 K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    w295227 p K dep n f t = w295227 p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [ev, aeval_X]
    exact h _ v.2
  unfold w295227
  rw [he]

private theorem w492570 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    (f : WittVector p (v129527 K dep)) {t t' : ℝ} (h : t ≤ t') : w295227 p K dep n f t' ≤ w295227 p K dep n f t := by
  unfold w295227
  exact Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ =>
    w910113.2 fun a ha => h.trans (w910113.1 hQ a ha)))

theorem w129374 {p : ℕ} [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin 2) (w080701.w702044 p)) :
    w163800 p n (w199037 p (w635352 n) (w080701.w702044 p) f) =
      w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (rename Fin.castSucc f) := by
  have he : (w163800 p n).comp (w199037 p (w635352 n) (w080701.w702044 p)) =
      (w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p)).comp (rename Fin.castSucc) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases hn : 0 < n
    · simp only [AlgHom.comp_apply, w199037, aeval_X, rename_X, w317477, WittVector.coeff_mk, w635352, dif_pos hn, map_pow, w163800]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    · simp [w199037, w317477, WittVector.coeff_mk, w635352, hn]
  exact DFunLike.congr_fun he f

theorem w893404 {p : ℕ} [Fact p.Prime] {n : ℕ} {ω : Fin 3 → ℝ} {γ : ℝ} {P : v129527 (w080701.w702044 p) (w635352 n)}
    (h : P ∈ w271546 p (w635352 n) (w080701.w702044 p) (fun i => ω (Fin.castSucc i)) γ) :
    w163800 p n P ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) ω γ := by
  exact w270500.w682818 (φ := Fin.castSucc) (fun _ => rfl) h

theorem w548597 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (ω : ι → ℝ) {l : ι}
    (hl : 1 ≤ dep l) : w199037 p dep K (X l) ∈ w548977 p dep K ω (ω l) := by
  have w573381 : 0 < dep l := hl
  have hb : w199037 p dep K (X l) = X (⟨(l, 0), w573381⟩ : v973332 dep) ^ p ^ (dep l - 1) := by
    rw [w199037, aeval_X]
    simp only [w317477, WittVector.coeff_mk, dif_pos w573381]
    rfl
  have hX := w270500.w236240 (p := p) (K := K) (ω := ω) (⟨(l, 0), w573381⟩ : v973332 dep) (p ^ (dep l - 1))
  have e : ((p ^ (dep l - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨m, hm⟩ : ∃ m, dep l = m + 1 := ⟨dep l - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hb, ← e]
  exact hX

theorem w059951 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {m : ℕ} (hf : f.totalDegree ≤ m) : w199037 p dep K f ∈ w271546 p dep K 1 m := by
  rw [← f.sum_homogeneousComponent, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : (i : ℝ) ≤ m := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : i ≤ m)
  exact w606670.2 fun a ha =>
    (w423200.1 (w952297 h0 (homogeneousComponent_isHomogeneous i f)) a ha).le.trans hi'

theorem w304678 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (h : k ≤ k') : w783971 p K n k r ≤ w783971 p K n k' r := by
  unfold w783971
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans ?_)
  exact_mod_cast h

theorem w413573 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {M : Submodule K (v129527 K dep)} {a b : ℝ} {N c : v129527 K dep} (hN : N ∈ M * w271546 p dep K 1 a) (hc : c ∈ w271546 p dep K 1 b) :
    N * c ∈ M * w271546 p dep K 1 (a + b) := by
  refine Submodule.mul_induction_on (C := fun N => N * c ∈ M * w271546 p dep K 1 (a + b)) hN
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (w294710 hy hc)
  · rw [add_mul]
    exact add_mem hx hy

end w439130.v447140
