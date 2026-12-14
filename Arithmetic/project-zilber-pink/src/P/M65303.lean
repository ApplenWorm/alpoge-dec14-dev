module
public import P.M33943
public import P.M91076
public import P.M10878
public import P.M37865
public import P.M26377
public import P.M67300
public import P.M04298
public import P.M43210
public import P.M44331
public import P.M37162
public import P.M03636
public import P.M30296
public import P.M81145
public import P.M52070
public import P.M89323

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492
open w883580.Cone.w587673 w883580.Cone.w307353 w883580.w871671

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : w131897 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : w131897 → ZMod (p ^ n)}

def w110420 (S : w911996 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : w131897 → ZMod (p ^ n)) : w250134 p W.M :=
  w784561 N fun w => w372404 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

def w188621 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, w254600 p (w883580.v036057 p (w441589 N (a - c) m))

theorem w898340 (hW : w356041) (ha : ∀ w, w849085 n (a w)) (hc : ∀ w, w849085 n (c w))
    (hac : ∀ w m, ∀ μ ∈ v383305 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (w686054 : w401640 p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) (w512847 : Indep (v908891 E₁ E₂) Z) (hy₀ : w521195 y₀ ∧ v050344 Z y₀) (w573381 : v ∉ N) (hF : w999350 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : w131897 → Δ'} (hZ' : Indep L Z') :
    t * v296260 p n (w994188 N a c) +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N (a - c) m)) (w883580.v036057 p fun μ => min t μ.toNNReal) +
        N.card * t * w530770 (w851296 W (v908891 L Z')) y₀ - 3 * t * w188621 p n N a c / (N.card - 2) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (t • w851296 W (v908891 L Z')) (w110420 S n N a c y₀ E₁ E₂) := by
  classical
  obtain ⟨w646443, w344882⟩ := w154051 S (y₀ := y₀) hW ha hc hac hk hE w573381 hF t hZ'
  obtain ⟨T, hT⟩ : ∃ T, T = t * v296260 p n (w994188 N a c) +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N (a - c) m)) (w883580.v036057 p fun μ => min t μ.toNNReal) +
        N.card * t * w530770 (w851296 W (v908891 L Z')) y₀ - 3 * t * w188621 p n N a c / (N.card - 2) := ⟨_, rfl⟩
  rw [← hT]
  have H := w739140 N fun w => w372404 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀
  have hh : w110420 S n N a c y₀ E₁ E₂ = w784561 N fun w => w372404 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ := rfl
  rw [hh]
  set h := w784561 N fun w => w372404 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ with w730680
  set x := t • w851296 W (v908891 L Z') with w099048
  have hs : v343061 (K := w702044 p) p v ∉ N.map (v343061 (K := w702044 p) p) := (Finset.mem_map' _).not.mpr w573381
  have hfh : h.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))) =
      w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂
        v812354 p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [w730680, w336367]
    have hw := w775639 S hW ha hc hac hk hE w512847 (y := fun _ => y₀) (fun _ _ => hy₀.2)
      ((0 : ZMod p) : OnePoint (ZMod p))
    rw [w686054] at hw
    exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := v812354 p N (fun v => w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y₀) ((0 : ZMod p) : OnePoint (ZMod p))) (y := w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂ v812354 p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)))]) dist_nonneg)
  obtain ⟨R, w221876⟩ : ∃ R, R = √(2 * n * (w099946 p).real Set.univ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = N.card * R + R * (2 * N.card) := ⟨_, rfl⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T - (w646443 * δ + (w225675 h + cc * δ) * (cc * δ) +
      w225675 x * (√(cc * δ * (2 * w225675 h + cc * δ)) + cc * δ)) ≤ w628217.v748064 (v343061 (K := w702044 p) p v) x h := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', w262958, w563258, hUc, hlo, hst, hint, w005232, -, hconst, -⟩ :=
      w119063 hW ha hc hac hδ (Fin.elim0 : Fin 0 → ℝ → ℝ) (fun k => k.elim0)
    have ha' : ∀ w, w849085 n (a' w) := fun w => (hst w).1
    have hc' : ∀ w, w849085 n (c' w) := fun w => (hst w).2
    obtain ⟨γ, φ, hγ, hφ, w328243, hfin, w423081, w254702⟩ := w036407 S hW ha' hc' hint hk hE w262958 w563258 hUc
      (fun v _ m i => hconst v m i) w512847 (y := fun _ => y₀) (fun _ _ => hy₀.2)
    have hUI : ∀ i, U i ⊆ v383305 p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, w126071⟩ := w334891 S hW hk hE w262958 w563258 hUI γ hγ hφ
    have w998640 := w344882 δ hδ hδ1 ι U a' c' γ φ w262958 w563258 hUc hlo hst hint w005232 hγ hφ w328243
    have H' := w739140 N fun w => w372404 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀
    beta_reduce at H H' w254702
    set h' := w784561 N fun w => w372404 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀ with w386867
    set η := w813137 S n N U γ φ E₁ E₂ ⊞₂ w784561 N fun _ => y₀ with w978582
    have hA : w225675 η ^ 2 + (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            w628217.v748064 (v343061 (K := w702044 p) p v) x (w045069 S n N (U q.2) q.1 E₁ E₂) +
          w530770 x (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) + w530770 x ((N.card : ℝ≥0) • y₀)) ≤
        w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v =>
          w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
            (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y₀) η + w628217.v748064 (v343061 (K := w702044 p) p v) x η := by
      have h1 := w254702 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := w126071 (insert (v343061 (K := w702044 p) p v) (N.map (v343061 (K := w702044 p) p))) (Function.update (fun v =>
        w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y₀) (v343061 (K := w702044 p) p v) x)
      have h3 := w628217.w661804 (insert (v343061 (K := w702044 p) p v) (N.map (v343061 (K := w702044 p) p))) (Function.update (fun v =>
        w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y₀) (v343061 (K := w702044 p) p v) x) hsfin (w739140 N fun _ => y₀).fin
      simp only [w075389 hs, mul_add, Finset.sum_add_distrib] at h2 h3
      rw [w309532, w628217.w075439] at h3
      rw [w628217.w075439] at h2
      rw [w309532] at h1
      rw [← w628217.w528274 η (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))), w978582,
        w423081 ((0 : ZMod p) : OnePoint (ZMod p))]
      rw [w309532]
      linarith
    have hD : w225675 η ^ 2 ≤ w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v =>
        w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y₀) η := by
      have h1 := w254702 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := w126071 (N.map (v343061 (K := w702044 p) p)) (fun v =>
        w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y₀)
      have h3 := w628217.w661804 (N.map (v343061 (K := w702044 p) p)) (fun v =>
        w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y₀) hsfin (w739140 N fun _ => y₀).fin
      rw [← w628217.w528274 η (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))), w978582,
        w423081 ((0 : ZMod p) : OnePoint (ZMod p))]
      linarith
    have hσ : ∑ v ∈ N.map (v343061 (K := w702044 p) p),
        dist (w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y₀)
          (w372404 S n (a' (Function.invFun (v343061 (K := w702044 p) p) v)) (c' (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y₀) ≤ N.card * (R * δ) := by
      rw [Finset.sum_map]
      simp only [w714229.w737623]
      have := w496295 S (N := N) ha hc ha' hc' hE hδ.le w005232 y₀
      rw [w221876]
      exact this
    have hρ : dist (h.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) ≤ R * (2 * N.card * δ) := by
      rw [hfh, w978582, w423081 ((0 : ZMod p) : OnePoint (ZMod p))]
      refine (w903466.w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero, w221876]
      exact w013207 S hW ha hc hac ha' hc' hint hE hδ.le w005232 _
    have hcon := w833369 (h := h) H' hfin (v343061 (K := w702044 p) p v) x hA
    have hdi := w726731 H H' hfin hD
    have w502788 := H.v591684 H'
    beta_reduce at hdi w502788
    have he : cc * δ = N.card * (R * δ) + R * (2 * N.card * δ) := by rw [hcc]; ring
    have w201026 : 0 ≤ R := w221876 ▸ Real.sqrt_nonneg _
    have w732630 : 0 ≤ (N.card : ℝ) * (R * δ) := by positivity
    have w401770 : 0 ≤ R * (2 * N.card * δ) := by positivity
    have w667389 : 0 ≤ cc * δ := by rw [he]; positivity
    have w548040 : w225675 η ≤ w225675 h + R * (2 * N.card * δ) ∧ w225675 h ≤ w225675 η + R * (2 * N.card * δ) := by
      rw [← w628217.w528274 η (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))),
        ← w628217.w528274 h (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)))]
      have t1 := dist_triangle (η.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (h.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t2 := dist_triangle (h.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have w823203 := dist_comm (h.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
      unfold w903466.w225675
      constructor <;> linarith
    have w311341 : w225675 h' ≤ w225675 h + N.card * (R * δ) := by
      have t := dist_triangle h' h 0
      have w823203 := dist_comm h h'
      unfold w903466.w225675
      linarith
    have d1 : w225675 h' - w225675 η ≤ cc * δ := by rw [he]; linarith [w548040.2]
    have w624511 : w225675 h' ^ 2 - w225675 η ^ 2 ≤ cc * δ * (2 * w225675 h + cc * δ) := by
      have d2 : 0 ≤ w225675 h' + w225675 η := add_nonneg (w603083 _) (w603083 _)
      have d3 : w225675 h' + w225675 η ≤ 2 * w225675 h + cc * δ := by rw [he]; linarith [w548040.1]
      nlinarith [mul_le_mul_of_nonneg_right d1 d2, mul_le_mul_of_nonneg_left d3 w667389]
    have w886459 := Real.sqrt_le_sqrt w624511
    have w407511 : dist η h ≤ √(cc * δ * (2 * w225675 h + cc * δ)) + cc * δ := by
      have : (N.card : ℝ) * (R * δ) ≤ cc * δ := by rw [he]; linarith
      linarith
    have w215507 := mul_le_mul_of_nonneg_left w407511 (w603083 x)
    have w550863 : w225675 η * (w225675 h' - w225675 η) ≤ (w225675 h + cc * δ) * (cc * δ) :=
      (mul_le_mul_of_nonneg_left d1 (w603083 η)).trans
        (mul_le_mul_of_nonneg_right (by rw [he]; linarith [w548040.1]) w667389)
    have hgs : w517651 p n N a c = w188621 p n N a c := rfl
    rw [hgs] at w998640
    linarith only [hcon, w998640, w215507, w550863, hT]
  have hc : Continuous fun δ : ℝ => T - (w646443 * δ + (w225675 h + cc * δ) * (cc * δ) +
      w225675 x * (√(cc * δ * (2 * w225675 h + cc * δ)) + cc * δ)) := by fun_prop
  have hf : Filter.Tendsto (fun δ : ℝ => T - (w646443 * δ + (w225675 h + cc * δ) * (cc * δ) +
      w225675 x * (√(cc * δ * (2 * w225675 h + cc * δ)) + cc * δ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact key δ hδ.1 hδ.2.le

end w883580.Cone
