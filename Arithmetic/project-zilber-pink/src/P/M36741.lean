module
public import P.M26028
import P.M90125
import P.M77897
import P.M88122

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492
namespace v522024
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

theorem w572166 {J : Type} [Fintype J] (x : J → M.F) : (w768039 x).v463997 = ∑ j, (x j).v463997 := by
  have h1 : (w768039 fun _ : J => (w560912.const 1 : M.F)) = w560912.const 1 := by
    refine w560912.ext (funext fun a => (w023178.w120855 (w333347 _) a).trans ?_)
    simp only [w560912.w683294]
    split_ifs <;> simp [w800802, w738055]
  have h2 := w075336 (fun _ : J => (w560912.const 1 : M.F)) x
  rw [h1, w560912.w120078, one_mul] at h2
  simp [h2, w560912.w120078]

theorem w622239 (q : ℕ) : v296260 (M.Sub (Fin q)) = q * M.v296260 := by
  have h : v296260 (M.Sub (Fin q)) = w322504.w553964 (w264436 fun _ : Fin q => (⊤ : M.Sub Unit)) := by
    rw [w800802]
    rfl
  rw [h, w918782]
  simp [w322504.v296260]

theorem w226825 (z : M.F) (q : ℕ) : (w459726 z q).v463997 = (w459726 (0 : M.F) q).v463997 + q * z.v463997 := by
  show (w768039 _).v463997 = (w768039 _).v463997 + _
  rw [w572166, w572166]
  simp [w560912.w669734, w560912.w745794, Finset.sum_add_distrib]
  ring

theorem w894653 (z : M.F) (q : ℕ) (a : ℝ) : (w459726 z q).step a = w264436 fun i : Fin q => z.step (a - (i : ℕ)) := by
  refine (w023178.w120855 (w333347 _) a).trans ?_
  simp only [w560912.w328518]

theorem w717263 (z : M.F) (c : ℝ) (q : ℕ) : w459726 (z.v933416 c) q = (w459726 z q).v933416 c := by
  refine w560912.ext (funext fun a => ?_)
  rw [w560912.w328518, w894653, w894653]
  simp only [w560912.w328518, sub_right_comm]

theorem w009024 {L : Type*} [w694147 L] {t : ℝ≥0} (ht : t ≠ 0) (x : w560912 L) (c : ℝ) :
    t • x.v933416 c = (t • x).v933416 (t * c) := by
  refine w560912.ext (funext fun a => ?_)
  rw [w560912.w927538 ht, w560912.w328518, w560912.w328518, w560912.w927538 ht]
  rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast ht)]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem w350145 (c : w569116 M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.w324956 g hg q).v463997 = q * (c.v892529 p).v463997 := by
  rw [w560912.w083603, w560912.w083603, ← integral_const_mul]
  congr 1
  funext a
  have h1 : (c.w324956 g hg q).step a = (c.step a).w324956 g q := w023178.w120855 _ a
  have h2 : (c.v892529 p).step a = (c.step a).v892529 p := w023178.w120855 _ a
  have h3 : val ((c.step a).w324956 g q) = q * val ((c.step a).v892529 p) := by
    show w322504.w553964 _ = _ * w322504.w553964 _
    rw [w657597.w476950 _ hg, w657597.w453610 _ hp]
  have h4 : v296260 (M.Sub Unit) = M.v296260 := rfl
  rw [h1, h2, h3, w622239, h4]
  split_ifs <;> ring

include hg in
theorem w847073 (𝔟 : w657597 M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.w324956 g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.w324956 g m).1 := by
  rw [← w657597.w646632 𝔟 hg m n]
  refine v747052.Sub.v205885.2 ?_
  convert hy using 1
  funext i
  simp only [v089970, LinearMap.coe_mk, AddHom.coe_mk, w165934, ← pow_add, Polynomial.coeff_X_pow]
  by_cases hi : (i : ℕ) < n
  · rw [h i hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨i - n, by omega⟩ (fun j _ hj => by
      rw [ite_eq_right (fun e => hj (Fin.ext (by simp only; omega))), zero_smul]) (by simp)]
    rw [ite_eq_left (by simp only; omega), one_smul]
    congr 1
    ext
    simp only
    omega

variable [Infinite K] (D : v999155 M k) (hk : 2 ≤ k) (hoff : D.w932892 (w110438 g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem w196742 (q : ℕ) : w459726 (0 : M.F) q ⊞₂ ξ⁻¹ • D.v565840.w324956 g hg q = w459726 (ξ⁻¹ • D.v565840.v892529 (w110438 g)) q := by
  refine w560912.w044329 (fun a b => ?_) ?_
  · rw [v747052.Sub.v186788]
    rintro y ⟨hy0, w100784⟩
    rw [w894653] at hy0
    rw [w894653, w380618]
    have w513829 : (ξ⁻¹ • D.v565840.w324956 g hg q).step b = (D.v565840.step (b * ξ)).w324956 g q := by
      rw [w560912.w927538 (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
      exact w023178.w120855 _ _
    rw [w513829] at w100784
    have hz : ∀ i : Fin q, (i : ℝ) < a → y i = 0 := fun i hi => by
      have := (w380618 _ y).1 hy0 i
      rw [w560912.w767154, ite_eq_right (by linarith), v747052.Sub.v254729] at this
      exact congrFun ((Submodule.mem_bot K).1 this) ()
    obtain ⟨n, hnq, w047994, w260135⟩ : ∃ n ≤ q, (∀ i : Fin q, (i : ℕ) < n → y i = 0) ∧
        ∀ i : Fin q, n ≤ (i : ℕ) → a ≤ n := by
      refine ⟨min ⌈a⌉₊ q, min_le_right _ _, fun i hi => hz i ?_, fun i hi => ?_⟩
      · exact Nat.lt_ceil.1 (lt_of_lt_of_le hi (min_le_left _ _))
      · rw [min_eq_left (by omega)]
        exact Nat.le_ceil a
    obtain ⟨m, rfl⟩ : ∃ m, q = m + n := ⟨q - n, by omega⟩
    have ht := w847073 hg (D.v565840.step (b * ξ)) w100784 w047994
    have hl := (w380618 _ _).1 (v747052.Sub.v186788.1 (w854636 D hk hg hoff (b * ξ) m) ht)
    intro i
    rw [w560912.w927538 (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
    by_cases hi : (i : ℕ) < n
    · rw [w047994 i hi]
      exact Submodule.zero_mem _
    · have w660186 : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      have han := w260135 i (not_lt.1 hi)
      have hj := hl ⟨i - n, by omega⟩
      have hyi : y ⟨n + (i - n), by     omega⟩ = y i := congrArg y (Fin.ext (by simp only; omega))
      rw [hyi] at hj
      refine v747052.Sub.v186788.1 ((D.v565840.v892529 (w110438 g)).anti ?_) hj
      simp only [Nat.cast_sub (not_lt.1 hi)]
      nlinarith
  · rw [w226825, w560912.w064075, w560912.w064075, w350145 hg D.v565840 hoff.1 q]
    exact le_of_eq (by push_cast; ring)

theorem w945502 (q : ℕ) (y : w560912 (M.Sub (Fin q))) : w530770 (D.v565840.w324956 g hg q) y / ξ ≤
    w530770 (w459726 (ξ⁻¹ • D.v565840.v892529 (w110438 g)) q) y - w530770 (w459726 (0 : M.F) q) y := by
  rw [← w196742 hg D hk hoff hξ h0 q]
  have h1 := w828581 y (w459726 (0 : M.F) q) (ξ⁻¹ • D.v565840.w324956 g hg q)
  rw [w659468] at h1
  rw [w044525 (D.v565840.w324956 g hg q), w044525 _ y, w044525 _ y, div_eq_inv_mul]
  push_cast at h1
  linarith

include hg in
theorem w177853 (c : w569116 M) : D.v565840.w545985 c / ξ ≤ c.v748064 g (ξ⁻¹ • D.v565840.v892529 (w110438 g)) := by
  refine ge_of_tendsto (w569116.w596960 hg c _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h1 := w945502 hg D hk hoff hξ h0 q (c.w324956 g hg q)
  have h2 := w569116.w215048 hg D.v565840 c q
  rw [le_div_iff₀ (by exact_mod_cast hq), div_mul_eq_mul_div, mul_comm]
  exact le_trans (by gcongr) h1

include hg in
theorem w798403 (hM : M.v296260 = 1) (z : M.F) :
    w225675 (D.v565840.v892529 (w110438 g)).w219048 ^ 2 / ξ - dist z.w219048 (ξ⁻¹ • (D.v565840.v892529 (w110438 g)).w219048) * w225675 (D.v565840.v892529 (w110438 g)).w219048
      + z.v463997 * (D.v565840.v892529 (w110438 g)).v463997 ≤ D.v565840.v748064 g z := by
  have hm : v296260 (M.Sub Unit) = 1 := hM
  have w081924 : ∀ (x : M.F) (t : ℝ), D.v565840.v748064 g (x.v933416 t) = D.v565840.v748064 g x + t *
      (D.v565840.v892529 (w110438 g)).v463997 :=
    fun x t => by
    refine tendsto_nhds_unique (w569116.w596960 hg D.v565840 _) ?_
    refine ((w569116.w596960 hg D.v565840 x).add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [w717263, w560912.w129695, w350145 hg D.v565840 hoff.1 q]
    field_simp
    ring
  have hct := w177853 hg D hk hoff hξ h0 D.v565840
  rw [w569116.w439138 D.v565840 hoff.1] at hct
  set h := D.v565840.v892529 (w110438 g)
  have hw : (ξ⁻¹ • h).w219048 = ξ⁻¹ • h.w219048 := by
    rw [w560912.w219048, w560912.w219048, w009024 (inv_ne_zero h0), w560912.w064075]
    congr 1
    ring
  have w240097 : w225675 h ^ 2 = w225675 h.w219048 ^ 2 + h.v463997 ^ 2 := by rw [w560912.w643623 hm]; ring
  have w767044 : 0 ≤ w225675 h := dist_nonneg
  have hdist : ∀ s : ℝ, dist ((ξ⁻¹ • h).v933416 s) z ^ 2 =
      dist z.w219048 (ξ⁻¹ • h.w219048) ^ 2 + ((ξ : ℝ)⁻¹ * h.v463997 + s - z.v463997) ^ 2 := fun s => by
    rw [w560912.w633724 hm, w560912.w859308 hm, hw, w560912.w669734, w560912.w064075, hm,
        dist_comm]
    push_cast
    ring
  set A := w225675 h.w219048
  set m := h.v463997
  set μ := z.v463997
  set d := dist z.w219048 (ξ⁻¹ • h.w219048)
  have hA : 0 ≤ A := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (d + 1)
  have hε : 0 < ε := by positivity
  have w851128 : d * ε ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hA' : 0 < A + ε := by positivity
  set S := √((A + ε) ^ 2 + m ^ 2)
  have hS : S ^ 2 = (A + ε) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set s := d * m / (A + ε) + μ - (ξ : ℝ)⁻¹ * m with hs
  have hlip := w569116.w887848 hg D.v565840 ((ξ⁻¹ • h).v933416 s) z
  rw [w569116.w439138 D.v565840 hoff.1, Real.sqrt_sq w767044, w081924] at hlip
  have hD : dist ((ξ⁻¹ • h).v933416 s) z ≤ d * S / (A + ε) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_eq ?_)
    rw [hdist, div_pow, mul_pow, hS, hs]
    field_simp
    ring
  have w926722 : w225675 h ≤ S := (sq_le_sq₀ w767044 hS0).1 (by rw [hS, w240097]; nlinarith)
  have e1 : dist ((ξ⁻¹ • h).v933416 s) z * w225675 h ≤ d * S / (A + ε) * S := mul_le_mul hD w926722 w767044
      (by positivity)
  have e2 : d * S / (A + ε) * S = d * (A + ε) + d * m ^ 2 / (A + ε) := by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, hS]
    field_simp
  have w694113 : s * m = d * m ^ 2 / (A + ε) + μ * m - (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hs]; ring
  have w033666 : w225675 h ^ 2 / ξ = A ^ 2 / ξ + (ξ : ℝ)⁻¹ * m ^ 2 := by rw [w240097]; ring
  linarith

end v522024
end w904492
end w357961
