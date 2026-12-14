import P.M82765
import P.M44118
import P.M14500

section

noncomputable section

namespace w403962.w693281

open w357961 w357961.w560388.w846893 MvPolynomial

def w921185 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    v129527 K (fun _ : ι × Fin d => n) →ₐ[K] v129527 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c q.2 a) *
      w317477 p (fun _ : ι × Fin d => n) K (q.1, a))

section w404973

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def w166583 (ω : σ → ℝ) (s : ℝ) : w548559.w560912 (v129527 K dep) where
  F γ := (w548977 p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using w595802 (zero_mem (w548977 p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using w256183 ha hb

variable {p}

private theorem w143506 (ω : σ → ℝ) (v : v973332 dep) :
    (X v : v129527 K dep) ∈ w548977 p dep K ω (ω v.1.1 * w269440 p v) := by
  simp [w423200, support_X, v957260, Finsupp.weight_single]

private theorem w437005 (ω : σ → ℝ) (x : K) : (C x : v129527 K dep) ∈ w548977 p dep K ω 0 := by
  rw [w423200]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, map_zero]

private theorem w330916 {ω : σ → ℝ} {s : ℝ} {γ : ℤ} {x : v129527 K dep} :
    x ∈ (w166583 p ω s).F γ ↔ x ∈ w548977 p dep K ω (s * γ) := Iff.rfl

end w404973

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem w056475 (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : v973332 fun _ : ι × Fin d => n) :
    w921185 p K ι d n c (X v) ∈
      w548977 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (ω v.1.1.1 * w269440 p v) := by
  let Φ := w166583 p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have w795580 (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) : w548559.w265716 Φ 1 v.1.2 (w317477 p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [w330916, w795580]
    simp only [w317477, WittVector.coeff_mk]
    split_ifs with h
    · exact w143506 (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (v129527 K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [w330916, Int.cast_zero, mul_zero, algebraMap_eq]
    exact w437005 _ x
  have w908846 := w548559.w265716.v089970 hC c huni v.1.1.2 v.1.2 le_rfl
  rw [w330916, w795580] at w908846
  rw [w921185, w695311]
  exact w908846

theorem w363799 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (a : v174850 (fun _ : ι × Fin d => n)) :
    w921185 p K ι d n c (monomial a 1) ∈
      w548977 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (v957260 p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero => simpa [v957260] using w437005 (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow, w763942]
    convert w256183 (w595802 (w056475 c ω v) k) ih using 2
    simp [v957260, Finsupp.weight_single]

theorem w649550 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : w300491 p (ι × Fin d) S) :
    (ev K (fun _ : ι × Fin d => n) z).comp (w921185 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [w921185]
  have w428092 (Q : v129527 K (fun _ : ι × Fin d => n)) := w968919 (ev K (fun _ : ι × Fin d => n) z)
    (fun q => ∑ a : Fin d, WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c q.2 a) *
      w317477 p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext w428092).trans (w480998 fun q => ?_)
  simp only [w300491.map, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_
    (w920867 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a))
  congr 1
  ext i
  simp [WittVector.map_coeff]

theorem w591712 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    w921185 p K ι d n c (w199037 p (fun _ : ι × Fin d => n) K (X q)) =
      w199037 p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have w579418 : w921185 p K ι d n c ((w317477 p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) * (w317477 p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [w317477]
    · rw [w711854.w181528 hn, w921185, w695311]
      dsimp only [w711854.v538665]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [w199037, aeval_X, map_pow, w579418, sum_pow_char_pow, map_sum, map_mul, mul_pow, aeval_C,
    algebraMap_eq]

end w403962.w693281
