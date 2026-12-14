module
public import P.M28137
public import Q.M62093

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w600693
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def w161593 (v : v973332 fun _ : Fin d => n) : w548559.V d := v.1

theorem w404180 : Function.Injective (w161593 : v973332 (fun _ : Fin d => n) → w548559.V d) := Subtype.val_injective

theorem w263582 {ι : Type} [Fintype ι] [DecidableEq ι] : w502878 (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [w502878]

theorem w509001 (a : v174850 fun _ : Fin d => n) :
    (Finsupp.weight (w548559.w765952 p) (a.mapDomain w161593) : ℝ) = v957260 p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := w965482 (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (w548559.w765952 p) (a.mapDomain w161593) = Finsupp.weight (w544844 p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj w404180]
    simp [w544844, w548559.w765952, w161593]
  rw [e, ← mul_div_assoc, ← w263582, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem w201171 {Q : v129527 K fun _ : Fin d => n} {b : w548559.V d →₀ ℕ} (hb : b ∈ (rename w161593 Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain w161593 := by
  classical
  rw [support_rename_of_injective w404180, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem w544138 {N : ℝ} {Q : v129527 K fun _ : Fin d => n} (hQ : Q ∈ w271546 p _ K 1 N) :
    w548559.w821299 (w548559.w765952 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename w161593 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := w201171 hb
  refine Nat.le_floor ?_
  rw [w509001]
  exact mul_le_mul_of_nonneg_right (w606670.1 hQ a ha) (by positivity)

theorem w757073 {θ : ℝ} (hθ : 0 < θ) {Q : v129527 K fun _ : Fin d => n} (hQ : Q ∈ w518310 p _ K 1 θ) :
    w548559.w423888 (w548559.w765952 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename w161593 Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := w201171 hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [w509001]
  exact mul_lt_mul_of_pos_right (w230301.1 hQ a ha) (by positivity)

theorem w894215 (Q : v129527 K fun _ : Fin d => n) :
    rename w161593 Q ∈ supported K {v : w548559.V d | w548559.w184331 v < n * d} := by
  classical
  rw [mem_supported]
  intro v w573381
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename w161593 Q (Finset.mem_coe.1 w573381))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem w050642 (z : w300491 p (Fin d) K) (Q : v129527 K fun _ : Fin d => n) :
    w548559.trans z (rename w161593 Q) = rename w161593 (v159054 _ K z Q) := by
  have e : w548559.trans z (rename w161593 Q) =
      ev K (fun _ : Fin d => n) (fun i => w548559.w220534 p K (MvPolynomial (w548559.V d) K) (z i) + w548559.w317477 p K i) Q := by
    rw [w548559.trans, w548559.ev, aeval_rename]
    rfl
  rw [e, v159054, w968919]
  refine DFunLike.congr_fun (w480998 fun i => ?_) Q
  rw [w300491.v984210, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [w300491.map, w548559.w220534]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) w161593 (⟨(i, j), j.2⟩ : v973332 fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, w300491.map, w317477, w548559.w317477, j.2, w161593]

omit [Fact p.Prime] in
theorem w611123 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem w623496 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : v129527 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ w271546 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ w084218 _ K (w664217 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := w548559.w137133 (n * d) M
  refine ⟨D, fun p _ w238492 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra w307765
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have w679712 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, w169195, w076112⟩ := hD (w548559.w330366 (p := p) (n := d) (k := K)) (rename w161593 Q) _ _
    (fun h => w307765 (rename_injective w161593 w404180 (by simpa using h))) (w894215 Q) (w544138 hQ)
    (Nat.succ_pos _) w679712
  obtain ⟨H₀, rfl, w795580⟩ := w548559.w683905.w890324 w238492 w169195
  refine hH ?_
  rw [w611123 w238492 w795580 fun ω h => ?_, map_zero]
  have h2 := w076112 (w548559.trans (w664217 p K ω)) (w548559.w965998 _) (w548559.w986792 _) (by
    rw [w050642]
    exact w757073 hθ (hω ω h))
  rw [w548559.w976085, w548559.ev, aeval_rename] at h2
  simpa [Function.comp_def, w657135, aeval_eq_eval] using h2

end w357961.w560388.w846893.w600693
