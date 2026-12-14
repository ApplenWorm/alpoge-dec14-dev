module
public import P.M28137
public import Q.M62093

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w600693
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def w161593 (v : v973332 fun _ : Fin d => n) : w548559.V d := v.1

theorem w404180 : Function.Injective (w161593 : v973332 (fun _ : Fin d => n) → w548559.V d) :=
  fun _ _ h => Subtype.ext h

theorem w263582 {ι : Type} [Fintype ι] [DecidableEq ι] : w502878 (Finset.univ : Finset ι) = 1 :=
  funext fun l => if_pos (Finset.mem_univ l)

theorem w509001 (a : v174850 fun _ : Fin d => n) :
    (Finsupp.weight (w548559.w765952 p) (a.mapDomain w161593) : ℝ) = v957260 p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : Finsupp.weight (w548559.w765952 p) (a.mapDomain w161593) =
      Finsupp.weight (w544844 p n Finset.univ) a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
    | single v k =>
      rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
      simp only [w544844, Finset.mem_univ, if_true, Nat.sub_self, add_zero, w548559.w765952, w161593]
  have h := w965482 (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  rw [w263582] at h
  rw [e, mul_div_assoc', eq_div_iff hp, h]

variable {K : Type} [Field K]

theorem w201171 {Q : v129527 K fun _ : Fin d => n} {b : w548559.V d →₀ ℕ}
    (hb : b ∈ (rename w161593 Q).support) : ∃ a ∈ Q.support, b = a.mapDomain w161593 := by
  classical
  rw [support_rename_of_injective w404180] at hb
  exact (Finset.mem_image.1 hb).imp fun a ⟨ha, e⟩ => ⟨ha, e.symm⟩

theorem w544138 {N : ℝ} {Q : v129527 K fun _ : Fin d => n} (hQ : Q ∈ w271546 p _ K 1 N) :
    w548559.w821299 (w548559.w765952 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename w161593 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := w201171 hb
  apply Nat.le_floor
  rw [w509001]
  gcongr
  exact w606670.1 hQ a ha

theorem w757073 {θ : ℝ} (hθ : 0 < θ) {Q : v129527 K fun _ : Fin d => n} (hQ : Q ∈ w518310 p _ K 1 θ) :
    w548559.w423888 (w548559.w765952 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename w161593 Q) := by
  have hc : (0 : ℝ) < (p : ℝ) ^ n / p := by have := (Fact.out : p.Prime).pos; positivity
  intro b hb
  obtain ⟨a, ha, rfl⟩ := w201171 hb
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), w509001]
  gcongr
  exact w230301.1 hQ a ha

theorem w894215 (Q : v129527 K fun _ : Fin d => n) :
    rename w161593 Q ∈ supported K {v : w548559.V d | w548559.w184331 v < n * d} := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename w161593 Q)).trans ?_
  intro v w573381
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 w573381)
  show u.1.2 * d + (u.1.1 : ℕ) < n * d
  have h := Nat.mul_le_mul_right d (show u.1.2 + 1 ≤ n from u.2)
  rw [add_mul] at h
  have := u.1.1.2
  omega

theorem w050642 (z : w300491 p (Fin d) K) (Q : v129527 K fun _ : Fin d => n) :
    w548559.trans z (rename w161593 Q) = rename w161593 (v159054 _ K z Q) := by
  rw [v159054, w968919, w548559.trans, w548559.ev, aeval_rename]
  change ev K (fun _ : Fin d => n) (fun i => w548559.w220534 p K _ (z i) + w548559.w317477 p K i) Q = _
  refine DFunLike.congr_fun (w480998 fun i => ?_) Q
  rw [w300491.v984210, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [w300491.map, w548559.w220534]
  · refine TruncatedWittVector.ext fun j => ?_
    simp [WittVector.coeff_truncate, w300491.map, w317477, w548559.w317477, j.2, w161593]
    exact (rename_X (R := K) w161593 (⟨(i, j), j.2⟩ : v973332 fun _ : Fin d => n)).symm

omit [Fact p.Prime] in
theorem w611123 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K}
    (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  classical
  let S : Finset K := (Finset.range (D + 1)).image Nat.cast
  have hS : S.card = D + 1 := by
    rw [Finset.card_image_of_injOn fun a ha b hb => CharP.natCast_injOn_Iio K p
      (show a < p by simp at ha; omega) (show b < p by simp at hb; omega), Finset.card_range]
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S) (fun i => ?_) fun x hx => ?_
  · rw [hS]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    convert h (fun i => (k i : ℤ)) (fun i => by have := Finset.mem_range.1 (hk i); omega) using 3
    exact funext fun i => by simp [hkx]

theorem w623496 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : v129527 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ w271546 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ w084218 _ K (w664217 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨B, hB⟩ := w548559.w137133 (n * d) M
  refine ⟨B, fun p _ w790301 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra w307765
  have w679712 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    apply Nat.floor_le_of_le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := by gcongr
      _ = M * (θ * ((p : ℝ) ^ n / p)) := by ring
      _ ≤ M * ((⌊θ * ((p : ℝ) ^ n / p)⌋₊ : ℝ) + 1) := by gcongr; exact (Nat.lt_floor_add_one _).le
      _ = ((M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  have w669174 : rename w161593 Q ≠ 0 := fun h =>
    w307765 (rename_injective w161593 w404180 (h.trans (map_zero _).symm))
  obtain ⟨H, w152520, w169195, w076112⟩ := hB (w548559.w330366 (p := p) (n := d) (k := K)) (rename w161593 Q) _ _
    w669174 (w894215 Q) (w544138 hQ) (Nat.succ_pos _) w679712
  obtain ⟨H₀, rfl, w795580⟩ := w548559.w683905.w890324 w790301 w169195
  apply w152520
  suffices hz : H₀ = 0 by rw [hz, map_zero]
  refine w611123 w790301 w795580 fun ω w860381 => ?_
  have key := w076112 (w548559.trans (w664217 p K ω)) (w548559.w965998 _) (w548559.w986792 _) (by
    rw [w050642]
    exact w757073 hθ (hω ω w860381))
  rw [w548559.w976085, w548559.ev, aeval_rename] at key
  simpa [Function.comp_def, w657135, aeval_eq_eval] using key

end w357961.w560388.w846893.w600693
