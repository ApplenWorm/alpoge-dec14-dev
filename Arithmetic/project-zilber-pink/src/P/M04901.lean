module
public import P.M19792

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w600693
open MvPolynomial w548559

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section w665400
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : w560912 S} {m : ℕ} {σ : Type}

theorem w266792 (c : ℤ) : w265716 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using w265716.v665726
  | succ k ih => simpa using ih.add w265716.v122109
  | pred k ih => simpa [sub_eq_add_neg] using ih.add w265716.v122109.v480196

theorem w724631 (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ)
    (hu : ∀ i, w265716 Φ γ m (u i)) {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
    w265716 Φ (e₀ * γ) m (aeval u P) := by
  classical
  rw [P.as_sum, map_sum]
  refine w265716.v078602 fun a ha => ?_
  have key (s : Finset σ) : w265716 Φ ((∑ i ∈ s, a i : ℕ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    refine Finset.induction_on s (by simpa using w265716.v122109) fun i s hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
    exact ((hu i).pow _).mul ih
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast, Finsupp.prod]
  exact ((w266792 _).mul (key _)).mono hm <| (zero_add _).trans_le <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree ha).trans hP) hγ

theorem w032307 (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, w265716 Φ 0 m (c i)) (hu : ∀ i, w265716 Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    w265716 Φ γ m (aeval u P - aeval c P) := by
  have hu0 (i : σ) : w265716 Φ 0 m (u i) := by simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using w265716.v665726
  | add P Q hP hQ => simpa only [map_add, add_sub_add_comm] using hP.add hQ
  | mul_X P i hP =>
    have w860387 := (w724631 hm le_rfl hc (le_refl P.totalDegree)).v712382 (mul_zero _)
    have h := ((hP.mul (hu0 i)).v712382 (add_zero γ)).add ((w860387.mul (hu i)).v712382 (zero_add γ))
    convert h using 1
    simp only [map_mul, aeval_X]; ring

theorem w104209 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A)
    (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

theorem w126766 (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (w664217 p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  rw [← eq_intCast (Int.castRingHom (WittVector p S)), ← aeval_eq_eval, w104209]
  rfl

theorem w520218 {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : w300491.v254319 k (w664217 p S z) = w664217 p S z :=
  funext fun l => Function.iterate_fixed (map_intCast _ (z l)) (k l)

theorem w855378 {ι : Type} (k : ι → ℕ) (x y : w300491 p ι S) :
    w300491.v254319 k (x - y) = w300491.v254319 k x - w300491.v254319 k y :=
  funext fun l => iterate_map_sub _ (k l) (x l) (y l)

theorem w763474 [CharP S p] {ι : Type} (k : ι → ℕ) (x : w300491 p ι S) (l : ι) (j : ℕ) :
    (w300491.v254319 k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff (x l) (k l) j

theorem w392503 [CharP S p] {ι : Type} (k : ι → ℕ) (x : w300491 p ι S) (l : ι) {γ : ℤ}
    (h : w265716 Φ γ m (x l)) {j : ℕ} (hj : j ≤ m) :
    (w300491.v254319 k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [w763474, show γ * (p : ℤ) ^ k l * (p : ℤ) ^ j = ((p ^ k l : ℕ) : ℤ) * (γ * (p : ℤ) ^ j) by
    push_cast; ring]
  exact Φ.pow (h j hj) _
end w665400

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def w596062 (Ξ : ι → MvPolynomial (Fin d) ℤ) : w300491 p ι (v129527 K fun _ : Fin d => n) :=
  w300491.v254319 (fun l => n - dep l) fun l => aeval (w317477 p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem w079847 (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : v129527 K dep) :
    ev K _ (w664217 p K z) (ev K dep (w596062 p n K dep Ξ) R) =
      ev K dep (w664217 p K fun l => eval z (Ξ l)) R := by
  have w943557 (l : ι) : WittVector.truncate n
      (WittVector.map (ev K (fun _ : Fin d => n) (w664217 p K z) : _ →+* K)
        (aeval (w317477 p (fun _ : Fin d => n) K) (Ξ l))) =
      WittVector.truncate n ((eval z (Ξ l) : ℤ) : WittVector p K) := by
    rw [w104209, w104209, ← w126766, w104209]
    congr 2
    funext i
    exact w920867 (K := K) (dep := fun _ : Fin d => n) (w664217 p K z) i
  rw [w968919, ← w520218 fun l => n - dep l]
  refine DFunLike.congr_fun (w480998 fun l => TruncatedWittVector.ext fun j => ?_) R
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) (w943557 l)
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, w664217] at hj
  simp only [WittVector.coeff_truncate, w596062, w300491.map, WittVector.map_coeff, w763474, map_pow,
    w664217, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem w657401 (hn : ∀ l, dep l ≤ n) (a : v174850 dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (w731930 p a l : ℤ) : ℤ) : ℝ) * p = v957260 p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [w723958]
  push_cast
  simp only [Finset.sum_mul, Pi.one_apply, one_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [pow_sub₀ _ hp (hn l)]; field_simp

theorem w096449 (a : v174850 fun _ : Fin d => n) :
    ((Finsupp.weight (w544844 p n Finset.univ) a : ℕ) : ℝ) * p = v957260 p 1 a * (p : ℝ) ^ n := by
  simpa [w263582] using
    w965482 (p := p) (dep := fun _ : Fin d => n) (fun _ => le_rfl) Finset.univ a

theorem w288347 (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (w943557 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ}
    {R : v129527 K dep} (hR : R ∈ w271546 p dep K 1 N) :
    ev K dep (w596062 p n K dep Ξ) R ∈ w271546 p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (w100584 p (fun _ : Fin d => n) K n Finset.univ).F := w957124 _
  have hw (j : ℕ) (i : Fin d) : w265716 (w100584 p (fun _ : Fin d => n) K n Finset.univ) 1 j
      (w317477 p (fun _ : Fin d => n) K i) := by
    simpa using w278581 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
  have hΦ : ev K dep (w596062 p n K dep Ξ) R ∈
      (w100584 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine w566167 _ hm (fun c => w789809 _ c)
      (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => w392503 (fun l => n - dep l) (fun l => aeval (w317477 p _ K) (Ξ l)) l
        (w724631 hm zero_le_one (hw j) (w943557 l)) le_rfl) fun a ha => ?_
    have e : ((∑ l, (e₀ : ℤ) * 1 * (p : ℤ) ^ (n - dep l) * (w731930 p a l : ℤ) : ℤ) : ℝ) * p =
        e₀ * (v957260 p 1 a * (p : ℝ) ^ n) := by
      rw [← w657401 hn a]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Int.le_floor, le_div_iff₀ hp, e, mul_assoc]
    gcongr
    exact w606670.1 hR a ha
  refine w606670.2 fun a ha => ?_
  have h1 := w731466.1 hΦ a ha
  rw [w891024, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, w096449] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem w314584 (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : v129527 K dep}
    (hR : R ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (w596062 p n K dep Ξ) R ∈ w084218 _ K (w664217 p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := w039200 (fun _ : Fin d => n) K n Finset.univ (w664217 p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => w957124 _ hxy hQ
  have hK (c : K) : algebraMap K _ c ∈ Φ.F 0 := by
    change v159054 _ K (w664217 p K ω) (algebraMap K _ c) ∈ (w178168 K _).F 0
    rw [AlgHom.commutes]; exact w789809 _ c
  set η : w300491 p ι (v129527 K fun _ : Fin d => n) := w300491.v254319 (fun l => n - dep l)
    ((fun l => aeval (w317477 p (fun _ : Fin d => n) K) (Ξ l)) - w664217 p _ fun l => eval ω (Ξ l))
    with hη
  have e : w596062 p n K dep Ξ = w300491.map (algebraMap K _) (w664217 p K fun l => eval ω (Ξ l)) + η := by
    rw [w596062, hη, w855378, w520218, w300491.w117707, add_sub_cancel]
  have h : ev K dep η (v159054 dep K (w664217 p K fun l => eval ω (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine w566167 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l)) (fun l j hj => ?_)
      fun a ha => ?_
    · rw [hη]
      refine w392503 (fun l => n - dep l) _ l ?_ le_rfl
      rw [Pi.sub_apply, w664217, ← w126766]
      refine w032307 hm (by norm_num) (fun i => w266792 _) (fun i => ?_) _
      have hi := w651624 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n)
        Finset.univ (w664217 p K ω) i (hj.trans_le (hn l))
      rwa [w300491.w117707, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at hi
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, w657401 hn]
      gcongr
      exact w230301.1 hR a ha
  rw [w649195, ← e] at h
  refine w230301.2 fun a ha => ?_
  have h1 := w731466.1 h a ha
  have h2 : Finsupp.weight (fun v => -(w544844 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (w544844 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← w891024]; simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
    w096449] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end w357961.w560388.w846893.w600693
