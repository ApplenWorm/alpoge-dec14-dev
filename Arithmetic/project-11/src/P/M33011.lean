import P.M88377

noncomputable section
namespace w403962.w560503.w670563
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

theorem w282860 {Q : v129527 K dep} {a b : ℝ} (hQ : Q ∈ w271546 p dep K ω a) (h : a ≤ b) :
    Q ∈ w271546 p dep K ω b :=
  w606670.2 fun x hx => (w606670.1 hQ x hx).trans h

theorem w504994 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  refine w606670.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, map_zero]

theorem w256765 {Q : v129527 K dep} {a : ℝ} (hQ : Q ∈ w271546 p dep K ω a) (n : ℕ) :
    Q ^ n ∈ w271546 p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w504994
  | succ n ih =>
    rw [pow_succ]
    exact w282860 (w294710 ih hQ) (le_of_eq (by push_cast; ring))

theorem w923681 {ι : Type} (s : Finset ι) (f : ι → v129527 K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ w271546 p dep K ω (a i)) : ∏ i ∈ s, f i ∈ w271546 p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact w504994
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w294710 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w206469 {τ : Type} (y : τ → v129527 K dep) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ v, y v ∈ w271546 p dep K ω w) (f : MvPolynomial τ K) :
    aeval y f ∈ w271546 p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ w271546 p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    w923681 _ _ _ fun i _ => w256765 (hy i) (a i)
  refine Submodule.smul_mem _ _ (w282860 hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have w860464 : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left w860464 hw

end degrees

section w546284
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem w786542 (l : σ) :
    w199037 p (fun _ : σ => m + 1) K (X l) ∈ w271546 p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : w199037 p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [w199037, aeval_X, ← X_pow_eq_monomial]
    simp only [w317477, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine w606670.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : v973332 (fun _ : σ => m + 1) => ω v.1.1 * w269440 p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem w699511 :
    w199037 p (fun _ : σ => m + 1) K = aeval fun l => w199037 p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem w198864 (c : K) : w199037 p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (w199037 p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

omit [Fintype σ] [DecidableEq σ] in
theorem w059951 {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    w199037 p (fun _ : σ => m + 1) K f ∈ w271546 p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [w699511]
  exact w206469 _ hw (fun v => w282860 (w786542 v) (hω v)) f

omit [Fintype σ] [DecidableEq σ] in
theorem w965442 {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    w199037 p (fun _ : σ => m + 1) K (rename f P) ∈
      w271546 p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [w699511, aeval_rename]
  exact w206469 _ hw (fun v => w282860 (w786542 (f v)) (hf v)) P

omit [Fintype σ] [DecidableEq σ] in
theorem w815832 (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    w199037 p (fun _ : σ => m + 1) K f ∈ w271546 p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine w282860 (w059951 zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end w546284

section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n}

theorem w601173 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

omit [Fact p.Prime] in
theorem w444601 {j : ℕ} {x : v129527 K fun _ : ι => n} (h1 : x ∈ w271546 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ w271546 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U j) *
      w271546 p (fun _ : ι => n) K 1 k) :
    x ∈ w439130.null p K n k rr τ γ U (j + 1) := by
  rw [w439130.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem w416676 {d w219224 : ℕ} (F : ℕ → v129527 K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * w219224 ≤ k)
    (h0 : F 0 ∈
      (w439130.null p K n k rr τ γ U 1 ⊔ w783971 p K n k rr) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔
      Submodule.span K {F j}) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ))
    (w795580 : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ w271546 p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ w271546 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ w439130.null p K n k rr τ γ U (d + 1) := by
  have w058584 : (w219224 : ℝ) ≤ k := by exact_mod_cast (by omega : w219224 ≤ k)
  have h2 : (w219224 : ℝ) + w219224 ≤ k := by exact_mod_cast (by omega : w219224 + w219224 ≤ k)
  have hD : w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) ≤ w271546 p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => w282860 hx w058584
  have w065424 : w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) ≤
      w271546 p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => w282860 (w294710 hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ w439130.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ w080892
      obtain ⟨w110546, w469865⟩ := w795580 (j + 1) (by omega) w080892
      refine w444601 w110546 w469865 fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : w783971 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : w439130.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1)) *
            w271546 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (w439130.null p K n k rr τ γ U 1 ⊔ w783971 p K n k rr) *
                w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ)
              ≤ (w439130.null p K n k rr τ γ U 1 ⊔ w783971 p K n k rr) *
                  w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) :=
                w601173 hs0 le_rfl
            _ = (w439130.null p K n k rr τ γ U 1 ⊔ w783971 p K n k rr) *
                  (w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ)) :=
                mul_assoc _ _ _
            _ ≤ _ := w601173 (sup_le hC hB) w065424
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔
                w439130.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact w601173 hs1 hD
      have w264725 : (Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ Submodule.span K {F j}) *
          w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1)) *
            w271546 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (w601173 hA hD) (w601173 hB hD)) hF
      exact w264725 (hs j (by omega) f)
  exact key d hd le_rfl

end chain

end w403962.w560503.w670563
