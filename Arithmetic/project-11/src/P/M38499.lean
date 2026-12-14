import P.M56484
import P.M28137

noncomputable section
namespace w403962.w560503
open w439130
open w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
private theorem w548419 (a : v174850 dep) :
    v957260 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * w269440 p v := by
  rw [v957260, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem w504994 : (1 : v129527 K dep) ∈ w271546 p dep K 1 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K 1 0)) 0

private theorem w952001 : (1 : v129527 K dep) ∈ w548977 p dep K 1 0 := by
  simpa using w595802 (Submodule.zero_mem (w548977 p dep K 1 0)) 0

private theorem w285005 {σ : Type} (s : Finset σ) (f : σ → v129527 K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ w271546 p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ w271546 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w504994
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact w294710 (w539713 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem w340249 {σ : Type} (s : Finset σ) (f : σ → v129527 K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ w548977 p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ w548977 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w952001
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact w256183 (w595802 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem w579604 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K 1 γ) :
    Q ∈ w271546 p dep K 1 γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans hγ

private theorem w123060 {γ : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w548977 p dep K 1 γ) :
    Q ∈ w271546 p dep K 1 γ :=
  w606670.2 fun a ha => (w423200.1 hQ a ha).le

private theorem w528427 (I : v174850 dep) :
    (monomial I 1 : v129527 K dep) ∈ w548977 p dep K 1 (v957260 p 1 I) :=
  w423200.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem w272263 {γ : ℝ} (hγ : γ < 0) {Q : v129527 K dep}
    (hQ : Q ∈ w548977 p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := w073840 (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [w423200.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees

section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (w103486 : ι' → ℕ)

theorem w278486 (z : w300491 p ι (v129527 K w103486)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ w271546 p w103486 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : v129527 K dep} {γ : ℝ} (hQ : Q ∈ w271546 p dep K 1 γ) : ev K dep z Q ∈ w271546 p w103486 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w579604 ?_ (w285005 a.support _ a (fun v => c * w269440 p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * w269440 p v) = c * v957260 p 1 a := by
        rw [w548419, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (w606670.1 hQ a ha) hc

theorem w312919 (z : w300491 p ι (v129527 K w103486)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ w548977 p w103486 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : v129527 K dep} {γ : ℝ} (hQ : Q ∈ w548977 p dep K 1 γ) : ev K dep z Q ∈ w548977 p w103486 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := w340249 a.support _ a (fun v => c * w269440 p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * w269440 p v) = c * γ := by
    rw [← w423200.1 hQ a ha, w548419, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values

section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

theorem w456605 (Q : v129527 K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ w548977 p _ K 1 γ)
    (hγ : γ ≤ k) (hc : 0 ≤ c) (w214124 ε : w300491 p (Fin N) (v129527 K fun _ : ι => n))
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (E : w300491 p (Fin N) (v129527 K fun _ : κ => n))
    (w966046 : ∀ j, ∀ l < n, (w214124 j).coeff l ∈ w271546 p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ w548977 p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j,
      WittVector.truncate n (ε j) = WittVector.truncate n (w300491.map (ev K _ r).toRingHom E j)) :
    ev K _ (w214124 + ε) Q - ∑ I ∈ (w073250 p _ K Q).support with v957260 p 1 I < 1,
        ev K _ w214124 (D p K I Q) * ev K _ ε (monomial I 1) ∈
      w783971 p K n k r * w271546 p _ K 1 (c * γ) := by
  classical
  rw [w357961.w560388.w846893.v393700 w214124 ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => v957260 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := w168005 I hQ
  by_cases w506400 : v957260 p 1 I ≤ γ
  · have w000881 : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [w357961.w560388.w846893.w480998 (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, w968919]
    have w653040 : ev K _ E (monomial I 1) ∈ w548977 p (fun _ : κ => n) K 1 (v957260 p 1 I) := by
      have h := w312919 (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (w528427 I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) w214124 (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [w000881]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact w910113.2 fun a ha => (w423200.1 w653040 a ha).symm ▸ hI.2
      · exact w606670.2 fun a ha => (w423200.1 w653040 a ha).trans_le (w506400.trans hγ)
    · refine w579604 ?_ (w278486 (fun _ : Fin N => n) (fun _ : ι => n) w214124 hc w966046
        (w123060 hD))
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (w073840 (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [w272263 (sub_neg.2 (not_le.1 w506400)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor

end w403962.w560503

end
