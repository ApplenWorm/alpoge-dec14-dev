module

public import P.M84477

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w740556

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem w117175 (b : R) (a : μ ⊕ ι → C) :
    r.v832052 (fun _ : Unit => b) a ≤ r.v832052 (fun _ : Unit => b) (a ∘ .inl) + r.v832052 (fun _ : Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod : (Matrix.of fun (_ : Unit) (_ : Unit ⊕ Unit) => (1 : ℚ)) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row

theorem w738124 (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.v832052 (fun _ : Unit => b) a + ∑ m, r.v122109 b (a (e m)) ≤
      r.v832052 (fun _ : Unit => b) (a ∘ e) + ∑ i, r.v122109 b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.v832052 (fun _ : Unit => b) (a ∘ E) = r.v832052 (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.v182645 (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := w117175 r b (a ∘ E)
  have h3 := r.w428314 (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.v122109 b (a i) = ∑ m, r.v122109 b (a (e m)) + ∑ i, r.v122109 b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold w141786.v832052 at h2 ⊢
  linarith
end rank

theorem w461493 {C R : Type} {r : w879198 C R} (hr : r.w633124) (b : Tag R) (c : C) (h : ℝ) :
    r.v122109 b ⟨c, h⟩ = Real.exp h * r.v122109 b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, w141786.v122109] using key

def w066270 {A : Type} [Fintype A] (l : ℝ) (c : v879065 A) (n : ℕ) : w930260 :=
  w482381 l (fun _ : Unit => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 A)
    (fun i : Fin (n + 1) => v879065.v361912 fun p => if p = i then v879065.v425603 A else c) fun _ _ => 1

def w828418 {A : Type} [Fintype A] (l : ℝ) (c : v879065 A) (β : ℝ) : w930260 :=
  w482381 l (fun _ : Unit => v879065.v425603 A) (fun o : Bool => if o then c.up β else v879065.v425603 A) fun _ _ => 1

def v135461 {A P : Type} [Fintype A] [Fintype P] (c : v879065 A) (f : P → Bool) : v879065 (P → A) :=
  v879065.v361912 fun p => if f p then c else v879065.v425603 A

theorem w690502 {A P : Type} [Fintype A] [Fintype P] (c : v879065 A) (f : P → Bool) (l β : ℝ) :
    (v135461 c f).up (l * ∑ p, if f p then β else 0) =
      v879065.v361912 fun p => if f p then c.up (l * β) else v879065.v425603 A := by
  rw [v135461, mul_sum, ← w369246]
  congr 1
  funext p
  cases f p <;> simp [w972818]

theorem w877885 {A P : Type} [Fintype A] [Fintype P] (c : v879065 A) (f : P → Bool) :
    (v135461 c f).w570589 ≤ Fintype.card P * c.w570589 := by
  refine (v879065.w253751 _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [w551072] using c.w806102
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, v879065 (𝒜 σ)}

theorem w835647 {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (v908891 l (v879065.v425603 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (v908891 l (v879065.v361912 fun _ : ι => v879065.v425603 (𝒜 σ)) (v135461 (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [v135461, w353526]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (w465424 F hl.le l).symm)
  · exact hP

theorem w116920 (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).w570589) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (v908891 l (v879065.v425603 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (w828418 l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (w066270 l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have w568858 := w835647 F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := w564593 F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => v135461 (c σ) f)
    (fun (_ : Unit) σ => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 (𝒜 σ))
    (fun f => squeeze_zero (fun _ => v879065.w806102 _) (fun σ => w877885 _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => v879065.w806102 _) (fun σ => v879065.w253751 _) (by simp [w551072]))
    fun f _ => ⟨_, (w568858 f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have w313712 (f) : r.v122109 ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [w461493 hshift, tendsto_nhds_unique (hr.v122109 F f ()) (w568858 f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have w264725 : ∑ f, r.v122109 ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [w313712]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.v122109 ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.v122109 ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [w313712, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have w619423 : T ^ (n + 1) ≤ r.v832052 (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := w425390 F (P := Fin (n + 1)) l hl (v879065.v425603 (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else v879065.v425603 _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, w972818, a, w690502, w828418] using h
  refine ⟨r.v832052 (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [w972818, w066270, v135461, e]
  · have w974735 : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := w738124 r ⟨(), 0⟩ a he
    rw [w264725, hsome, w974735] at split
    rw [Real.exp_nat_mul] at hcol
    unfold w141786.v832052 at split w619423 ⊢
    linarith

theorem w199817 {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have w307765 : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one w307765).2 hn
  have w565316 : u * Q = n + 1 := div_mul_cancel₀ _ w307765.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) w307765.le (by linarith) (n + 1)
  have upper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have h1 : 1 + 1 / Q ≤ Real.exp (1 / Q) := by linarith [Real.add_one_le_exp (1 / Q)]
    have h2 : Real.exp (1 / Q) ^ (n + 1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q ^ (n + 1) * Real.exp (1 / Q) ^ (n + 1) := by gcongr
      _ ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
          rw [h2]
          gcongr
          linarith
  have expand : Q ^ (n + 1) * (1 + u + u ^ 2) = Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [← w565316]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have w462571 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end w357961.v174784.w740556
