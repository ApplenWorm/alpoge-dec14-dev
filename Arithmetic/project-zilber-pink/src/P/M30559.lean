module

public import P.M84477

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w740556

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) {ι μ : Type} [Fintype ι]
  [Fintype μ]

theorem w117175 (b : R) (a : μ ⊕ ι → C) :
    r.v832052 (fun _ : Unit => b) a ≤
      r.v832052 (fun _ : Unit => b) (a ∘ .inl) + r.v832052 (fun _ : Unit => b) (a ∘ .inr) := by
  have hb := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr)
    (fun _ _ => 1) (fun _ _ => 1) 0).1
  have hr := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b)
    (Sum.elim (a ∘ .inl) (a ∘ .inr)) (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1)
    (Matrix.of fun _ _ => 1) (by rintro _ (_ | _) _ <;> exact le_rfl)
  have hm : (Matrix.of fun _ _ => 1 : Matrix Unit (Unit ⊕ Unit) ℚ) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) =
      fun (_ : Unit) (_ : μ ⊕ ι) => (1 : ℚ) := by
    ext _ (_ | _) <;> simp [Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
  rw [hm, hb, Sum.elim_comp_inl_inr] at hr
  unfold w141786.v832052
  exact_mod_cast hr

theorem w738124 (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.v832052 (fun _ : Unit => b) a + ∑ m, r.v122109 b (a (e m)) ≤
      r.v832052 (fun _ : Unit => b) (a ∘ e) + ∑ i, r.v122109 b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hE : r.v832052 (fun _ : Unit => b) a = r.v832052 (fun _ : Unit => b) (a ∘ E) :=
    congrArg NNReal.toReal (r.v182645 (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _)).symm
  have hl (m : μ) : E (.inl m) = e m := by simp [E]
  have h1 := w117175 r b (a ∘ E)
  have h2 := r.w428314 (fun _ : Unit => b) (a ∘ E ∘ Sum.inr) fun _ _ => 1
  have h3 : ∑ i, r.v122109 b (a i) = ∑ m, r.v122109 b (a (e m)) + ∑ j, r.v122109 b (a (E (.inr j))) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]; simp [E]
  simp only [Finset.univ_unique, Finset.sum_singleton] at h2
  unfold w141786.v832052 at *
  rw [hE]
  simp only [Function.comp_def, hl] at h1 h2 ⊢
  linarith
end rank

theorem w461493 {C R : Type} {r : w879198 C R} (hr : r.w633124) (b : Tag R) (c : C) (h : ℝ) :
    r.v122109 b ⟨c, h⟩ = Real.exp h * r.v122109 b ⟨c, 0⟩ := by
  have := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [w141786.v122109, Function.comp_def, Tag.up] using this

def w066270 {A : Type} [Fintype A] (l : ℝ) (c : v879065 A) (n : ℕ) : w930260 :=
  w482381 l (fun _ : Unit => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 A)
    (fun i : Fin (n + 1) => v879065.v361912 fun p => if p = i then v879065.v425603 A else c) fun _ _ => 1

def w828418 {A : Type} [Fintype A] (l : ℝ) (c : v879065 A) (β : ℝ) : w930260 :=
  w482381 l (fun _ : Unit => v879065.v425603 A) (fun o : Bool => if o then c.up β else v879065.v425603 A)
    fun _ _ => 1

def v135461 {A P : Type} [Fintype A] [Fintype P] (c : v879065 A) (f : P → Bool) : v879065 (P → A) :=
  v879065.v361912 fun p => if f p then c else v879065.v425603 A

theorem w690502 {A P : Type} [Fintype A] [Fintype P] (c : v879065 A) (f : P → Bool) (l β : ℝ) :
    (v135461 c f).up (l * ∑ p, if f p then β else 0) =
      v879065.v361912 fun p => if f p then c.up (l * β) else v879065.v425603 A := by
  rw [mul_sum, v135461, ← w369246]
  congr 1; funext p
  cases f p <;> simp [v879065.up, v879065.v425603]

theorem w877885 {A P : Type} [Fintype A] [Fintype P] (c : v879065 A) (f : P → Bool) :
    (v135461 c f).w570589 ≤ Fintype.card P * c.w570589 := by
  refine (v879065.w253751 _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [v879065.w570589, v879065.v425603] using c.w806102
  · exact le_rfl

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, v879065 (𝒜 σ)}

theorem w835647 {ι : Type} [Fintype ι] [DecidableEq ι]
    (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hP : Tendsto (fun σ => (v908891 l (v879065.v425603 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (v908891 l (v879065.v361912 fun _ : ι => v879065.v425603 (𝒜 σ)) (v135461 (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [v135461, w353526]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · refine tendsto_const_nhds.congr' (hA.mono fun σ h => ?_)
    have := h
    simp [w465424 F hl.le]
  · simpa using hP

theorem w116920 (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).w570589) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (v908891 l (v879065.v425603 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (w828418 l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (w066270 l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤
        Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have hu : w023300 (𝒰 : Filter S) fun (f : Fin (n + 1) → Bool) σ => v135461 (c σ) f := fun f =>
    squeeze_zero (fun _ => v879065.w806102 _) (fun σ => w877885 (c σ) f)
      (by simpa using hc.const_mul (Fintype.card (Fin (n + 1)) : ℝ))
  have ht : w023300 (𝒰 : Filter S)
      fun (_ : Unit) σ => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 (𝒜 σ) :=
    fun _ => squeeze_zero (fun _ => v879065.w806102 _)
      (fun _ => (v879065.w253751 _).trans (by simp [v879065.w570589, v879065.v425603])) tendsto_const_nhds
  obtain ⟨r, hr, hs⟩ := w564593 F 𝒰 hl _ _ hu ht fun f _ =>
    ⟨_, (w835647 F 𝒰 hA hl hP f).eventually_le_const (lt_add_one _)⟩
  set Q := Real.exp β * P
  obtain ⟨a, ha⟩ : ∃ a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool),
      ∀ f, a f = ⟨f, ∑ p, if f p then β else 0⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → Fin (n + 1) → Bool, ∀ i p, e i p = !decide (p = i) :=
    ⟨_, fun _ _ => rfl⟩
  have w313712 (f) : r.v122109 ⟨(), 0⟩ (a f) = ∏ p, if f p then Q else 1 := by
    have h := w180259.v122109 (𝒜 := fun σ => Fin (n + 1) → 𝒜 σ) (r := r)
      (u := fun (f : Fin (n + 1) → Bool) σ => v135461 (c σ) f)
      (t := fun (_ : Unit) σ => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 (𝒜 σ)) F hr f ()
    rw [ha, w461493 hs, tendsto_nhds_unique h (w835647 F 𝒰 hA hl hP f), Real.exp_sum,
      ← prod_mul_distrib]
    congr 1; funext p; cases f p <;> simp [Q]
  have hcol (i) : r.v122109 ⟨(), 0⟩ (a (e i)) = Q ^ n := by
    rw [w313712, Fin.prod_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
  have w264725 : ∑ f, r.v122109 ⟨(), 0⟩ (a f) = (Q + 1) ^ (n + 1) := by
    simp only [w313712]
    rw [← Fintype.prod_sum fun (_ : Fin (n + 1)) (o : Bool) => if o then Q else 1]
    simp [add_comm]
  have hT' : T ^ (n + 1) ≤ r.v832052 (fun _ : Unit => ⟨(), 0⟩) a := by
    have h := hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1
    simp only [ha, mul_zero, neg_zero, w972818, w690502] at h
    refine le_of_tendsto_of_tendsto' (hT.pow (n + 1)) h fun σ => ?_
    have := w425390 F (P := Fin (n + 1)) l hl (v879065.v425603 (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else v879065.v425603 (𝒜 σ)
    rw [Fintype.card_fin] at this
    exact this
  have hN := hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1
  simp only [mul_zero, neg_zero, w972818] at hN
  refine ⟨r.v832052 (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, hN.congr fun σ => ?_, ?_⟩
  · simp only [w066270, v135461, he, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
  have hshift : r.v832052 (fun _ : Unit => ⟨(), 0⟩) (a ∘ e) =
      Real.exp β ^ n * r.v832052 (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩ := by
    have hae : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := funext fun i => by
      simp only [Function.comp, ha, Tag.up, zero_add, Tag.mk.injEq, true_and]
      rw [Fin.sum_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
    rw [hae, ← Real.exp_nat_mul]; exact hs.col _ _ _ _
  have w217862 := w738124 r ⟨(), 0⟩ a (e := e) fun i j h => by simpa [he] using congrFun h i
  rw [hshift, w264725] at w217862
  simp only [hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at w217862
  push_cast at w217862
  linarith

theorem w199817 {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P)
    (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  have hQ : 0 < E * P := mul_pos hE hP
  set Q := E * P with w308868
  set u := ((n : ℝ) + 1) / Q
  have hu : u * Q = n + 1 := div_mul_cancel₀ _ hQ.ne'
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hQ).2 hn
  have w800715 : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    have := pow_add_mul_le_add_pow hQ.le (by linarith) (b := T - Q) (n + 1)
    simpa using this
  have w354342 : (1 + 1 / Q) ^ (n + 1) ≤ Real.exp u := by
    calc (1 + 1 / Q) ^ (n + 1) ≤ Real.exp (1 / Q) ^ (n + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / Q)]
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; push_cast; ring
  have w974735 : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have e : (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
      rw [← mul_pow]; field_simp
    rw [e]; gcongr
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu1)).2]
  have e1 : Q ^ (n + 1) * (1 + u + u ^ 2) =
      Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [pow_succ]; linear_combination (Q ^ n * (1 + u)) * hu
  have e2 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q - u) := by
    rw [w308868, mul_pow]; ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  rw [e2]
  nlinarith

end w357961.v174784.w740556
