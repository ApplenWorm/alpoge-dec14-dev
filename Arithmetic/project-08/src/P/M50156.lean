module

public import P.M54139

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
open Flat (w844658)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem w930260.w482417 (a : w930260) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.w488279 fun x => if ∑ v, g v (x v) = e then a.T x else 0).w943908 a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun w573381 => hx v (ite_eq_right w573381)
    exact le_rfl

theorem w360647 (hs : 0 ≤ s) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : w844658 (v796793 s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : v297605) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := w013001 (v796793 s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := w451163 (Sum.elim (fun _ : t.L => (!₂[0, s] : v297605)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : v297605) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [w646768, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem v879065.w228656 {a : ι → v879065 A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(w683382 a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → v879065 A) (a : ι → v879065 A)

theorem w549878 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (w482381 s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (w482381 s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := v879065.w503394 (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (v879065.w683382 a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (v879065.w503394 (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem w936301 (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (w482381 s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (w482381 s b a fun _ _ => 1).T z = T z) :
    w482381 s b a m' = (w482381 s b a m).w488279 T :=
  congrArg (w482381 s b a m).w488279 (funext fun z => (w549878 b a s m' z).trans (h z))

theorem w989193 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (w482381 s b a m).v764731 z =
    (v879065.w683382 b).v764731 (fun l => z (.inl l)) + (v879065.w683382 a).v764731 (fun l => z (.inr l)) - s * Real.log (Fintype.card A) :=
  (w930260.w240276 ..).trans ((congrArg (· + _) (w008458 ..)).trans (sub_eq_add_neg ..).symm)

theorem w969795 : (w482381 s b a 0).ex F G = 0 :=
  w930260.w045268 F G (funext fun z => (w549878 b a s 0 z).trans (zero_mul _))

theorem w506823 (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (w482381 s b a (∑ j, m j)).ex F G ≤ ∑ j, (w482381 s b a (m j)).ex F G := by
  have hV : w844658 (w482381 s b a 0).y ≤ G :=
    (w360647 hs _ _ (fun _ _ => 0) hR (v879065.w228656 hR hb) (v879065.w228656 hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (w930260.ex F G) (w936301 b a s 0 _ _ fun z => ?_)))
    (w930260.w375358 F (w482381 s b a 0) (fun j => (w482381 s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => w549878 b a s (m j) z)

theorem w972378 [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (w482381 s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (w482381 s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (w482381 s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (w482381 s b a m).V := {.inl none, .inr none}
  have hc : (w482381 s b a m).w602114 S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((w549878 b a s m z).symm.trans_ne hz))
    have w573381 : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v w573381 => by
      rcases mem_insert.1 w573381 with rfl | w573381
      · rfl
      · obtain rfl := mem_singleton.1 w573381
        exact e.symm
    exact fun u hu v hv' => (w573381 u hu).trans (w573381 v hv').symm
  have hV : s ≤ w844658 fun v : S => (w482381 s b a m).y v := by
    have h₁ := w451163 ![(0 : v297605) + !₂[0, s], 0] (fun v : S => (w482381 s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [w646768] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (w930260.ex F s) ?_))
    (w930260.w827031 F (w482381 s b a m) S c hc (mem_insert_self ..) hs hV)
  refine w936301 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (w549878 b a s m z).symm (zero_mul _))

theorem w841261 (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (w482381 s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (w482381 s b a m).ex F G := by
  let g : ∀ v, (w482381 s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (w482381 s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (w930260.ex F G) ?_)) ((w930260.w482417 (w482381 s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((w549878 b a s m z).symm.trans_ne hz))).trans (hg z).ge).w222813 F hG)
  refine w936301 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (w549878 b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem v879065.w436802 (c : ℝ) (z) : (w683382 fun i => (a i).up c).v764731 z = (w683382 a).v764731 z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (w683382 fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (w683382 a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem w290683 (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (w482381 s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (w482381 s b a m).ex F G := by
  refine Eq.trans (w930260.w305562 F G ((w482381 s b a m).up (c + c'))
    (w482381 s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (w482381 s b a m).w579066 fun z => ?_) (w930260.w079485 F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (w989193 (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (v879065.w436802 b c _) (v879065.w436802 a c' _)).trans
      ((w930260.w240276 ..).trans (congrArg (· + (c + c')) (w989193 b a s m z))).symm)

theorem w157797 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (w482381 s b a m).w671985 (w482381 s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine w930260.w671985.up (w930260.w671985.trans ?_ (w986831 (v879065.w105216 b f) (v879065.w105216 a e) _).w373349) _
  rw [w634353 s _ _ _ _ fun g => ?_]
  · exact w930260.w671985.v419109 _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem w093199 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (w482381 s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (w482381 s b a m).ex F G := by
  refine w930260.w380113 F G ?_ (w157797 b a m e f)
  simpa [Function.comp_assoc] using w157797 (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem w443224 (a' : ι' → v879065 A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').w671985 (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (w482381 s b a' (m * q)).ex F G ≤
      (w482381 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [w482381, w482381, w930260.w079485, w930260.w079485, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (w450555 F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (v796793 s (v879065.w683382 b) (v879065.w683382 a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem w821892 (b' : κ' → v879065 A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').w671985 (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (w482381 s b' a (p * m)).ex F G ≤
      (w482381 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [w482381, w482381, w930260.w079485, w930260.w079485, mul_assoc, w821707, w821707 F G s (v879065.w683382 b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (w450555 F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (v796793 (-s) (v879065.w683382 a) (v879065.w683382 b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem w530750 (k : κ) (i : ι) (c : ℚ) : w482381 s b a (Matrix.single k i c) =
    (v796793 s ((v879065.w683382 b).v663963 (Prod.mk k)) ((v879065.w683382 a).v663963 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (w930260.up · _) (w634353 s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem w517855 (k : κ) (i : ι) (c : ℚ) : (w482381 s b a (Matrix.single k i c)).w671985 (v908891 s (b k) (a i)) :=
  w530750 b a k i c ▸ ((w039487 ..).trans
    (w986831 (v879065.w058669 b k) (v879065.w058669 a i) _).w373349).up _

open Classical in
theorem w496478 (k : κ) (i : ι) : (v908891 s (b k) (a i)).w671985 (w482381 s b a (Matrix.single k i 1)) := by
  rw [w530750]
  simp only [one_mul]
  exact (w986831 (v879065.w612460 b k) (v879065.w612460 a i) _).w373349.up _

theorem w974714 (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (w482381 s b a m).ex F G ≤ ∑ k, ∑ i, (v908891 s (b k) (a i)).ex F G := by
  classical
  have h := w506823 F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (w517855 b a k i (m k i)).w222813 F h0

theorem w978868 (t u : v879065 A) (c c' : ℝ) :
    (v908891 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (v908891 s t u).ex F G := by
  rw [v908891, v908891, w376915, w930260.w079485, w930260.w079485, w930260.w079485, mul_left_comm]

end w357961.v174784
