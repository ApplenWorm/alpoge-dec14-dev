import P.M45559
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.B.w474055
open MvPolynomial IntermediateField Module w955610 E291425 w901613 w985791.w524132 w439130.V.w618655 Height NumberField Sum w439130 w439130.V w439130.w906888 w439130.w906888.w487073
open Fintype (card)
noncomputable section

variable {σ α β ι K F : Type} [Field K] [Field F]
abbrev w260135 (σ : Type) := MvPolynomial σ ℤ × MvPolynomial σ ℤ
def w827376 (x : σ → K) (p : w260135 σ) : K := aeval x p.1 * (aeval x p.2)⁻¹
def v341924 (x : σ → K) (l : σ) (p : w260135 σ) : K := aeval x (pderiv l p.1) * (aeval x p.1)⁻¹ - aeval x (pderiv l p.2) * (aeval x p.2)⁻¹
def lam (x : σ ⊕ ι → K) (I : σ → w260135 (σ ⊕ ι)) : Matrix σ σ K := .of fun s t => v341924 x (inl s) (I t)
def w196953 (l : σ) (p : w260135 σ) : Prop := pderiv l p.1 = 0 ∧ pderiv l p.2 = 0
theorem w196953.v341924 {l : σ} {p} (h : w196953 l p) (x : σ → K) : v341924 x l p = 0 := by simp [w474055.v341924, h.1, h.2]
theorem v187697 (e : α → σ) (P : MvPolynomial α ℤ) {l} (h : ∀ o, e o ≠ l) : pderiv l (rename e P) = 0 := by
  classical exact pderiv_eq_zero_of_notMem_vars fun m => let ⟨o, _, k⟩ := mem_vars_rename _ _ m; h o k
theorem v929462 (O : ValuationSubring K) (x : σ → K) (l : σ) (h0 : x l ≠ 0) (h1 : 1 + x l ≠ 0) : ∃ p : w260135 σ, (v992012 2 p.1 ∧ v992012 2 p.2) ∧
    (aeval x p.1 ≠ 0 ∧ aeval x p.2 ≠ 0) ∧ (∀ l', l ≠ l' → w196953 l' p) ∧ O.valuation (w827376 x p) = 1 ∧ 1 ≤ O.valuation (v341924 x l p) * w874281 O ![1, x l] ^ 2 := by
  obtain ⟨k, a, b⟩ := w896479 O h0 (m := w874281 O ![1, x l]) ((map_one O.valuation).ge.trans
    (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 0))) (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 1))
  have c := w236634 (w034423 l) one_le_two
  have d := w107786 w747348 (w034423 l)
  have e : 1 + (x l)⁻¹ = (1 + x l) * (x l)⁻¹ := by field_simp; ring
  fin_cases k
  · exact ⟨(X l, 1), ⟨c, w747348⟩, by simpa using h0, fun _ n => ⟨pderiv_X_of_ne n, by simp⟩, by simpa [w827376] using a, by simpa [v341924] using b⟩
  · exact ⟨(1 + X l, 1), ⟨d, w747348⟩, by simpa using h1, fun _ n => ⟨by simp [pderiv_X_of_ne n], by simp⟩, by simpa [w827376] using a, by simpa [v341924] using b⟩
  refine ⟨(1 + X l, X l), ⟨d, c⟩, by simpa using ⟨h1, h0⟩, fun _ n => ⟨by simp [pderiv_X_of_ne n], pderiv_X_of_ne n⟩,
    (congrArg _ (by simp [w827376, e])).trans a, b.trans_eq (congrArg (O.valuation · * _) ?_)⟩
  simp only [v341924, map_add, map_one, aeval_X, Derivation.map_one_eq_zero, pderiv_X_self, zero_add]
  show -(x l)⁻¹ ^ 2 / (1 + (x l)⁻¹) = _
  rw [e]; field_simp; ring
theorem w628129 {R : Type} [CommRing R] [Algebra R K] [Fintype σ] [DecidableEq σ] (D : Derivation R K K) {x : σ → K} {l : σ}
    (h : ∀ l', D (x l') = if l = l' then 1 else 0) {p : w260135 σ} (a : aeval x p.1 ≠ 0) (b : aeval x p.2 ≠ 0) : D (w827376 x p) / w827376 x p = v341924 x l p := by
  have c : ∀ P : MvPolynomial σ ℤ, D (aeval x P) = aeval x (pderiv l P) := fun P => by simp [w983438.v113546, h]
  rw [w827376, v341924, D.leibniz, D.leibniz_inv, c, c, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp; ring
variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
theorem w881442 (A : Matrix (α ⊕ β) (α ⊕ β) K) (P : Matrix α α K) (Q : Matrix β β K) (h : ∀ q t, A (inr q) (inl t) = 0)
    (h₁ : ∀ s t, A (inl s) (inl t) = P s t) (h₂ : ∀ s t, A (inr s) (inr t) = Q s t) : A.det = P.det * Q.det := by
  rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₂₁ = 0 from Matrix.ext h, Matrix.det_fromBlocks_zero₂₁,
    show A.toBlocks₁₁ = P from Matrix.ext h₁, show A.toBlocks₂₂ = Q from Matrix.ext h₂]
variable [NumberField F]
theorem w668957 (B : ℕ) : v088870 B F ≤ (B * B.factorial * 3 : ℕ) * (finrank ℚ F + w360195 F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have w702372 : 0 ≤ w360195 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
  have h2 : w836812 F ≤ w360195 F := div_le_self w702372 d1
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.trans (by norm_num : (_ : ℝ) < 3)).le (mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans f1))
  rw [v088870, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast; nlinarith
theorem spec {E : ℕ → ℕ} (w814766 : v819083.w842224 E) {G : ℕ} (x : (α ⊕ β) ⊕ ι → F) {κ B : Type} [Fintype κ] (p : κ → w260135 ((α ⊕ β) ⊕ ι))
    (c : card ((α ⊕ β) ⊕ ι) + card κ ≤ G) (r : ∀ i, ∃ ρ : MvPolynomial (Option α) ℤ, v992012 G ρ ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) ρ = 0 ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) (pderiv none ρ) ≠ 0)
    (b : ∀ k, v992012 G (p k).1 ∧ v992012 G (p k).2) (z : ∀ k, aeval x (p k).1 ≠ 0 ∧ aeval x (p k).2 ≠ 0) (ne : ¬ w536890 (E G) (x ∘ inl))
    (I : B → α ⊕ β → κ) (st : ∀ γ t l, inl (inl t) ≠ l → w196953 l (p (I γ (inl t)))) (nz : ∀ γ, (lam x (p ∘ I γ)).det ≠ 0) (a a') :
    w473002 (fun v => Real.log (w225675 v)) (fun γ => (lam x (p ∘ I γ)).det) (fun γ s => w827376 x (p (I γ s))) a a' ≤
      (1 / (G + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * v088870 (E G) F := by
  choose Q q0 w087246 w105579 using r
  let e : ι → Option α → (α ⊕ β) ⊕ ι := fun i o => o.elim (inr i) (inl ∘ inl)
  have w140793 : ∀ i, Function.Injective (e i) := by
    rintro i (_ | a) (_ | b) h
    exacts [rfl, absurd h inr_ne_inl, absurd h inl_ne_inr, congrArg some (inl_injective (inl_injective h))]
  have w221971 : ∀ i, x ∘ e i = fun o => o.elim (x (inr i)) fun t => x (inl (inl t)) := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, w575353, r1, r2, w080042, w773159⟩ : ∃ ρ : ι → MvPolynomial ((α ⊕ β) ⊕ ι) ℤ, (∀ i, v992012 G (ρ i)) ∧ (∀ i, aeval x (ρ i) = 0) ∧
      (∀ i, aeval x (pderiv (inr i) (ρ i)) ≠ 0) ∧ (∀ i j, j ≠ i → pderiv (inr j) (ρ i) = 0) ∧ ∀ i q, pderiv (inl (inr q)) (ρ i) = 0 :=
    ⟨fun i => rename (e i) (Q i), fun i => w925887 (q0 i) _, fun i => by rw [aeval_rename, w221971, w087246], fun i => by
      rw [show pderiv (inr i) (rename (e i) (Q i)) = _ from pderiv_rename (w140793 i) none _, aeval_rename, w221971]
      exact w105579 i, fun i j h => v187697 _ _ (by rintro (_ | o) <;> simp [e, h.symm]), fun i q => v187697 _ _ (by rintro (_ | o) <;> simp [e])⟩
  let v : α ⊕ β → (α ⊕ β) ⊕ ι → F := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun i =>
    -aeval x (pderiv (inl s) (ρ i)) / aeval x (pderiv (inr i) (ρ i))
  let v' : α ⊕ β → κ → F := fun s k => (aeval x (p k).2)⁻¹ * ∑ l, v s l * (aeval x (pderiv l (p k).1) - aeval x (pderiv l (p k).2) * w827376 x (p k))
  have en : ∀ s k, (∀ j, v s (inr j) = 0 ∨ w196953 (inr j) (p k)) → v' s k / w827376 x (p k) = v341924 x (inl s) (p k) := fun s k h => by
    have := (z k).1; have := (z k).2
    simp only [v']
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := .univ (α := ι)) fun j _ => (h j).elim (fun e => by rw [e, zero_mul]) fun e => by simp [e.1, e.2]]
    simp only [v, elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, w827376, v341924]
    field_simp; ring
  have e1 := fun γ s t => en s (I γ (inl t)) fun j => .inr (st γ t _ inl_ne_inr)
  have w513829 : ∀ γ, w015344 (fun k => w827376 x (p k)) v' (I γ) = (lam x (p ∘ I γ)).det := fun γ => by
    have := fun q t => (st γ t (inl (inr q)) (by simp)).v341924 x
    rw [w881442 (lam x (p ∘ I γ)) (.of fun s t => v341924 x (inl (inl s)) (p (I γ (inl t)))) (.of fun s t => v341924 x (inl (inr s)) (p (I γ (inr t)))) this
      (fun _ _ => rfl) fun _ _ => rfl]
    exact w881442 _ _ _ (fun q t => (e1 γ (inr q) t).trans (this q t)) (fun s t => e1 γ (inl s) t) fun q q' =>
      en (inr q) (I γ (inr q')) fun j => .inl (by simp [v, w773159])
  rw [← _root_.funext w513829]
  exact (w814766 G _ ι κ ρ _ _ c (fun i => w236634 (w575353 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) b F x v _ v' ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal fun i => aeval x (pderiv (inr i) (ρ i)) from
        Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, w080042 i j, Ne.symm], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ h => by rw [w080042 i j h, map_zero, mul_zero]]
      simp [v, div_mul_cancel₀ _ (r2 i)]⟩ (fun k => ⟨(z k).2, (mul_comm _ _).trans (inv_mul_cancel_right₀ (z k).2 _)⟩)
    fun s k => mul_inv_cancel_left₀ (z k).2 _).resolve_left ne (fun w => I (a w)) (fun w => I (a' w)) (fun _ => w513829 _ ▸ nz _) fun _ => w513829 _ ▸ nz _

theorem w779527 (g : ℕ) : ∃ E : ℕ → ℕ, E (T 12 g) ≤ T 30 g ∧ v819083.w842224 E := by
  refine ⟨_, ?_, v687809⟩
  refine w560616 14 12 ?_
  generalize T 12 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.v570375 (j := 0) le_rfl).add Le.v952775).pow Le.v952775).add Le.v952775).pow Le.v952775
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.v952775 Le.v952775
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.v952775 (Le.pow Le.v952775 (Le.pow Le.v952775 c))).add Le.v952775
attribute [local irreducible] T in
set_option maxHeartbeats 800000 in
theorem pow (w051283 : w587167) (cd : w660822) (w504903 : w191830) (ms : w620646) : w896348 := by
  intro F ι _ _ _ n ν k g r c S y M κ H w835748 w510753 w571971 H0 w272249 ne hH D U hD hU g₀ a f h h' w586492 q0 ta w589363 loc
  classical
  obtain ⟨-, t2, w823203, w748634⟩ := w504903 M.L F _ (Sum.elim M.ξ M.η) M.z
  let e : (S ⊕ Fin n × Fin ν) ⊕ ι → ι ⊕ Fin n × Fin ν := Sum.elim (Sum.map (↑) id) inl
  have cs : card ((S ⊕ Fin n × Fin ν) ⊕ ι) ≤ g := by have := M.w002935.2.1; simp only [Fintype.card_sum] at this ⊢; omega
  have cS : card (S ⊕ Fin n × Fin ν) ≤ g := le_trans (by rw [Fintype.card_sum (β := ι)]; omega) cs
  have g2 : g + 2 + g ≤ T 1 g := le_trans (by nlinarith) (w955569 g)
  have w002667 : g + 2 + (g + 2) ≤ T 7 g := w560616 1 1 ((Le.v570375 (by omega)).add (Le.v570375 (by omega)))
  have mem : ∀ {x}, w913216 (T 7 g) (Sum.elim M.ξ M.η) x → x ∈ M.z.A := fun h => M.w946645 _ (w329544 h (w459084 (by omega) le_rfl))
  have w247127 : ∀ l, w913216 1 (Sum.elim M.ξ M.η) (Sum.elim M.ξ M.η l) := fun l => by simpa using w516608 (w034423 l) id
  have w169351 : ∀ l, w467740 M.z (Sum.elim M.ξ M.η l) (Sum.elim c y l) := fun l => by
    have := v657442 (mem (w329544 (w247127 l) (by omega)))
    rcases l with i | q
    exacts [this.imp fun _ h => ⟨h.1, h.2.trans (M.val.1 i)⟩, this.imp fun _ h => ⟨h.1, h.2.trans (M.val.2 q)⟩]
  obtain ⟨X, hX⟩ : ∃ X, X = Sum.elim M.ξ M.η ∘ e := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim c y ∘ e := ⟨_, rfl⟩
  have w686601 := w467740.ev (ξ := X) (t := x) (z := M.z) fun l => by rw [hX, hx]; exact w169351 (e l)
  have w778853 : ∀ t, X (inl (inl t)) = M.ξ t := fun _ => congrFun hX _
  have w388578 : ∀ {G P}, v992012 G P → w913216 G (Sum.elim M.ξ M.η) (aeval X P) := fun b => by rw [hX]; exact w516608 b e
  obtain ⟨_, w729349⟩ := w635614 (S := {p : w260135 ((S ⊕ Fin n × Fin ν) ⊕ ι) | (v992012 (g + 2) p.1 ∧ v992012 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0})
    ((Set.encard_le_encard fun p h => h.1).trans (w140197 cd))
  generalize hQ : {p : w260135 ((S ⊕ Fin n × Fin ν) ⊕ ι) | (v992012 (g + 2) p.1 ∧ v992012 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0} = Q at *
  have mQ := fun p : Q => hQ.ge p.2
  have w136914 := fun {P} (b : v992012 (g + 2) P) n => (w686601 P).v308409 n (mem (w389306 (w329544 (w388578 b) (by omega))))
  let B := {I : S ⊕ Fin n × Fin ν → Q // (∀ t l, inl (inl t) ≠ l → w196953 l (I (inl t)).1) ∧ (lam X ((↑) ∘ I)).det ≠ 0}
  have w868977 : ∀ I : B, w913216 (T 7 g) (Sum.elim M.ξ M.η) (lam X ((↑) ∘ I.1)).det := fun I => w329544 (w960483 (g := 13 * (g + 1)) fun s t => by
      obtain ⟨⟨p, q⟩, -⟩ := mQ (I.1 t)
      rw [lam, Matrix.of_apply, v341924, sub_eq_add_neg]
      exact w329544 (w873618 (w307261 (w388578 (w071757 p _)) (w389306 (w388578 p))) (w961099 (w307261 (w388578 (w071757 q _)) (w389306 (w388578 q))))) (by omega))
    (w560616 5 0 ((Le.v570375 (w718892 0 cS)).v576702.mul ((((Le.v570375 (w718892 0 cS)).mul (Le.mul Le.v952775 ((Le.v570375 (j := 0) (w433651 0 g)).add Le.v952775))).add Le.v952775))))
  have sj : ∀ I : B, w467740 M.z (lam X ((↑) ∘ I.1)).det (lam x ((↑) ∘ I.1)).det := fun I => w467740.det fun s t =>
    ((w686601 _).mul (w136914 (mQ _).1.1 (mQ _).2.1).2).v121055 ((w686601 _).mul (w136914 (mQ _).1.2 (mQ _).2.2).2)
  have w456038 : T 8 (g + 2 + card ((S ⊕ Fin n × Fin ν) ⊕ ι)) ≤ T 10 g := v594492 (le_trans (by omega) g2)
  obtain ⟨E, hE, w814766⟩ := w779527 g
  have fs := spec w814766 (G := T 12 g) x ((↑) : Q → _) (w560616 2 10 ((Le.v570375 (w718892 10 cs)).add (((Le.v570375 w456038).mul (Le.v570375 w456038)).v558824 w729349)))
    (fun i => (w051283 F S (fun t => c t) (c i) k (fun ⟨P, p0, p1, p2⟩ => ne ⟨rename inl P, (map_ne_zero_iff _ (rename_injective _ inl_injective)).2 p0,
      w236634 (w925887 p1 _) (w718892 30 w835748), by rwa [aeval_rename]⟩) ((M.alg i).imp fun P p => ⟨p.1, p.2.1, w467740.v665726 (z := M.z) (by
        rw [← p.2.2]; refine w467740.ev ?_ P; rintro (_ | t); exacts [w169351 (inl i), w169351 (inl t)])⟩)).imp fun _ h => ⟨w236634 h.1 (w560616 3 0
          ((Le.pow Le.v952775 (Le.v570375 (w718892 0 w835748))).mul (Le.v570375 (w718892 0 w835748)))), by rw [hx]; exact h.2⟩)
    (fun p => ⟨w236634 (mQ p).1.1 (w161764 (le_trans (by omega) g2)), w236634 (mQ p).1.2 (w161764 (le_trans (by omega) g2))⟩)
    (fun p => ⟨(w136914 (mQ p).1.1 (mQ p).2.1).1, (w136914 (mQ p).1.2 (mQ p).2.2).1⟩) (fun ⟨P, p0, p1, p2⟩ => ne ⟨P, p0, w236634 p1 hE, by
      rw [← p2, hx]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))⟩) (B := B) (↑) (fun I => I.2.1) fun I => ((sj I).v308409 I.2.2 (mem (w389306 (w868977 I)))).1
  choose h₁ f1 f2 using w589363
  obtain ⟨ι₁, _, a', a1, a2, a3, w560602⟩ := w823203 _ _ _ n ta
  obtain ⟨ι₂, _, b', w747348, -, w462446, w810668⟩ := t2 _ _ _ _ _ _ (w748634 _ _ _ _ f2) (w823203 _ _ _ (2 * r) (w748634 S 1 (fun t O => w874281 O ![1, M.ξ t]) (fun t => w168457 ![1, c t]) fun t => by
    have v : (fun i => M.z.val (![1, M.ξ t] i)) = ![1, c t] := _root_.funext (Fin.forall_fin_two.2 ⟨w467740.val ⟨1, rfl, map_one _⟩, M.val.1 t⟩)
    exact ⟨_, inferInstance, ![1, M.ξ t], Fin.forall_fin_two.2 ⟨⟨w087246, one_mem _⟩, w247127 (inl t), mem (w329544 (w247127 (inl t)) (by omega))⟩,
      v.trans_ne fun z => one_ne_zero (congrFun z 0), fun _ => rfl, congrArg w168457 v⟩))
  have w301920 : card S ≤ card ι := (Fintype.card_coe S).trans_le S.card_le_univ
  have w892391 : card (Fin n) * g + 2 * r * (card S * 1) ≤ T 7 g := w560616 3 0 (((Le.v570375 (w718892 0 ((Fintype.card_fin n).trans_le w571971))).mul (Le.v570375 (w433651 0 g))).add
    ((Le.mul Le.v952775 (Le.v570375 (j := 0) (w718892 0 w510753))).mul (Le.v570375 (w718892 0 (by rw [Fintype.card_sum] at cS; omega)))))
  have w533896 : n * g ≤ T 7 g := le_trans (by rw [Fintype.card_fin]; omega) w892391
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have m := ms M.L F _ _ ι₁ ι₂ B _ (T 7 g) r _ _ M.z a' b' (g₀ ^ n) (fun I => (lam X ((↑) ∘ I.1)).det) (fun I s => w827376 X (I.1 s))
    (finrank ℚ F * (H + v088870 (E (T 12 g)) F))
    ⟨M.w002935.1, w718892 7 (M.w002935.2.1.trans w835748), fun l => (M.w002935.2.2 l).imp fun _ h => ⟨h.1, w236634 h.2.1 (w718892 7 w835748), h.2.2⟩⟩ (w718892 7 w510753)
    (fun _ h => M.w946645 _ (w329544 h (v594492 le_rfl))) (fun z => a2 (_root_.funext fun i => (congrArg M.z.val (congrFun z i)).trans (v657442 M.z.A.zero_mem).v665726)) (pow_ne_zero _ w586492) (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [w329544 (w446065 q0 n) w533896, w329544 (a1 i).1 w533896, w329544 (w747348 i).1 w892391])
    (fun I => ⟨I.2.2, w868977 I, fun s => ⟨mul_ne_zero (mQ _).2.1 (inv_ne_zero (mQ _).2.2), w329544 (w307261 (w388578 (mQ _).1.1) (w389306 (w388578 (mQ _).1.2))) w002667⟩⟩)
    (fun O o => ?_) fun α β => ?_
  · have w702372 : 0 ≤ w360195 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have l1 : ((r * (E (T 12 g) * (E (T 12 g)).factorial * 3) + T 50 (T 7 g) : ℕ) : ℝ) ≤ (T 70 g : ℕ) := Nat.cast_le.2 (w560616 6 58
      (((Le.v570375 (w718892 58 w510753)).mul ((((Le.v570375 (w161764 hE)).mul (Le.v570375 (j := 0) (w161764 hE)).v576702).mul Le.v952775))).add (Le.v570375 (v594492 le_rfl))))
    have w079641 := mul_le_mul_of_nonneg_left (w668957 (F := F) (E (T 12 g))) (Nat.cast_nonneg r)
    have w166225 := Finset.sum_le_card_nsmul .univ _ _ fun i _ => f1 i
    have w285968 := (Finset.sum_le_card_nsmul .univ (fun t : S => w168457 ![1, c t]) _ fun t _ => hH (inl t)).trans
      (nsmul_le_nsmul_left H0 (w301920.trans (Nat.le_self_pow two_ne_zero _)))
    have w924829 := mul_le_mul_of_nonneg_left w285968 (Nat.cast_nonneg r)
    have w568345 := mul_le_mul_of_nonneg_right l1 (add_nonneg (zero_le_one.trans d1) w702372)
    have w180261 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (T 50 (T 7 g))) (le_add_of_le_of_nonneg d1 w702372)
    rw [(div_eq_iff (by linarith)).1 w560602, (div_eq_iff (by linarith)).1 w810668, mul_left_comm, mul_comm, mul_comm _ (finrank ℚ F : ℝ), ← mul_add,
      ← mul_add] at m
    replace m := le_of_mul_le_mul_left m (by linarith)
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul r, Nat.cast_mul 2, Nat.cast_ofNat] at w166225 w924829 w568345 m
    linarith
  · choose u u1 w780697 w991243 using loc O o
    choose p q p1 p2 w042049 w182631 using fun i b => (hU i (u i) (u1 i)).2 b
    choose w c1 c2 w915672 w905775 w383179 using fun t : S => v929462 O X (inl (inl t)) ((w778853 t).trans_ne (M.w002935.1.ne_zero (inl t))) fun z =>
      M.w002935.1.transcendental (inl t) (show IsAlgebraic ℚ (M.ξ t) by rw [← w778853, eq_neg_of_add_eq_zero_right z]; exact isAlgebraic_one.neg)
    let ε : Fin n → ι ⊕ Fin ν → (S ⊕ Fin n × Fin ν) ⊕ ι := fun i => Sum.elim inr fun b => inl (inr (i, b))
    have w936624 : ∀ i P, aeval X (rename (ε i) P : MvPolynomial _ ℤ) = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun i P => by
      rw [aeval_rename, hX]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))
    have w682313 := fun i b => (w182631 i b).symm.trans_ne (mul_ne_zero (w042049 i b) (O.valuation.ne_zero_iff.1 ((w780697 i b).trans_ne one_ne_zero)))
    have w734003 := fun i b => (mul_inv_eq_iff_eq_mul₀ (w042049 i b)).2 ((w182631 i b).symm.trans (mul_comm _ _))
    let I : S ⊕ Fin n × Fin ν → Q := Sum.elim (fun t => ⟨w t, hQ.le ⟨⟨w236634 (c1 t).1 le_add_self, w236634 (c1 t).2 le_add_self⟩, c2 t⟩⟩) fun s =>
      ⟨(rename (ε s.1) (p s.1 s.2), rename (ε s.1) (q s.1 s.2)), hQ.le ⟨⟨w236634 (w925887 (p1 _ _) _) le_self_add, w236634 (w925887 (p2 _ _) _) le_self_add⟩,
        (w936624 _ _).trans_ne (w682313 _ _), (w936624 _ _).trans_ne (w042049 _ _)⟩⟩
    have dt : (lam X ((↑) ∘ I)).det = (∏ t, v341924 X (inl (inl t)) (w t)) * ∏ i, (w527511 (D i) (u i)).1 := by
      have e0 : ∀ i, (w527511 (D i) (u i)).1 = (Matrix.of fun b b' => (D i b (u i b') / u i b').1).det := fun i =>
        (adjoin κ (Set.range fun b => M.η (i, b))).val.toRingHom.map_det (Matrix.of fun b b' => D i b (u i b') / u i b')
      rw [← Matrix.det_diagonal (n := S), Finset.prod_congr rfl fun i _ => e0 i,
        ← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine w881442 _ _ _ (fun q t => (w915672 t (inl (inr q)) (by simp)).v341924 X) (fun s t => ?_) fun ⟨i, b⟩ ⟨i', b'⟩ => ?_
      · obtain rfl | z := eq_or_ne s t
        · rw [Matrix.diagonal_apply_eq]; rfl
        rw [Matrix.diagonal_apply_ne _ z]
        exact (w915672 t (inl (inl s)) fun k => z (inl_injective (inl_injective k)).symm).v341924 X
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      change v341924 X (inl (inr (i, b))) (rename (ε i') (p i' b'), rename (ε i') (q i' b')) = _
      obtain rfl | z := eq_or_ne i i'
      · let W : ι ⊕ Fin ν → adjoin κ (Set.range fun b => M.η (i, b)) := Sum.elim (fun l => algebraMap κ _ ⟨_, w272249 l⟩) fun b => ⟨_, subset_adjoin _ _ ⟨b, rfl⟩⟩
        have w638097 : ∀ P : MvPolynomial _ ℤ, (aeval W P).1 = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun P =>
          (w983438.w124476 (adjoin κ _).val.toRingHom W P).trans (congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl)))
        have := congrArg Subtype.val (w628129 (D i b) (x := W) (l := inr b) (by
          rintro (l | l); exacts [(D i b).map_algebraMap _, (hD i b l).trans (by simp)]) (p := (p i b', q i b'))
          (fun z => w682313 i b' ((w638097 _).symm.trans (congrArg Subtype.val z))) fun z => w042049 i b' ((w638097 _).symm.trans (congrArg Subtype.val z)))
        rw [show w827376 W _ = u i b' from Subtype.ext ((congrArg₂ (· * ·⁻¹) (w638097 _) (w638097 _)).trans (w734003 i b'))] at this
        rw [Matrix.blockDiagonal_apply_eq, Matrix.of_apply, this]
        have j : Function.Injective (ε i) := by
          rintro (_ | _) (_ | _) h
          exacts [congrArg inl (inr_injective h), absurd h inr_ne_inl, absurd h inl_ne_inr,
            congrArg inr (congrArg Prod.snd (inr_injective (inl_injective h)))]
        change v341924 X (ε i (inr b)) _ = _
        simp only [v341924, pderiv_rename j, w936624, ← w638097]; rfl
      have o : ∀ s, ε i' s ≠ inl (inr (i, b)) := by
        rintro (_ | _) k
        exacts [inr_ne_inl k, z (congrArg Prod.fst (inr_injective (inl_injective k))).symm]
      rw [Matrix.blockDiagonal_apply_ne _ _ _ z, v341924, v187697 (ε i') (p i' b') o, v187697 (ε i') (q i' b') o, map_zero, zero_mul, zero_mul, sub_zero]
    refine ⟨⟨I, w915672, dt.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ z => by simpa [z] using w383179 t)
      (Finset.prod_ne_zero_iff.2 fun i _ z => (hU i _ (u1 i)).1 (Subtype.ext z)))⟩, ?_, ?_⟩
    · rintro (t | s)
      · exact w905775 t
      change O.valuation (aeval X (rename (ε s.1) (p s.1 s.2)) * (aeval X (rename (ε s.1) (q s.1 s.2)))⁻¹) = 1
      rw [w936624, w936624, w734003, w780697]
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => w991243 i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => w383179 l) r
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, ← pow_mul] at h2
    change _ ≤ O.valuation (lam X ((↑) ∘ I)).det ^ r * _
    rw [dt, a3, w462446, map_pow, map_mul, map_prod, map_prod, ← mul_pow (O.valuation g₀), mul_pow (∏ t, _), mul_comm (_ ^ r) (_ ^ r), mul_mul_mul_comm]
    exact h1.trans (le_mul_of_one_le_right' (by simpa only [w778853] using h2))
  rw [_root_.funext fun I => (sj I).val, show (fun (I : B) s => M.z.val (w827376 X (I.1 s))) = fun I s => w827376 x (I.1 s) from
    _root_.funext fun I => _root_.funext fun s => ((w686601 _).mul (w136914 (mQ _).1.2 (mQ _).2.2).2).val, mul_add]
  refine (fs α β).trans (add_le_add ?_ le_rfl)
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ F * H) fun l _ => by
    refine le_trans (le_of_eq ?_) ((logHeight_comp_le ![1, 0] _).trans ((div_le_iff₀' (by linarith)).1 (hH (e l))))
    rw [logHeight₁_eq_logHeight, hx]
    exact congrArg _ (_root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((w718892 12 cs).trans (Nat.le_succ _)))

end
end w456828.B.w474055
