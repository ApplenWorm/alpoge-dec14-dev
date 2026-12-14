import P.M31693
import P.M79974
import P.M02019
import P.M00421

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w399838.v999912
open MvPolynomial Finset
open scoped Classical
variable {s : ℕ} {ζ : V s} {κ τ ι : Type} {d d' L L' R R' j k : ℕ} {Q Q' : MvPolynomial κ ℂ} {F : ℕ → ℕ}

theorem w580223.v124077 (h : w580223 ζ F) (R : ℕ) : R ≤ F R := (w693945.v381367 le_rfl).trans (h.w779923.le R)
theorem w580223.le (h : w580223 ζ F) (k R : ℕ) : R ≤ F^[k] R := Function.id_le_iterate_of_id_le h.v124077 k R
theorem w580223.mono (h : w580223 ζ F) (R : ℕ) (l : j ≤ k) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le h.v124077 l R
theorem w580223.w641148 (h : w580223 ζ F) (b : w524132 R) (k : ℕ) : w524132 (F^[k] R) := le_trans b (h.le k R)
theorem w580223.v858917 (h : w580223 ζ F) (l : R ≤ R') (k : ℕ) : F^[k] R ≤ F^[k] R' := h.w779923.mono.iterate k l
theorem w875098 (F : ℕ → ℕ) (j k R : ℕ) : F^[j] (F^[k] R) = F^[j + k] R := (Function.iterate_add_apply ..).symm
theorem w580223.w349825 (h : w580223 ζ F) {x : ℕ} (p : x ≤ A j (F^[k] R)) (l : j ≤ 9 := by decide) : x ≤ F^[k + 1] R :=
  (w693945.up p l).trans ((h.w779923.le _).trans_eq (Function.iterate_succ_apply' F k R).symm)
theorem w580223.w181628 (h : w580223 ζ F) (b : w524132 R) {x : ℕ} (p : x ≤ w060607.w857491^[j] (F^[k] R)) (l : j ≤ 16384 := by decide) : x ≤ F^[k + 1] R :=
  h.w349825 (j := 1) (p.trans (w060607.w461592 (h.w641148 b k) l))
theorem w580223.w085608 (h : w580223 ζ F) (k R : ℕ) : F 0 ≤ F^[k + 1] R := (h.w779923.mono R.zero_le).trans (h.mono R (j := 1) (by omega))
theorem w580223.w042251 (h : w580223 ζ F) (k R : ℕ) : s ≤ F^[k + 1] R := h.up.1.trans (h.w085608 k R)

abbrev v201174 (w : κ →₀ ℕ) : ℕ := w.sum fun _ e => e
variable (ζ) in
abbrev w337609 : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ := aeval (Sum.elim (fun i => C (ζ i)) X)
variable (ζ d L Q) in
def w447730 : Prop := ∃ P, w299695.w645653.w117227 d L P ∧ Q = w337609 ζ P
theorem w867811 (u : Fin s →₀ ℕ) (w : κ →₀ ℕ) (c : ℤ) : w337609 ζ (monomial (u.sumElim w) c) = monomial w (aeval ζ (monomial u c)) := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, map_mul, map_finsuppProd, mul_assoc]
  simp [Function.comp_def]
theorem w486328 (u : τ →₀ ℕ) (w : κ →₀ ℕ) : v201174 (u.sumElim w) = v201174 u + v201174 w := Finsupp.sum_sumElim _ _ _
theorem w325839 (m : τ ⊕ κ →₀ ℕ) : ∃ (u : τ →₀ ℕ) (w : κ →₀ ℕ), m = u.sumElim w :=
  ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply m).symm⟩
theorem w615976 {u u' : τ →₀ ℕ} {w w' : κ →₀ ℕ} : u.sumElim w = u'.sumElim w' ↔ u = u' ∧ w = w' :=
  ⟨fun h => ⟨Finsupp.ext fun i => DFunLike.congr_fun h (.inl i), Finsupp.ext fun i => DFunLike.congr_fun h (.inr i)⟩, fun h => by rw [h.1, h.2]⟩
theorem w826661 {P : MvPolynomial κ ℤ} (h : w299695.w645653.w117227 d L P) (a : d ≤ R) (b : L ≤ R) : w117227 R P := ⟨h.1.trans a, fun m => by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  by_cases c : m ∈ P.support
  exacts [(single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) c).trans (h.2.trans b), by simp [notMem_support_iff.1 c]]⟩
theorem w447730.v116123 (h : w447730 ζ d L Q) (a : d ≤ R) (b : L ≤ R) : w417379 ζ R Q := h.imp fun _ h => ⟨w826661 h.1 a b, h.2⟩
theorem w417379.mono (h : w417379 ζ R Q) (l : R ≤ R') : w417379 ζ R' Q :=
  h.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩
theorem w417379.w954871 [Fintype κ] (h : w417379 ζ R Q) (l : R ≤ R') (n : s + Fintype.card κ ≤ R') : w447730 ζ R (w060607.w857491^[2] R') Q := h.imp fun P h =>
  ⟨⟨h.1.1, (sum_le_card_nsmul _ _ R fun m _ => by have := h.1.2 m; rwa [← Int.natCast_natAbs, Nat.cast_le] at this).trans
    (w060607.v904578 (w060607.w919638 (by simpa using n) (h.1.1.trans l)) (l.trans (w060607.w962675 _)))⟩, h.2⟩
theorem w417379.w747758 [Fintype κ] (h : w417379 ζ R Q) (o : w580223 ζ F) (l : R ≤ F^[k + 1] R') (n : Fintype.card κ ≤ F^[k + 1] R') :
    w447730 ζ R (w060607.w857491^[3] (F^[k + 1] R')) Q :=
  h.w954871 (R' := w060607.w857491 (F^[k + 1] R')) (l.trans (w060607.w962675 _)) (by nlinarith [w060607.v032406 (F^[k + 1] R'), o.w042251 k R'])
namespace w447730
theorem mono (h : w447730 ζ d L Q) (a : d ≤ d') (b : L ≤ L') : w447730 ζ d' L' Q := h.imp fun _ h => ⟨h.1.mono a b, h.2⟩
theorem v665726 : w447730 ζ d L (0 : MvPolynomial κ ℂ) := ⟨0, .v665726 _ _, (map_zero _).symm⟩
theorem v122109 : w447730 ζ 0 1 (1 : MvPolynomial κ ℂ) := ⟨1, .v122109, (map_one _).symm⟩
theorem X (i : κ) : w447730 ζ 1 1 (X i) := ⟨MvPolynomial.X (.inr i), .X _, by simp⟩
theorem add (h : w447730 ζ d L Q) (h' : w447730 ζ d L' Q') : w447730 ζ d (L + L') (Q + Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.add h', (map_add _ _ _).symm⟩
theorem v121055 (h : w447730 ζ d L Q) (h' : w447730 ζ d L' Q') : w447730 ζ d (L + L') (Q - Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.v121055 h', (map_sub _ _ _).symm⟩
theorem mul (h : w447730 ζ d L Q) (h' : w447730 ζ d' L' Q') : w447730 ζ (d + d') (L * L') (Q * Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.mul h', (map_mul _ _ _).symm⟩
theorem v480196 (h : w447730 ζ d L Q) : w447730 ζ d L (-Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.v480196, (map_neg _ _).symm⟩
theorem pow (h : w447730 ζ d L Q) (n : ℕ) : w447730 ζ (n * d) (L ^ n) (Q ^ n) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.pow n, (map_pow _ _ _).symm⟩
theorem smul (h : w447730 ζ d L Q) (c : ℤ) : w447730 ζ d (c.natAbs * L) (c • Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.smul c, (map_zsmul _ _ _).symm⟩
theorem int (c : ℤ) : w447730 ζ 0 c.natAbs (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using (v122109 (ζ := ζ) (κ := κ)).smul c
theorem v284890 (c : ℕ) : w447730 ζ 0 c (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using int (ζ := ζ) (κ := κ) c
theorem v078602 {L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, w447730 ζ d (L i) (p i)) : w447730 ζ d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .v078602 S h, by rw [map_sum]; exact sum_congr rfl e⟩
theorem v227210 {d L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, w447730 ζ (d i) (L i) (p i)) :
    w447730 ζ (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .v227210 S h, by rw [map_prod]; exact prod_congr rfl e⟩
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial κ ℂ)} (h : ∀ i j, w447730 ζ d L (M i j)) :
    w447730 ζ (Fintype.card ι * d) ((Fintype.card ι).factorial * L ^ Fintype.card ι) M.det := by
  choose P h e using h
  exact ⟨_, .det (A := .of P) h, by rw [AlgHom.map_det]; congr 1; ext1 i j; exact e i j⟩
theorem v454453 (w : κ →₀ ℕ) : w447730 ζ (v201174 w) 1 (monomial w 1) :=
  ⟨_, (w299695.w645653.w117227.v466343 (Finsupp.sumElim 0 w)).mono (by rw [← v201174, w486328]; simp) le_rfl, by rw [w867811]; simp⟩
theorem v957874 (h : w447730 ζ d L Q) (ψ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (g : ∀ w k, k + v201174 w ≤ d → ∃ e, k + e ≤ d' ∧ w447730 ζ e L' (ψ (monomial w 1))) : w447730 ζ d' (L * L') (ψ Q) := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (v078602 (L := fun m => (P.coeff m).natAbs * L') _ fun m q => ?_).mono le_rfl (by rw [← sum_mul]; exact Nat.mul_le_mul_right _ h.2)
  obtain ⟨u, w, rfl⟩ := w325839 m
  obtain ⟨e, l, z⟩ := g w (v201174 u) ((w486328 u w).ge.trans ((le_totalDegree q).trans h.1))
  have c : w447730 ζ (v201174 u) 1 (C (aeval ζ (monomial u (1 : ℤ))) : MvPolynomial τ ℂ) :=
    ⟨_, (w299695.w645653.w117227.v466343 (u.sumElim 0)).mono (by rw [← v201174, w486328]; simp) le_rfl, by rw [w867811]; rfl⟩
  convert ((c.mul z).mono l (one_mul _).le).smul (P.coeff (u.sumElim w)) using 1
  rw [w867811, ← smul_eq_C_mul, ← map_smul, ← map_zsmul, smul_monomial, smul_monomial, smul_eq_mul, mul_one, ← map_zsmul, smul_monomial,
    smul_eq_mul, mul_one]
theorem aeval (h : w447730 ζ d L Q) {g : κ → MvPolynomial τ ℂ} (a : 1 ≤ d') (b : 1 ≤ L') (z : ∀ i, w447730 ζ d' L' (g i)) :
    w447730 ζ (d * d') (L * L' ^ d) (MvPolynomial.aeval g Q) := h.v957874 (MvPolynomial.aeval g).toLinearMap fun w k l => ⟨v201174 w * d', by nlinarith, by
  have := v227210 w.support fun i _ => (z i).pow (w i)
  rw [prod_pow_eq_pow_sum, ← sum_mul] at this
  show w447730 ζ _ _ (MvPolynomial.aeval g (monomial w 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono le_rfl (Nat.pow_le_pow_right b (le_add_self.trans l))⟩
theorem rename (h : w447730 ζ d L Q) (e : κ → τ) : w447730 ζ d L (rename e Q) := by
  simpa [rename_eq_aeval, Function.comp_def] using h.aeval (g := fun i => MvPolynomial.X (e i)) le_rfl le_rfl fun i => X _
theorem v282541 (h : w447730 ζ d L Q) (i : κ) : w447730 ζ d (L * d) (pderiv i Q) := h.v957874 (MvPolynomial.pderiv i).toLinearMap fun w k l => ⟨v201174 w, l, by
  have := ((v284890 (w i)).mul (v454453 (ζ := ζ) (w - .single i 1))).mono (d' := v201174 w) (L' := d) (by
    rw [zero_add]; exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl)
    (by rw [mul_one]; exact (Finsupp.le_degree i w).trans (le_add_self.trans l))
  show w447730 ζ _ _ (MvPolynomial.pderiv i (monomial w 1))
  rwa [pderiv_monomial, one_mul, ← mul_one (w i : ℂ), ← C_mul_monomial]⟩
theorem v325187 {Q : MvPolynomial (Option κ) ℂ} (h : w447730 ζ d L Q) (i : ℕ) : w447730 ζ d L ((optionEquivLeft ℂ κ Q).coeff i) := by
  have := h.v957874 (d' := d) (L' := 1) ((Polynomial.lcoeff _ i).restrictScalars ℂ ∘ₗ (optionEquivLeft ℂ κ).toLinearMap) fun w k l => ⟨v201174 w, l, by
    show w447730 ζ _ _ ((optionEquivLeft ℂ κ (monomial w 1)).coeff i)
    rw [optionEquivLeft_monomial, Polynomial.coeff_monomial]
    split_ifs
    exacts [(v454453 _).mono (by rw [v201174, v201174, Finsupp.sum_option_index _ _ (by simp) (by simp)]; exact le_add_self) le_rfl, v665726]⟩
  rwa [mul_one] at this
theorem w214703 (h : w447730 ζ d L Q) {B : ℝ} (b : 1 ≤ B) (z : ∀ i, ‖ζ i‖ ≤ B) {x : κ → ℂ} (y : ∀ i, ‖x i‖ ≤ B) : ‖eval x Q‖ ≤ L * B ^ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (norm_sum_le_of_le _ (n := fun m => ((P.coeff m).natAbs : ℝ) * B ^ d) fun m q => ?_).trans (by
    rw [← sum_mul, ← Nat.cast_sum]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity))
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  refine mul_le_mul (by simp) ((prod_le_prod₀ (g := fun i => B ^ m i) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_) (by positivity) (by positivity)
  · rw [map_pow, norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _; cases i <;> simp [z, y]
  · rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ b ((le_totalDegree q).trans h.1)
end w447730

theorem w417379.v010477 (h : w417379 ζ R Q) (w : κ →₀ ℕ) : (w ∈ Q.support → v201174 w ≤ R) ∧ ∃ P : MvPolynomial (Fin s) ℤ, w117227 R P ∧ aeval ζ P = Q.coeff w := by
  obtain ⟨P, h, rfl⟩ := h
  choose u v e using @w325839 κ (Fin s)
  have q : (w337609 ζ P).coeff w = ∑ m ∈ P.support with v m = w, aeval ζ (monomial (u m) (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
    rw [sum_filter]; exact sum_congr rfl fun m _ => by conv_lhs => rw [congrArg monomial (e m), w867811, coeff_monomial]
  have l : ∀ m ∈ P.support, v201174 (u m) + v201174 (v m) ≤ R := fun m q => by rw [← w486328, ← e]; exact (le_totalDegree q).trans h.1
  refine ⟨fun c => ?_, ∑ m ∈ P.support with v m = w, monomial (u m) (P.coeff m), ⟨totalDegree_finsetSum_le fun m c =>
    (totalDegree_monomial_le _ _).trans (le_self_add.trans (l m (mem_filter.1 c).1)), fun t => ?_⟩, by rw [map_sum]; exact q.symm⟩
  · obtain ⟨m, c, -⟩ := exists_ne_zero_of_sum_ne_zero (q ▸ mem_support_iff.1 c)
    exact (mem_filter.1 c).2 ▸ le_add_self.trans (l m (mem_filter.1 c).1)
  rw [coeff_sum, sum_eq_single (t.sumElim w) (fun m c n => by
    rw [coeff_monomial, if_neg fun c' => n (by rw [e m, c', (mem_filter.1 c).2])]) fun c => by
      rw [notMem_support_iff.1 fun c' => c (mem_filter.2 ⟨c', (w615976.1 (e _)).2.symm⟩)]; simp, coeff_monomial]
  split_ifs
  exacts [h.2 _, by simp]
theorem w417379.v957260 (h : w417379 ζ R Q) : Q.totalDegree ≤ R := Finset.sup_le fun w c => (h.v010477 w).1 c
theorem w447730.v957260 (h : w447730 ζ d L Q) : Q.totalDegree ≤ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m c => ?_
  obtain ⟨u, w, rfl⟩ := w325839 m
  rw [w867811]; exact (totalDegree_monomial_le _ _).trans (le_add_self.trans ((w486328 u w).ge.trans ((le_totalDegree c).trans h.1)))
theorem w417379.lo (h : w417379 ζ R Q) (o : w580223 ζ F) {w : κ →₀ ℕ} (z : Q.coeff w ≠ 0) : 1 ≤ F R * ‖Q.coeff w‖ := by
  obtain ⟨P, a, e⟩ := (h.v010477 w).2; rw [← e] at z ⊢; exact o.lo R P a z
theorem w417379.w569091 (a : Q.totalDegree ≤ d) (h : ∀ w ∈ Q.support, ∃ P : MvPolynomial (Fin s) ℤ, w117227 R P ∧ aeval ζ P = Q.coeff w) : w417379 ζ (R + d) Q := by
  choose! P h e using h
  refine ⟨∑ w ∈ Q.support, ∑ u ∈ (P w).support, monomial (u.sumElim w) ((P w).coeff u), ⟨totalDegree_finsetSum_le fun w c =>
    totalDegree_finsetSum_le fun u c' => (totalDegree_monomial_le _ _).trans ((w486328 u w).trans_le
      (add_le_add ((le_totalDegree c').trans (h w c).1) ((le_totalDegree c).trans a))), fun m => ?_⟩, ?_⟩
  · obtain ⟨u, w, rfl⟩ := w325839 m
    simp only [coeff_sum, coeff_monomial, w615976, ite_and, sum_ite_eq']
    by_cases c : w ∈ Q.support
    · rw [sum_eq_single w (fun _ _ n => by simp [n]) fun n => (n c).elim]
      split_ifs
      exacts [((h w c).2 u).trans (by omega), by simp; positivity, by simp; positivity]
    · rw [sum_eq_zero fun v q => by simp [show v ≠ w from fun e => c (e ▸ q)]]; simp; positivity
  · conv_lhs => rw [Q.as_sum]
    rw [map_sum]; refine sum_congr rfl fun w c => ?_
    rw [map_sum, ← e w c]
    conv_lhs => rw [(P w).as_sum, map_sum, map_sum]
    exact sum_congr rfl fun u _ => (w867811 _ _ _).symm
theorem w417379.w516547 (h : w417379 ζ R Q) {Q' : MvPolynomial τ ℂ} (a : Q'.totalDegree ≤ d) (g : ∀ w ∈ Q'.support, ∃ v, Q'.coeff w = Q.coeff v) :
    w417379 ζ (R + d) Q' := .w569091 a fun w c => by obtain ⟨v, e⟩ := g w c; exact e ▸ (h.v010477 v).2
open w693945 in
theorem w361913 {σ : Type} [Fintype σ] (b : w524132 R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, w117227 R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (w220534 b (a := 1) (by norm_num))
  exact w693945.w857491 b (.trans (by omega) (ad b o (v381367 le_rfl))) (w693945.w857491 b o (v381367 n))
theorem w799618 [Fintype κ] (b : w524132 R') (l : R ≤ R') (n : s + Fintype.card κ ≤ R') :
    ∃ S : Finset (MvPolynomial κ ℂ), S.card ≤ A 3 R' ∧ ∀ Q, Q ∈ S ↔ w417379 ζ R Q := by
  obtain ⟨f, c⟩ := w361913 b (σ := Fin s ⊕ κ) (by simpa using n) (S := {P | w117227 R P}) fun P h => ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
  have := Fintype.ofFinite {P : MvPolynomial (Fin s ⊕ κ) ℤ | w117227 R P}
  refine ⟨univ.image fun P : {P : MvPolynomial (Fin s ⊕ κ) ℤ | w117227 R P} => w337609 ζ P.1, card_image_le.trans (by rwa [card_univ, ← Nat.card_eq_fintype_card]), fun Q => ?_⟩
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨P, e⟩ => ⟨P.1, P.2, e.symm⟩, fun ⟨P, h, e⟩ => ⟨⟨P, h⟩, e.symm⟩⟩

variable {r : ℕ} (T : MvPolynomial (Option (Fin r)) ℂ) (p : V r)
theorem w924053 : v892529 T p = (optionEquivLeft ℂ _ T).map (eval p) := by
  unfold v892529
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.map_mul, a] <;> simp
theorem w525832 (i : ℕ) : (v892529 T p).coeff i = eval p ((optionEquivLeft ℂ _ T).coeff i) := by rw [w924053, Polynomial.coeff_map]
theorem w749150 : (v892529 T p).natDegree ≤ T.totalDegree := by
  rw [w924053]; exact Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _))
theorem w768148 (y : ℂ) : (v892529 T p).eval y = eval (fun o => o.elim y p) T := by
  unfold v892529
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.eval_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.eval_mul, a] <;> simp
theorem w528898 : (v892529 T p).derivative = v892529 (pderiv none T) p := by
  unfold v892529
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, map_add, Polynomial.derivative_mul, pderiv_mul, a] <;> simp

end w399838.v999912
