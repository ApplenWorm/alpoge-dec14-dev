module

public import P.M29847
public import P.M58709
public import P.M86677
public import P.M22454
public import P.M89775
public import P.M19127
public import P.M47759
public import P.M44989
public import P.M97536

@[expose] public section

noncomputable section

namespace w920300.w403676.w186672

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

section w272108

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]

theorem w303044 (K : Matrix m n ℚ) (T : Matrix p n ℚ)
    (h : ∀ x, K *ᵥ x = 0 → T *ᵥ x = 0) : ∃ H : Matrix p m ℚ, T = H * K := by
  have hle : LinearMap.ker (Matrix.toLin' K) ≤ LinearMap.ker (Matrix.toLin' T) := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    exact h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Matrix.toLin' K)).liftQ (Matrix.toLin' T) hle ∘ₗ
      (Matrix.toLin' K).quotKerEquivRange.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' ψ, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have hx := LinearMap.congr_fun hψ ⟨Matrix.toLin' K x, LinearMap.mem_range_self _ x⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, hx, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

end w272108

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w154907 (v : Fin k) : F.w739387 v ≠ 0 := by
  unfold w831772.w739387 w831772.w313477
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (F.inj h).symm

theorem w826156 : ∃ L : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (k * (2 * F.w669257))) ℚ,
    L * w837720 ℚ F.v139598 = 1 := by
  choose Q hQ using fun v => w920300.w403676.w842836.w572589 F v
  refine ⟨Matrix.of fun w136914 r => ((F.w739387 w136914.2 : ℚ) ^ (2 * (2 * F.w669257)))⁻¹ * (Q w136914.2 w136914.1 r : ℚ), ?_⟩
  ext ⟨i, v⟩ ⟨j, w⟩
  have hd : ((F.w739387 v : ℚ) ^ (2 * (2 * F.w669257))) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr (w154907 F v))
  have h : ∑ r, (Q v i r : ℚ) * (F.v139598 r (j, w) : ℚ) =
      (F.w739387 v : ℚ) ^ (2 * (2 * F.w669257)) * (if (j, w) = (i, v) then 1 else 0) := by
    have e1 : ∑ r, (Q v i r : ℚ) * (F.v139598 r (j, w) : ℚ) = (((Q v * F.v139598) i (j, w) : ℤ) : ℚ) := by
      rw [Matrix.mul_apply]
      push_cast
      rfl
    rw [e1, hQ v]
    simp only [Matrix.smul_apply, w996693, smul_eq_mul]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [w837720, Matrix.map_apply, Matrix.of_apply]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  by_cases w462557 : (j, w) = (i, v)
  · rw [if_pos w462557, if_pos w462557.symm]
  · rw [if_neg w462557, if_neg fun h' => w462557 h'.symm]

def w577255 (a : ℕ) : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (2 * F.w669257) × Fin k) ℚ :=
  diagonal fun w957165 => (a : ℚ) ^ ((2 * F.w669257 - w957165.1 : ℕ) : ℤ)

theorem w037564 {a : ℕ} (ha : 1 ≤ a) : F.v593690 a * w577255 F a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [w831772.v593690, w577255, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext w957165
  rw [← zpow_add₀ ha', neg_add_cancel, zpow_zero]

theorem w074343 {a : ℕ} (ha : 1 ≤ a) : w577255 F a * F.v593690 a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [w831772.v593690, w577255, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext w957165
  rw [← zpow_add₀ ha', add_neg_cancel, zpow_zero]

theorem w169319 (w : Fin (2 * F.w669257) × Fin k → ℚ) :
    (F.S.map (diagonal w) : A.M.Sub (Fin (2 * F.w669257) × Fin k)) ≤ F.S := by
  rw [v747052.Sub.w432579]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.mp hy
  rw [w831772.S, v747052.Sub.v089462] at hx ⊢
  intro v
  have hxv := hx v
  unfold w022620 at hxv ⊢
  rw [w904492.w380618] at hxv ⊢
  intro j
  have e : (fun _ : Unit => v089970 A.M.W (diagonal w) x (j, v)) = w (j, v) • (fun _ : Unit => x (j, v)) := by
    funext _
    simp [w830422, diagonal_apply]
  exact e ▸ Submodule.smul_mem _ _ (hxv j)

theorem w825796 {a : ℕ} (ha : 1 ≤ a) : (F.S.map (F.v593690 a) : A.M.Sub (Fin (2 * F.w669257) × Fin k)) = F.S := by
  refine le_antisymm (w169319 F _) ?_
  calc F.S = (F.S.map (w577255 F a)).map (F.v593690 a) := by
        rw [v747052.Sub.v708928, w037564 F ha, v747052.Sub.v117787]
    _ ≤ F.S.map (F.v593690 a) := v747052.Sub.v146988 _ (w169319 F _)

theorem w367444 {a : ℕ} (ha : 1 ≤ a) :
    ∃ w786328 : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (k * (2 * F.w669257))) ℚ,
      w786328 * (w837720 ℚ F.v139598 * F.v593690 a) = 1 ∧ (w837720 ℚ F.v139598 * F.v593690 a) * w786328 = 1 := by
  obtain ⟨L, hL⟩ := w826156 F
  have h1 : (w577255 F a * L) * (w837720 ℚ F.v139598 * F.v593690 a) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, w074343 F ha]
  refine ⟨w577255 F a * L, h1, ?_⟩
  exact (Matrix.mul_eq_one_comm_of_equiv
    ((finCongr (Nat.mul_comm k (2 * F.w669257))).trans finProdFinEquiv.symm).symm).mp h1

theorem w221868 : A.v968609 F.S := by
  unfold w831772.S
  exact w929122 fun v => by unfold w022620; exact w739496 fun i => (F.E.fin v).2 _

def w365816 (a : ℕ) (c : Fin k) (m : ℕ) : ℤ[X] :=
  C (a : ℤ) * Polynomial.X - C ((a : ℤ) * F.node (F.v111767 c m) + 1)

theorem w874976 (a : ℕ) (c : Fin k) (m : ℕ) :
    w365816 F a c m = C (a : ℤ) * Polynomial.X + C (-((a : ℤ) * F.node (F.v111767 c m) + 1)) := by
  rw [w365816, C_neg, sub_eq_add_neg]

theorem w337824 (a : ℕ) (c : Fin k) (m : ℕ) :
    F.w900565 a c m = C (a : ℚ) * Polynomial.X + C (-((a : ℚ) * F.node (F.v111767 c m) + 1)) := by
  rw [w831772.w900565, C_neg, sub_eq_add_neg]

theorem w666858 (a : ℕ) (c : Fin k) (n e e' : ℕ) :
    w837720 ℚ (w165934 (∏ m ∈ Finset.range n, w365816 F a c m) e e') =
      w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) e e' := by
  rw [show w837720 ℚ (w165934 (∏ m ∈ Finset.range n, w365816 F a c m) e e') =
      (w165934 (∏ m ∈ Finset.range n, w365816 F a c m) e e').map (Int.castRingHom ℚ) from rfl,
    w095231, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [w365816, w831772.w900565]

theorem w449291 (p' p : ℤ[X]) {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    w165934 p' e' e'' * w165934 p e e' = w165934 (p' * p) e e'' := by
  apply w748890.v889877
  rw [w748890.v146168]
  change (w165934 p' e' e'').map (Int.castRingHom ℚ) * (w165934 p e e').map (Int.castRingHom ℚ) =
    (w165934 (p' * p) e e'').map (Int.castRingHom ℚ)
  rw [w095231, w095231, w095231, Polynomial.map_mul]
  have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := p)
  exact w042289.w250377 _ (by omega) e''

theorem w407058 {a : ℕ} (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n → ∃ s : Matrix (Fin e) (Fin e') ℤ,
      s * w165934 (∏ m ∈ Finset.range n, w365816 F a c m) e e' = 1 := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    refine ⟨1, ?_⟩
    rw [Matrix.one_mul, Finset.prod_range_zero]
    ext i j
    simp [w165934, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff]
  | succ n ih =>
    intro e e' he
    obtain ⟨s, hs⟩ := ih (e + 1) e' (by omega)
    have hcop : IsCoprime (a : ℤ) (-((a : ℤ) * F.node (F.v111767 c n) + 1)) :=
      IsCoprime.neg_right ⟨-F.node (F.v111767 c n), 1, by ring⟩
    obtain ⟨s', hs'⟩ := w915827 hcop e
    refine ⟨s' * s, ?_⟩
    have w795580 : (w365816 F a c n).natDegree + e ≤ e + 1 := by
      rw [w874976]
      have := natDegree_linear_le (a := (a : ℤ)) (b := -((a : ℤ) * F.node (F.v111767 c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← w449291 _ _ w795580 e', ← Matrix.mul_assoc,
      Matrix.mul_assoc s', hs, Matrix.mul_one, w874976, ← w132857, hs']

theorem w481885 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) {s : ℚ} (hs : s ≠ 0) :
    F.E.w932892 (s * ((a : ℚ) * F.node w + 1), s * a) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h2
    exact mul_ne_zero hs (by exact_mod_cast (show a ≠ 0 by omega)) h2
  · have hg : F.E.g v = w837720 ℚ (w320320 (F.node v)) := by rw [F.E.cast, F.w448376]
    have w614099 : w837720 ℚ (w320320 (F.node v)) 0 0 = 1 := by simp [w320320, w837720]
    have w704676 : w837720 ℚ (w320320 (F.node v)) 0 1 = -(F.node v : ℚ) := by simp [w320320, w837720]
    intro h
    simp only [w904492.v999155.v957874, hg, w614099, w704676] at h
    apply (Int.cast_ne_zero (α := ℚ)).mpr (hu w v)
    apply mul_left_cancel₀ hs
    push_cast [w831772.u]
    linear_combination h

theorem w884041 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n →
      (F.E.w915440 e').v663963 (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) e e') = F.E.w915440 e := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    rw [Finset.prod_range_zero, w042289.w672041, v747052.Sub.w814341]
  | succ n ih =>
    intro e e' he
    have w795580 : (F.w900565 a c n).natDegree + e ≤ e + 1 := by
      rw [w337824]
      have := natDegree_linear_le (a := (a : ℚ)) (b := -((a : ℚ) * F.node (F.v111767 c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← w042289.w250377 _ w795580 e', ← v747052.Sub.v915491,
      ih (e + 1) e' (by omega), w337824, ← w132857]
    have h : F.E.w932892 (-((a : ℚ) * F.node (F.v111767 c n) + 1), -(a : ℚ)) := by
      simpa [neg_one_mul] using w481885 F ha hu (F.v111767 c n) (s := -1) (by norm_num)
    exact F.E.w933833 h e

variable (d : v622112 A)

theorem w092559 {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} (hS : A.v968609 S)
    (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    tor d S (q • t) = tor d S t + w322504.w553964 (M := A.M) (S.map t : A.M.Sub κ) * Real.log |(q : ℝ)| := by
  unfold tor
  rw [d.w372065 hS t hq, v747052.Sub.w583701 (IsUnit.mk0 q hq),
    v747052.Sub.w956577 (IsUnit.mk0 q hq)]
  ring

theorem w593789 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    tor d (⊥ : A.M.Sub ι) t = 0 := by
  unfold tor
  rw [d.w384732 w870049 (v747052.Sub.v985778 t), bot_inf_eq, v747052.Sub.v985778, d.w978364, d.w978364]
  ring

theorem w911505 {a : ℕ} (c : Fin k) (n e e' : ℕ) (he : e' = e + n) {X : A.M.Sub (Fin e)}
    (hX : A.v968609 X) : tor d X (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) e e') = 0 := by
  obtain ⟨s, hs⟩ := w407058 F (a := a) c n e e' he
  rw [← w666858, w835527 d hX]
  refine (w774111 hX _ s ?_).1
  rw [hs, sub_self, w748890.v450865, v747052.Sub.v306500]
  exact le_top

end w920300.w403676.w186672
