import P.M00159
import P.M36673

set_option autoImplicit false
noncomputable section
namespace w399838.B.w625294
open Matrix w581521 w174642.B w174642.w370419
open w581521.v568754 (v905798 w893910 w963817 w303234)
open w174642.w484517 (w964983)
variable {D : w063846} {Γ Γ' : Subgroup (w473129 D.n)} {k k' : ℕ} {f f' : w196953 D.L D.y₀ → ℂ} {γ : w473129 D.n}

def v481252 (γ : w473129 D.n) (F : w196953 D.L D.y₀) : w196953 D.L D.y₀ := (w656176 ℂ γ * of F :)
theorem w873907 (γ δ : w473129 D.n) (F : w196953 D.L D.y₀) : v481252 (γ * δ) F = v481252 γ (v481252 δ F) := by
  rw [v481252, w283727, Matrix.mul_assoc]; rfl
theorem w129485 (F : w196953 D.L D.y₀) : v481252 1 F = F := by rw [v481252, w533388, Matrix.one_mul]; rfl
theorem w529992 : w232148 D.L D.y₀ Γ 0 1 := ⟨analyticOn_const, fun _ _ _ _ _ => (one_mul _).trans (pow_zero _), fun _ _ _ _ _ => rfl, 1, fun _ _ _ => by simp⟩
theorem w559472 : w232148 D.L D.y₀ Γ k 0 := ⟨analyticOn_const, fun _ _ _ _ _ => zero_mul _, fun _ _ _ _ _ => rfl, 0, fun _ _ _ => by simp⟩
theorem w186820 (a : w232148 D.L D.y₀ Γ k f) (b : w232148 D.L D.y₀ Γ k' f') : w232148 D.L D.y₀ Γ (k + k') (f * f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.mul b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· * ·) (a.inv γ v J B u) (b.inv γ v J B u),
    |C| * C', fun J B u => ?_⟩
  · rw [pow_add]
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·) (a.wt J B u g d) (b.wt J B u g d))
  · rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
    exact mul_le_mul ((c J B u).trans (le_abs_self C)) (c' J B u) (by positivity) (abs_nonneg C)
theorem w686981 (a : w232148 D.L D.y₀ Γ k f) (b : w232148 D.L D.y₀ Γ k f') : w232148 D.L D.y₀ Γ k (f + f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.add b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· + ·) (a.inv γ v J B u) (b.inv γ v J B u),
    2 * C + 2 * C', fun J B u => ?_⟩
  · exact (add_mul _ _ _).trans (congrArg₂ (· + ·) (a.wt J B u g d) (b.wt J B u g d))
  · refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f B) (f' B)) 2).trans add_sq_le)
      (by positivity)).trans ?_
    linarith [c J B u, c' J B u]
theorem w468676 (a : w232148 D.L D.y₀ Γ k f) (j : ℕ) : w232148 D.L D.y₀ Γ (k * j) (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact w529992
  | succ j h => rw [pow_succ]; exact w186820 h a
theorem w426605 {ι : Type} (s : Finset ι) {k : ι → ℕ} {f : ι → w196953 D.L D.y₀ → ℂ} (a : ∀ i, w232148 D.L D.y₀ Γ (k i) (f i)) :
    w232148 D.L D.y₀ Γ (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact w529992
  | cons i s n h => rw [Finset.sum_cons, Finset.prod_cons]; exact w186820 (a i) h
theorem w828577 (h : w323984 D.L D.y₀ γ) (a : w232148 D.L D.y₀ Γ k f) (n : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) : w232148 D.L D.y₀ Γ' k (f ∘ v481252 γ) :=
  ⟨a.holo.comp (fun F _ => ((w964983.const (w656176 ℂ γ)).mul (w964983.v011996 F)).v361912.analyticWithinAt) fun _ ⟨_, u⟩ => ⟨_, w677642 h u⟩,
    fun _ B u g d => (congrArg (fun F => f F * g.det ^ k) (Matrix.mul_assoc (w656176 ℂ γ) (of B) g).symm).trans (a.wt _ _ (w677642 h u) g d),
    fun β v _ B u => (congrArg f (show v481252 γ (v481252 β B) = v481252 (γ * β * γ⁻¹) (v481252 γ B) by
      rw [← w873907, ← w873907, inv_mul_cancel_right])).trans (a.inv _ (n β v) _ _ (w677642 h u)),
    a.bdd.imp fun _ c _ B u => (congrArg (fun A => ‖f (v481252 γ B)‖ ^ 2 * ‖det A‖ ^ k) (w896533 h (of B)).symm).trans_le
      (c _ _ (w677642 h u))⟩
theorem w498117 (lv : F.w249175) (h : γ ∈ D.w499190 1) {x} : (∀ B, w012146 D.L D.y₀ x B → f (v481252 γ B) = 0) ↔
    ∀ B, w012146 D.L D.y₀ (v089970 γ x) B → f B = 0 :=
  ⟨fun z B u => by
    have := z (v481252 γ⁻¹ B) ((congrArg (w012146 D.L D.y₀ · _) (w303234 γ x)).mp (w677642 (v905798 lv (inv_mem h)) u))
    rwa [← w873907, mul_inv_cancel, w129485] at this, fun z _ u => z _ (w677642 (v905798 lv h) u)⟩
theorem tor (fr : v568754.w640954) {x} (u : x ∈ D.X) : ∃ B₀, w012146 D.L D.y₀ x B₀ ∧ ∀ Γ k f, w232148 D.L D.y₀ Γ k f → f B₀ = 0 →
    ∀ B, w012146 D.L D.y₀ x B → f B = 0 := by
  obtain ⟨B, T, d, _, -, -, -, h⟩ := fr D
  refine ⟨_, (h x u).1, fun Γ k f a z F b => ?_⟩
  obtain ⟨w, w579066, w247127, -⟩ := ((h x u).2.2.2.2.2 F b).2
  exact (congrArg f w247127).trans ((mul_eq_zero_iff_right (pow_ne_zero k w579066)).1 ((a.wt _ _ (h x u).1 w w579066).trans z))

open Polynomial in
theorem v844016 {Q : Type} [Fintype Q] (x : Q → ℂ) (h : ∀ j < Fintype.card Q, ∑ q, x q ^ (j + 1) = 0) (q₀ : Q) : x q₀ = 0 := by
  classical
  obtain ⟨P, d, p⟩ : ∃ P : Polynomial ℂ, P.natDegree < Fintype.card Q ∧ ∀ q, P.eval (x q) = 0 ↔ x q ≠ x q₀ :=
    ⟨∏ q ∈ Finset.univ.filter fun q => x q ≠ x q₀, (X - C (x q)), (natDegree_prod_le _ _).trans_lt (by
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun s => by simpa using s (Finset.mem_univ q₀)⟩), fun q => by
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨fun ⟨_, a, b⟩ => b.trans_ne a, fun a => ⟨q, a, rfl⟩⟩⟩
  have e : ∑ q, P.eval (x q) * x q = 0 := by
    simp only [eval_eq_sum_range' d, Finset.sum_mul, mul_assoc, ← pow_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j u => by rw [← Finset.mul_sum, h j (Finset.mem_range.1 u), mul_zero]
  rw [Finset.sum_congr rfl (g := fun q => if x q = x q₀ then P.eval (x q₀) * x q₀ else 0) fun q _ => by
    split_ifs with c
    exacts [by rw [c], by rw [(p q).2 c, zero_mul]], ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at e
  exact (e.resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨q₀, by simp⟩))).resolve_left fun z => (p q₀).1 z rfl
theorem v302180 {G : Type} [Group G] {Γ₀ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ₀) :
    ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧ (∀ q, o q ∈ Λ) ∧ ∀ μ ∈ Λ, (∃ q, o q * μ ∈ Γ₀) ∧
      ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ₀ := by
  choose t t1 t2 using fun q : Λ ⧸ Γ₀.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)).trans
      (QuotientGroup.out_eq' q'))
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ₀.subgroupOf Λ => (q.out.1)⁻¹, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    fun q => inv_mem q.out.2, fun μ u => ⟨⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ₀.subgroupOf Λ)) :)⟩, MulAction.toPerm (⟨μ, u⟩ : Λ), fun q => by
        rw [inv_inv, mul_assoc]
        exact (QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ (⟨μ, u⟩ : Λ) q).symm) :)⟩⟩

theorem w885633 (lv : F.w249175) (fr : v568754.w640954) : w564513 := by
  rintro D Γ₀ Λ i δ V ⟨-, S, s1, s2⟩ - l1 n ⟨T, hT, hV⟩
  have w109143 := fun γ (u : γ ∈ Λ) => v905798 lv (l1 u)
  refine ⟨fun γ u => ⟨(· ∘ v481252 γ⁻¹) '' T, Set.forall_mem_image.2 fun f v => (hT f v).imp fun k a =>
    ⟨a.1, w828577 (w109143 _ (inv_mem u)) a.2 (n _ (inv_mem u))⟩, Set.ext fun x => ⟨?_, fun v => ⟨v089970 γ⁻¹ x, hV.ge ⟨w893910 lv (l1 (inv_mem u)) v.1,
      fun f w => (w498117 lv (l1 (inv_mem u))).1 (v.2 _ ⟨f, w, rfl⟩)⟩, by simpa only [inv_inv] using w303234 γ⁻¹ x⟩⟩⟩,
    {p | (∃ k ≤ i ^ 2 * δ, w232148 D.L D.y₀ Λ k p) ∧ ∀ x ∈ w059429 Λ V, ∀ B, w012146 D.L D.y₀ x B → p B = 0}, fun _ => And.left,
    Set.ext fun y => ⟨fun u => ⟨u.elim fun γ ⟨a, x, b, e⟩ => e.symm ▸ w893910 lv (l1 a) (hV.le b).1, fun p v => v.2 y u⟩,
      fun u => by_contra fun ny => ?_⟩⟩
  · rintro ⟨x, v, rfl⟩
    exact ⟨w893910 lv (l1 u) (hV.le v).1, Set.forall_mem_image.2 fun f w => (w498117 lv (l1 (inv_mem u))).2
      (by rw [w303234]; exact (hV.le v).2 f w)⟩
  obtain ⟨Q, _, o, w802905, w538570, w179563⟩ := v302180 fun γ u => s2 γ (w109143 γ u)
  replace w802905 := w802905.trans s1
  obtain ⟨B₀, w747348, w583709⟩ := tor fr u.1
  have : ∀ q, ∃ f ∈ T, f (v481252 (o q) B₀) ≠ 0 := fun q => by_contra fun z => ny ⟨_, inv_mem (w538570 q), _, hV.ge
    ⟨w893910 lv (l1 (w538570 q)) u.1, fun f w => (hT f w).elim fun k a => (w498117 lv (l1 (w538570 q))).1 (w583709 _ _ _ (w828577 (w109143 _ (w538570 q)) a.2 (n _ (w538570 q)))
      (by_contra fun e => z ⟨f, w, e⟩))⟩, (w303234 _ y).symm⟩
  choose f f1 f2 using this
  choose k w456038 w475049 using fun q => hT _ (f1 q)
  obtain ⟨K, h, K1, h1, h2, h3⟩ : ∃ K h, K ≤ i * δ ∧ w232148 D.L D.y₀ Γ₀ K h ∧ h B₀ ≠ 0 ∧
      ∀ x ∈ w059429 Λ V, ∀ B, w012146 D.L D.y₀ x B → h B = 0 := by
    refine ⟨_, _, (Finset.sum_le_card_nsmul _ _ δ fun q _ => w456038 q).trans (Nat.mul_le_mul_right δ w802905),
      w426605 Finset.univ fun q => w828577 (w109143 _ (w538570 q)) (w475049 q) (n _ (w538570 q)), (Finset.prod_apply _ _ _).trans_ne
        (Finset.prod_ne_zero_iff.2 fun q _ => f2 q), ?_⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    obtain ⟨q, c⟩ := (w179563 γ a).1
    exact (w498117 lv (l1 a)).1 fun B v => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      ((congrArg (f q) (w873907 _ _ B).symm).trans (((w475049 q).inv _ c x B v).trans ((hV.le b).2 _ (f1 q) B v))))
  obtain ⟨q₀, c⟩ := (w179563 1 (one_mem _)).1
  rw [mul_one] at c
  refine h2 ((h1.inv _ c y B₀ w747348).symm.trans (v844016 (fun q => h (v481252 (o q) B₀)) (fun j hj => ?_) q₀))
  have a := Finset.sum_induction (s := Finset.univ) (fun q => (h ∘ v481252 (o q)) ^ (j + 1)) (w232148 D.L D.y₀ Γ₀ (K * (j + 1)))
    (fun _ _ => w686981) w559472 fun q _ => w468676 (w828577 (w109143 _ (w538570 q)) h1 (n _ (w538570 q))) _
  refine (Finset.sum_apply B₀ _ fun q => (h ∘ v481252 (o q)) ^ (j + 1)).symm.trans (u.2 _ ⟨⟨_, (Nat.mul_le_mul K1 (hj.trans_le w802905)).trans_eq
    (by ring), a.holo, a.wt, fun μ v x B w => ?_, a.bdd⟩, fun x ⟨γ, v, z, b, e⟩ B w => ?_⟩ B₀ w747348)
  · obtain ⟨π, p⟩ := (w179563 μ v).2
    have e : ∀ q, h (v481252 (o (π q)) (v481252 μ B)) = h (v481252 (o q) B) := fun q => (congrArg h (show _ = v481252 (o (π q) * μ * (o q)⁻¹) (v481252 (o q) B) by
      rw [← w873907, ← w873907, inv_mul_cancel_right])).trans (h1.inv _ (p q) _ _ (w677642 (w109143 _ (w538570 q)) w))
    exact (Finset.sum_apply (v481252 μ B) _ _).trans (((π.sum_comp fun q => h (v481252 (o q) (v481252 μ B)) ^ (j + 1)).symm.trans
      (Finset.sum_congr rfl fun q _ => congrArg (· ^ (j + 1)) (e q))).trans (Finset.sum_apply B _ fun q => (h ∘ v481252 (o q)) ^ (j + 1)).symm)
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ ⟨_, mul_mem (w538570 q) v, z, b, (congrArg (v089970 (o q)) e).trans
      (w963817 _ _ z).symm⟩ _ (w677642 (w109143 _ (w538570 q)) w))).trans (zero_pow j.succ_ne_zero)
end w399838.B.w625294
