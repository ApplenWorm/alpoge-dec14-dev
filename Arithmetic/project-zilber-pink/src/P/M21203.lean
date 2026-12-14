import P.M30255
import P.M30728
import P.M12687

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix Complex w581521.w380013 w581521.L w581521.w476069 w581521.w476069.v011509
section
variable {n l : ℕ} {H : w692049.w555103 n l} (σ : Std H) {V W : Submodule ℂ (w295602 n ℂ)} {a : w295602 n ℂ} {i j : Fin n}
theorem w171810 (h : H.wt i = 0) : w111766 H (Pi.single i 1 : w295602 n ℂ) := fun _ e =>
  Pi.single_eq_of_ne (fun c => e (by rw [c, h])) _
theorem w532598 {z : w295602 n ℂ} (h : w111766 H a) (k : w111766 H z) : ad H.L ℂ a *ᵥ z = 0 := funext fun i =>
  show ∑ j, ad H.L ℂ a i j * z j = 0 from Finset.sum_eq_zero fun j _ => by_contra fun e => by
    obtain ⟨c, -, f⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((w559729.w158843 a i j).symm.trans_ne (left_ne_zero_of_mul e))
    obtain ⟨rfl, g⟩ := w866594 (by_contra fun g => left_ne_zero_of_mul f (h c g)) (Int.cast_ne_zero.1 (right_ne_zero_of_mul f))
    exact right_ne_zero_of_mul e (k _ g)
include σ
theorem w686410 (k : Fin l) : ∃ h, w111766 H h ∧ ad H.L ℂ h = diagonal fun a => (H.wt a k : ℂ) := by
  obtain ⟨h, e⟩ := (w951185 σ ℂ).v668078 (w390409 (Pi.single k 1))
  exact ⟨h, fun i c => (w951185 σ ℂ).v928440 (e ▸ w512823 _) c, e.symm.trans (by simp [v201174])⟩
theorem w074208 (st : ∀ h, w111766 H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (i : Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j, H.wt j ≠ H.wt i → b j = 0 := by
  suffices ∀ s : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j ∈ s, H.wt j ≠ H.wt i → b j = 0 from
    (this Finset.univ).imp fun _ => And.imp_right (Exists.imp fun _ h => ⟨h.1, h.2.1, fun j => h.2.2 j (Finset.mem_univ j)⟩)
  refine Finset.induction ⟨1, one_ne_zero, a, m, (one_mul _).symm, fun _ h => (Finset.notMem_empty _ h).elim⟩
    fun j s _ ⟨c, c0, b, w747348, w583709, w462446⟩ => ?_
  by_cases e : H.wt j = H.wt i
  · exact ⟨c, c0, b, w747348, w583709, (Finset.forall_mem_insert _ _ _).2 ⟨fun f => (f e).elim, w462446⟩⟩
  obtain ⟨k, e⟩ := Function.ne_iff.1 e
  obtain ⟨h, h1, h2⟩ := w686410 σ k
  refine ⟨((H.wt i k : ℂ) - H.wt j k) * c, mul_ne_zero (sub_ne_zero.2 (Int.cast_injective.ne e.symm)) c0, _,
    sub_mem (st h h1 b w747348) (V.smul_mem (H.wt j k : ℂ) w747348), ?_, (Finset.forall_mem_insert _ _ _).2 ⟨fun _ => ?_, fun r p q => ?_⟩⟩ <;>
    simp only [h2, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  exacts [by rw [w583709]; ring, sub_self _, by rw [w462446 r p q]; ring]
theorem w972762 (st : ∀ h, w111766 H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (e : a i ≠ 0) (w : H.wt i ≠ 0) :
    Pi.single i 1 ∈ V := by
  obtain ⟨c, c0, b, w747348, w583709, w462446⟩ := w074208 σ st m i
  refine (V.smul_mem_iff (w583709 ▸ mul_ne_zero c0 e : b i ≠ 0)).1 ((congrArg (· ∈ V) (funext fun j => ?_)).mp w747348)
  obtain rfl | d := eq_or_ne j i
  · simp
  · simp [d, w462446 j fun f => d (H.one i j f.symm w).symm]
theorem v777704 (co : ∀ a ∈ V, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ V) (k : ℕ) : ∀ M : Multiset (Fin n), M.card = k →
    (∀ j ∈ M, ∀ a ∈ V, ad H.L ℂ (Pi.single j 1) *ᵥ a ∈ V) → ∀ i, Pi.single i 1 ∈ V → H.wt i + (M.map H.wt).sum ≠ 0 := by
  induction k with
  | zero => intro M c _ i m; simpa [Multiset.card_eq_zero.1 c] using (co _ m i (by simp)).1
  | succ k ih =>
    intro M c st i m e
    obtain ⟨j, o⟩ := w224517 σ i
    obtain ⟨μ, ν, r⟩ := σ.w255345 (co _ m i (by simp)).1 o
    obtain ⟨b, w747348, w583709⟩ : ∃ b ∈ M, H.wt b ⬝ᵥ ν < 0 := by
      by_contra! p
      have := Multiset.sum_induction (0 ≤ · ⬝ᵥ ν) (M.map H.wt) (fun a b p q => add_dotProduct a b ν ▸ add_nonneg p q)
        (by simp) (Multiset.forall_mem_map_iff.2 p)
      simp only [eq_neg_of_add_eq_zero_right e, neg_dotProduct, r.two] at this
      omega
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem w747348
    obtain ⟨d, f⟩ := Function.ne_iff.1 (show ad H.L ℂ (Pi.single b 1) *ᵥ Pi.single i 1 ≠ 0 from fun z => by
      have := r.w162415 (w951185 σ ℂ) (mul_div_cancel₀ (μ : ℂ) two_ne_zero) (w051010 b)
      rw [r.z (w053976 (w051010 b) r.w367541) (.inl (by omega)), w605519 _ (Pi.single b 1), z] at this
      simpa [w583709.ne, r.ne] using congrFun this b)
    refine ih M (by simpa using c) (fun j p => st j (Multiset.mem_cons_of_mem p)) d (co _ (st b w747348 _ m) d f).2 ?_
    rw [H.w779923 b i d (by simpa [w689330] using f), ← e, Multiset.map_cons, Multiset.sum_cons, add_comm (H.wt b), add_assoc]
theorem w502884 (w582664 : ∀ a ∈ W, ∀ b ∈ W, ad H.L ℂ a *ᵥ b ∈ W) (w032096 : ∀ h, w111766 H h → h ∈ W) (ce : ∀ z, w111766 H z →
    (∀ a ∈ W, ∀ b ∈ W, a ⬝ᵥ w825663 H.L ℂ *ᵥ ad H.L ℂ b *ᵥ z = 0) → ∀ a ∈ W, ad H.L ℂ z *ᵥ a = 0) :
    ∃ Λ : v574918 l, ∀ a, a ∈ W ↔ ∀ i, a i ≠ 0 → H.wt i ∈ Λ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℂ (w295602 n ℂ), ∀ v, v ∈ P ↔ ∀ a ∈ W, a ⬝ᵥ w825663 H.L ℂ *ᵥ v = 0 :=
    ⟨(toBilin' (w825663 H.L ℂ)).orthogonal W, fun v => by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, toBilin'_apply']⟩
  have w785456 : ∀ a ∈ W, ∀ v ∈ P, ad H.L ℂ a *ᵥ v ∈ P := fun a m v p => (hP _).2 fun b q => by
    rw [← neg_eq_zero, ← w519622, (hP v).1 p _ (w582664 a m b q)]
  have w333408 : ∀ a ∈ W, ∀ i, a i ≠ 0 → Pi.single i 1 ∈ W := fun a m i e => (eq_or_ne (H.wt i) 0).elim
    (fun w => w032096 _ (w171810 w)) (w972762 σ (fun h c => w582664 h (w032096 h c)) m e)
  have kw : ∀ (R : Type) [CommRing R] i j, H.wt i + H.wt j ≠ 0 → w825663 H.L R i j = 0 := fun R _ i j e => by
    have := w891079 (L := H.L) (R := R) (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one] at this
    exact this.trans (Finset.sum_eq_zero fun a _ => w680974 (S'' := {H.wt i + H.wt j}) (w911262 (S := {H.wt i}) rfl)
      (w911262 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))
  have w593578 : ∀ a ∈ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ P := fun a m i e => by
    refine (and_iff_left_of_imp (w972762 σ (fun h c => w785456 h (w032096 h c)) m e)).2 fun w => ?_
    obtain ⟨c, c0, b, w747348, w583709, w462446⟩ := w074208 σ (fun h c => w785456 h (w032096 h c)) m i
    refine mul_ne_zero c0 e (w583709.symm.trans (congrFun (eq_zero_of_mulVec_eq_zero (v := b) (w951185 σ ℂ).w825663.ne_zero
      (funext fun j => ?_)) i))
    exact (eq_or_ne (H.wt j) 0).elim (fun q => (single_one_dotProduct j _).symm.trans ((hP b).1 w747348 _ (w032096 _ (w171810 q))))
      fun q => show ∑ r, w825663 H.L ℂ j r * b r = 0 from Finset.sum_eq_zero fun r _ => (eq_or_ne (H.wt r) (H.wt i)).elim (fun u => mul_eq_zero_of_left
        (kw ℂ j r (by rwa [u, w, add_zero])) _) fun u => mul_eq_zero_of_right _ (w462446 r u)
  have op : ∀ i j, H.wt i + H.wt j = 0 → Pi.single i 1 ∉ W → Pi.single j 1 ∈ P := fun i j o e => (hP _).2 fun a m => by
    rw [mulVec_single_one]
    exact Finset.sum_eq_zero fun r _ => by_contra fun u => e (H.one i r (add_right_cancel (o.trans (by_contra fun z =>
      right_ne_zero_of_mul u (kw ℂ r j (Ne.symm z))))) (fun w => e (w032096 _ (w171810 w))) ▸ w333408 a m r (left_ne_zero_of_mul u))
  have em : ∀ i, Pi.single i 1 ∈ W → Pi.single i 1 ∉ P := fun i m p => by
    obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), ∀ i, i ∈ R ↔ Pi.single i 1 ∈ W ⊓ P := ⟨Finset.univ.filter
      (Pi.single · 1 ∈ W ⊓ P), fun _ => Finset.mem_filter_univ _⟩
    have c2 : ∀ a ∈ W ⊓ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ W ⊓ P := fun a m i e =>
      ⟨(w593578 a m.2 i e).1, w333408 a m.1 i e, (w593578 a m.2 i e).2⟩
    have s2 : ∀ a ∈ W, ∀ v ∈ W ⊓ P, ad H.L ℂ a *ᵥ v ∈ W ⊓ P := fun a m v p => ⟨w582664 a m v p.1, w785456 a m v p.2⟩
    obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.w794610.w825663) fun j => ∑ r ∈ R, (H.L.c j r r : ℝ)
    have w617143 : ∀ u, u ⬝ᵥ w825663 H.L ℂ *ᵥ v337716 z = ∑ r ∈ R, ad H.L ℂ u r r := fun u => by
      rw [show w825663 H.L ℂ = (w825663 H.L ℝ).map ofReal from (w559729.w367697 ofRealHom).symm, ← w801708, hz]
      simp only [w559729.w158843, dotProduct, v337716, ofReal_sum, ofReal_intCast, Finset.mul_sum]
      exact Finset.sum_comm
    have w020316 : w111766 H z := fun j w => by
      have := congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.w794610.w825663) (a₁ := w071842 H ℝ 0 *ᵥ z) (a₂ := z) (by
        rw [mulVec_mulVec, w095330, ← mulVec_mulVec, hz]
        refine funext fun r => (mulVec_diagonal _ _ r).trans ?_
        split_ifs with q
        exacts [one_mul _, (zero_mul _).trans (Finset.sum_eq_zero fun u _ => Int.cast_eq_zero.2 (by_contra fun f =>
          q (by simpa using H.w779923 _ _ _ f))).symm])) j
      rwa [w071842, mulVec_diagonal, if_neg w, zero_mul, eq_comm] at this
    have w209388 := ce (v337716 z) (fun j w => ofReal_eq_zero.2 (w020316 j w)) fun a p b q => by
      have k : ∀ a, ∀ b ∈ W, ∀ r ∈ R, (ad H.L ℂ a * ad H.L ℂ b) r r = ∑ u ∈ R, ad H.L ℂ a r u * ad H.L ℂ b u r :=
        fun a b q r o => (Finset.sum_subset R.subset_univ fun u _ f => mul_eq_zero_of_right _ (by_contra fun g =>
          f ((hR u).2 (c2 _ (s2 b q _ ((hR r).1 o)) u (by rwa [mulVec_single_one])).2))).symm
      rw [← neg_eq_zero, ← w519622, w617143, w343292]
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_congr rfl (k a b q), Finset.sum_congr rfl (k b a p)]
      rw [Finset.sum_comm]
      simp only [mul_comm, sub_self]
    obtain ⟨τ, e⟩ := σ.v957874 w020316
    have w574720 := (w617143 (v337716 z)).trans (Finset.sum_eq_zero fun r o =>
      congrFun ((mulVec_single_one _ r).symm.trans (w209388 _ ((hR r).1 o).1)) r)
    rw [w891079, w108612, e, v201174, diagonal_map ofReal_zero, diagonal_mul_diagonal, trace_diagonal] at w574720
    norm_cast at w574720
    obtain rfl : z = 0 := σ.w794610.inj (e.trans ((congrArg diagonal (funext fun a =>
      (Finset.sum_mul_self_eq_zero_iff _ _).1 w574720 a (Finset.mem_univ a))).trans diagonal_zero))
    refine v777704 σ c2 _ (R.erase i).1 rfl (fun j o => s2 _ ((hR j).1 (Finset.mem_of_mem_erase o)).1) i ⟨m, p⟩
      ((Finset.add_sum_erase R H.wt ((hR i).2 ⟨m, p⟩)).trans (funext fun k => ?_))
    obtain ⟨h, -, f⟩ := w686410 σ k
    have := w617143 h
    simp only [f, diagonal_apply_eq, show v337716 (0 : w295602 n ℝ) = 0 from rfl, mulVec_zero, dotProduct_zero] at this
    rw [Finset.sum_apply]
    exact_mod_cast this.symm
  refine ⟨.closure (H.wt '' {i | Pi.single i 1 ∈ W}), fun a => ⟨fun m i e => AddSubgroup.subset_closure ⟨i, w333408 a m i e, rfl⟩,
    fun h => ?_⟩⟩
  rw [pi_eq_sum_univ' a]
  refine sum_mem fun i _ => (eq_or_ne (a i) 0).elim (fun e => by rw [e, zero_smul]; exact zero_mem _) fun e =>
    W.smul_mem _ (by_contra fun u => ?_)
  obtain ⟨M, m1, w066881⟩ : ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧ (M.map H.wt).sum = H.wt i := by
    refine AddSubgroup.closure_induction_left (p := fun v _ => ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧
      (M.map H.wt).sum = v) ⟨0, by simp, rfl⟩ ?_ ?_ (h i e) <;> rintro _ ⟨j, o, rfl⟩ _ - ⟨M, m, rfl⟩
    · exact ⟨j ::ₘ M, Multiset.forall_mem_cons.2 ⟨o, m⟩, by simp⟩
    · obtain ⟨r, q⟩ := w224517 σ j
      exact ⟨r ::ₘ M, Multiset.forall_mem_cons.2 ⟨by_contra fun f => em j o (op r j ((add_comm _ _).trans q) f), m⟩, by
        simp [eq_neg_of_add_eq_zero_right q]⟩
  obtain ⟨j, o⟩ := w224517 σ i
  exact v777704 σ w593578 _ M rfl (fun r q => w785456 _ (m1 r q)) j (op i j o u) (by rw [w066881, add_comm, o])
end
variable {D : w063846} {s : w681938} {E : w196953 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {y b : w295602 D.n ℝ}
theorem w380327.w833695 (h : w380327 E S) (m : y ∈ D.X) (e : ad D.L ℝ y *ᵥ b = 0) :
    Module.End.IsSemisimple (toLin' (ad s.H.L ℂ (E *ᵥ v337716 b))) := by
  classical
  generalize hf : toLin' (ad s.H.L ℂ (E *ᵥ v337716 b)) = f
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ((Polynomial.separable_prod_X_sub_C_iff'
    (s := (minpoly ℂ f).roots.toFinset) (f := id)).2 fun _ _ _ _ => id).squarefree (LinearMap.ext fun z => ?_)
  generalize hg : Polynomial.aeval (R := ℂ) f _ = g
  have c : ad D.L ℝ y * ad D.L ℝ b = ad D.L ℝ b * ad D.L ℝ y := sub_eq_zero.1 ((w343292 y b).symm.trans (by rw [e, w611040]))
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (w234091.w634216.w313531 (connectedComponentIn_subset _ _ m).2 (A := ad D.L ℝ b)
    (M := S * LinearMap.toMatrix' g * E) (M' := 0) (by
      linear_combination (norm := (simp only [two_smul]; noncomm_ring)) -(w003932 (L := D.L) b * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) -
        (2 : ℝ) • (w825663 D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c))) fun μ v q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    obtain o | o := eq_or_ne (E *ᵥ v) 0
    · rw [o, map_zero, mulVec_zero]
    have u : Module.End.HasEigenvector f μ (E *ᵥ v) := ⟨Module.End.mem_eigenspace_iff.2 (by
      rw [← hf, toLin'_apply, ← h.w986238, w108612, q, mulVec_smul]), o⟩
    rw [← hg, Module.End.aeval_apply_of_hasEigenvector u, Polynomial.eval_prod, Finset.prod_eq_zero (Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (minpoly.ne_zero_of_finite ℂ f)).2 (Module.End.isRoot_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector u)))) (by simp), zero_smul, mulVec_zero])
  simpa only [← mulVec_mulVec, h.w410163, LinearMap.toMatrix'_mulVec, zero_mulVec, mulVec_zero, LinearMap.zero_apply] using this
theorem tor (w833695 : w476069.w744042) {z : w295602 s.s.N ℂ} (a : Module.End.IsSemisimple (toLin' (ad s.H.L ℂ z)))
    (c : ∀ v, ad s.H.L ℂ z *ᵥ v = 0 → ad s.H.L ℂ (v130047 s) *ᵥ v = 0) : ∃ q ∈ G s.H ⊤ (⊤ : Subring ℂ), w925180 s.H s.μ q ∧
      ∀ v, w111766 s.H (q *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := by
  obtain ⟨n, -, w833695⟩ := w833695 _ _ s.H s.hH.1
  obtain ⟨-, s2, w624511⟩ := w833695 ⊤ ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)⟩
  obtain ⟨n, γ⟩ := w321958 s.hH.1
  replace γ := γ n le_rfl ℂ (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit
  obtain ⟨h, h1, h2⟩ := s2 z a
  rw [w749008 γ.two] at h1
  obtain ⟨-, i, i'⟩ := w790433 s.hH.1 h1
  have hm : w954675 _ h := (w550488 h1).1.2
  have k : ∀ v, w111766 s.H (h *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := fun v d => by
    rw [← one_mulVec (_ *ᵥ v), ← i', ← mulVec_mulVec, hm.w059037, w532598 h2 d, mulVec_zero]
  have u := (hm.mul (w869895 s.μ γ.two.unit)).mul (hm.v308409 i)
  obtain ⟨w, w247127, w187560⟩ := w624511 _ (w553200 s.μ trivial trivial) _ (γ.tor u (w962140 (w962140 i ((w019502 _ _ _).trans (by
    rw [mul_inv_cancel, w880083]))) i') (γ.v062926 u (ext_iff_mulVec.2 fun v => by
      have d := c _ (k (h⁻¹ *ᵥ w071842 s.H ℂ 0 *ᵥ v) (by
        rw [mulVec_mulVec, i, one_mulVec]; exact fun j e => (mulVec_diagonal _ _ j).trans (by rw [if_neg e, zero_mul])))
      rw [v130047, w758509, w559729.w161820.w371642, smul_mulVec, smul_eq_zero_iff_right I_ne_zero] at d
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show s.H.w857491 s.μ γ.two.unit *ᵥ h⁻¹ *ᵥ w071842 s.H ℂ 0 *ᵥ v =
        h⁻¹ *ᵥ w071842 s.H ℂ 0 *ᵥ v from funext fun j => (mulVec_diagonal _ _ j).trans ((mul_eq_zero.1 ((mulVec_diagonal _ _ j).symm.trans
          (congrFun d j))).elim (fun e => by rw [Int.cast_eq_zero.1 e, _root_.zpow_zero, Units.val_one, one_mul])
            fun e => by rw [e, mul_zero]), mulVec_mulVec, i, one_mulVec])) fun _ => trivial) h h1 (by
    rw [mul_assoc, i', mul_one])
  obtain ⟨w850106, j, j'⟩ := w790433 s.hH.1 w247127.1
  obtain ⟨-, ω, o, -⟩ := γ.w049119 w247127
  refine ⟨w⁻¹ * h, mul_mem w850106 h1, fun a b d => ?_, fun v d => k v fun a e => ?_⟩
  · have := Matrix.ext_iff.2 (show w⁻¹ * h * s.H.w857491 s.μ γ.two.unit = s.H.w857491 s.μ γ.two.unit * (w⁻¹ * h) by
      rw [← one_mul (_ * (_ * h)), ← j', mul_assoc _ w, ← mul_assoc w, w187560, mul_assoc _ w, ← mul_assoc w, j, one_mul,
        mul_assoc _ _ h, i', mul_one, mul_assoc]) a b
    rw [w692049.w555103.w857491, mul_diagonal, diagonal_mul, mul_comm, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun f => d.ne' (zpow_right_injective₀ (a := (2 : ℝ)) two_pos
      (by norm_num) (by simpa using congrArg norm f))
  · rw [← one_mul h, ← j, mul_assoc, ← mulVec_mulVec]
    exact show ∑ b, w a b * ((w⁻¹ * h) *ᵥ v) b = 0 from Finset.sum_eq_zero fun b _ => (eq_or_ne (s.H.wt b) 0).elim (fun f => mul_eq_zero_of_left
      (o a b (by rwa [f, map_zero])) _) fun f => mul_eq_zero_of_right _ (d b f)
theorem w429533 (w833695 : w476069.w744042) : w144233 := fun D s E y p U t g => by
  obtain ⟨n, l, f, e, -⟩ := w883369 p
  have a := (w113447 s).v480196.w107602 l
  have k : ex s.H n ∈ G s.H ⊤ (⊤ : Subring ℂ) := v011509.w828747 ((w340474 (ν := s.μ) (w951185 s.hH.1 ℂ)).2 ⟨a.1.2, by
    have : ad s.H.L ℂ n ∈ w476069.w681938 s.H ℂ (v836415 (⊤ : v574918 s.l) s.μ 0) := w257354 fun i c => by_contra fun d => c ⟨trivial, by
      have := (l i d).1; rw [dotProduct_neg] at this; omega⟩
    rw [ex, add_assoc, add_sub_cancel_left, pow_two]
    exact add_mem this (Submodule.smul_mem _ _ (w680974 this this fun v c w d => ⟨trivial, by
      rw [add_dotProduct]; exact add_pos c.2 d.2⟩))⟩)
  have f' := w559729.v165967 f (w559729.w433939 a)
  have p₁ := w020202 p (w559729.w860305 a).1 f'
  obtain ⟨m, ⟨S, h⟩, -⟩ := w106151.1 p₁
  obtain ⟨b, w747348, w583709, w462446⟩ := v392561 g
  obtain ⟨q, w087246, w105579, w358612⟩ := tor w833695 (h.w833695 m w583709) fun v c => by
    rw [← one_mulVec (v130047 s), ← nonsing_inv_mul _ (w559729.w433939 a), ← mulVec_mulVec, e, mulVec_mulVec, ← h.w410163 v, ← h.w986238]
    exact (congrArg _ (w462446 _ (by rw [h.as, c, mulVec_zero])).2).trans (mulVec_zero _)
  have i := (w790433 s.hH.1 w087246).2.1
  have h' := h.v905798 (w550488 w087246).1.2 i
  have c : ∀ z, w111766 s.H z → (S * q⁻¹) *ᵥ z ∈ v015092 U := fun z c => (w462446 _ (by
    rw [← mulVec_mulVec, h.as, w358612 _ (by rwa [mulVec_mulVec, i, one_mulVec]), mulVec_zero])).1
  have p₂ := w020202 p₁ (w550488 w087246).1 w105579
  rw [← Matrix.mul_assoc] at h' p₂
  refine ⟨_, mul_mem w087246 (w790433 s.hH.1 k).1, w559729.w318516 w105579 f', (fun (F : w196953 s D) T (h' : w380327 F T) (p₂ : v071449 s F 0 y)
    (c : ∀ z, w111766 s.H z → T *ᵥ z ∈ v015092 U) => show ∃ Λ, w242892 s U t y Λ F from ?_) _ _ h' p₂ c⟩
  have u : ∀ v ∈ v015092 U, F *ᵥ v ∈ (w259781 U t y).map F.mulVecLin := fun v c => ⟨v, w472515.2 (w688303 g c), rfl⟩
  obtain ⟨Λ, hΛ⟩ := w502884 s.hH.1 (W := (w259781 U t y).map F.mulVecLin) (by
    rintro _ ⟨a, c, rfl⟩ _ ⟨b, d, rfl⟩; exact ⟨_, w228163 g c d, h'.w986238 a b⟩) (fun z d => h'.w410163 z ▸ u _ (c z d)) (by
      rintro z d o _ ⟨a, r, rfl⟩
      rw [mulVecLin_apply, ← h'.w410163 z, ← h'.w986238, w378927 g (c z d) (fun v w => w608328 (w115923 g.1) (w121806 (mulVecLin _) (fun x j =>
        (congrArg (· ∈ v015092 U) (v783488.w851393.w362187 _ x)).mpr (w021289 (w383338 g.1.2.1 _ (w663332 w) x j))) (c z d)) fun v' w' => ?_)
          (w270711.1 r).1, mulVec_zero]
      rw [h'.as, ← o _ (u _ (w021289 (w663332 w'))) _ (u _ (w021289 (w663332 w))), w891079, w891079, (ext_iff_mulVec.2 fun x => by
        rw [h'.w537118, ← mulVec_mulVec, ← mulVec_mulVec] : ad D.L ℂ (T *ᵥ _) = T * ad s.H.L ℂ _ * F), ← Matrix.mul_assoc,
        trace_mul_comm]
      exact congrArg trace (ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, h'.w986238, h'.w410163]))
  exact ⟨Λ, g, p₂, Set.ext fun z => Iff.trans (exists_congr fun _ => and_congr_left' w472515.symm) (hΛ z)⟩

end w581521.w438664.Q
