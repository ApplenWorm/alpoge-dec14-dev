import P.M10720
import P.M86749

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w252491
open Matrix Finset w581521.L w581521.LT w581521.w209888.R w896752
open w926680 (w871141)
variable {n : ℕ} {L : w148367 n} {T S : Submodule ℂ (w295602 n ℂ)} (R : w288919 L T) {a y : w295602 n ℂ} {e w M : w427199 n ℂ}

theorem w044465 (j : Fin R.m) (y : w295602 n ℂ) : ∃ t : ℂ, t • R.z j = R.π j *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
theorem w025120 (h : a ∈ T) (j : Fin R.m) (y : w295602 n ℂ) : R.π j *ᵥ w059037 L a y = R.α j a • R.π j *ᵥ y := by
  rw [w059037, w780812 R h, mulVec_sum, sum_eq_single j (fun k _ d => ?_) (by simp)]
  · obtain ⟨t, e⟩ := w044465 R j y
    rw [← e, mulVec_smul, mulVec_smul, (R.w314679 j).2.1]
  · obtain ⟨t, e⟩ := w044465 R k y
    rw [← e, mulVec_smul, mulVec_smul, (R.w314679 k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem v150566 (j : Fin R.m) : R.α j (ad L ℂ (R.z j) *ᵥ R.z (R.w571971 j)) = 2 := ((R.co j).2.2 j).1.trans (by rw [(R.co j).2.1]; norm_num)
theorem w325165 (h : ∀ j, R.π j *ᵥ y = 0) : y ∈ T := by simpa [h] using (R.dec y).1
include R in
theorem w510844 (h : ∀ s ∈ T, w059037 L s y = 0) : y ∈ T := w325165 R fun j => by
  have := w025120 R (R.co j).1 j y
  rw [h _ (R.co j).1, mulVec_zero, v150566] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
theorem w905124 (j : Fin R.m) : R.z j ∉ T := fun m => (R.w314679 j).1 ((R.w314679 j).2.1.symm.trans ((R.w314679 j).2.2.2 _ m))
theorem v532100 {i : Fin R.m} (h : ∀ s ∈ T, w059037 L s y = R.α i s • y) : y = R.π i *ᵥ y := by
  have k : ∀ j, j ≠ i → R.π j *ᵥ y = 0 := fun j d => by_contra fun z => d (R.inj _ _ fun s m => smul_left_injective ℂ z
    ((w025120 R m j y).symm.trans (by rw [h s m, mulVec_smul])))
  have := (h _ (R.co i).1).symm.trans (w780812 R (R.co i).1 y)
  rw [sum_eq_single i (fun j _ d => by rw [k j d, smul_zero]) (by simp), v150566] at this
  exact smul_right_injective _ two_ne_zero this
theorem v252668 (i : M * M = M) (c : ∀ s ∈ T, ∀ x, M *ᵥ w059037 L s x = w059037 L s (M *ᵥ x)) (j : Fin R.m) :
    M *ᵥ R.z j = R.z j ∨ M *ᵥ R.z j = 0 := by
  obtain ⟨t, k⟩ := w044465 R j (M *ᵥ R.z j)
  rw [← v532100 R fun s m => by rw [← c s m, w059037, ((R.w648953 s m).2 j).1, mulVec_smul]] at k
  have := congrArg (M *ᵥ ·) k
  simp only [mulVec_smul, mulVec_mulVec, i] at this
  by_cases z : M *ᵥ R.z j = 0
  · exact Or.inr z
  · rw [smul_left_injective ℂ z (this.trans (one_smul _ _).symm), one_smul] at k
    exact Or.inl k.symm
include R in
theorem w658816 (h : a ∈ T) (t : ⨆ i : ℤ, wt L a i = ⊤) : ∃ c, w873665 L c a := by
  have k : ∀ j, ∃ k : ℤ, R.α j a = k := fun j => by_contra fun d => (R.w314679 j).1 ((R.w314679 j).2.1.symm.trans
    ((t.ge.trans (iSup_le fun i y m => (w260860 R h m j).resolve_right fun e => d ⟨i, e⟩) :
      _ ≤ LinearMap.ker (R.π j).mulVecLin) trivial))
  choose k hk using k
  refine ⟨∑ j, (k j).natAbs, top_unique fun y _ => ?_⟩
  rw [← sub_add_cancel y (∑ j, R.π j *ᵥ y)]
  refine add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by constructor <;> omega) (w719129.2 (by
    rw [(R.w648953 a h).1 _ (R.dec y).1, Int.cast_zero, zero_smul])))) (sum_mem fun j _ => Submodule.mem_iSup_of_mem (k j)
      (Submodule.mem_iSup_of_mem ?_ (w719129.2 ?_)))
  · have := single_le_sum (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    constructor <;> omega
  · obtain ⟨t, e⟩ := w044465 R j y
    rw [← e, mulVec_smul, ((R.w648953 a h).2 j).1, hk, smul_comm]
theorem w615239 (h : ad L ℂ a ^ 3 = ad L ℂ a) : w873665 L 1 a := top_unique fun y _ => by
  have k : ad L ℂ a *ᵥ ad L ℂ a *ᵥ ad L ℂ a *ᵥ y = ad L ℂ a *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', h]
  have m : ∀ (i : ℤ) x, |i| ≤ 1 → ad L ℂ a *ᵥ x = (i : ℂ) • x → x ∈ ⨆ i ∈ Set.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), wt L a i := fun i x p q =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (abs_le.1 p) (w719129.2 q))
  rw [show y = (y - ad L ℂ a *ᵥ ad L ℂ a *ᵥ y) + (2 : ℂ)⁻¹ • ((ad L ℂ a *ᵥ ad L ℂ a *ᵥ y + ad L ℂ a *ᵥ y) +
    (ad L ℂ a *ᵥ ad L ℂ a *ᵥ y - ad L ℂ a *ᵥ y)) by module]
  exact add_mem (m 0 _ (by simp) (by rw [mulVec_sub, k]; simp)) (Submodule.smul_mem _ _ (add_mem
    (m 1 _ (by simp) (by rw [mulVec_add, k, add_comm, Int.cast_one, one_smul]))
    (m (-1) _ (by simp) (by rw [mulVec_sub, k, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]))))
theorem v939934 {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a b : w295602 n ℂ) : v027078 L (k.1 *ᵥ a) b = v027078 L a (k⁻¹.1 *ᵥ b) := w486892.1 (by
  rw [← w954675.w825663 (show w954675 L k.1 from g.1.1) k.mul_inv, mul_assoc _ k.1, k.mul_inv, mul_one, w954675.w825663 (show w954675 L k.1 from g.1.1) k.mul_inv]) a b
theorem w128007 (s : w496833 L S) (i : ∀ a, w *ᵥ w *ᵥ a = a) (o : ∀ a b, v027078 L (w *ᵥ a) b = v027078 L a (w *ᵥ b)) {f : w295602 n ℂ →+ w295602 n ℂ}
    {f' : w295602 n ℂ → w295602 n ℂ} (k : ∀ a b, v027078 L a (f' b) = 0 → v027078 L (f a) b = 0) (p : ∀ b, w *ᵥ b = b → w *ᵥ f b = f b)
    (p' : ∀ b, w *ᵥ b = b → w *ᵥ f' b = f' b) (a : w295602 n ℂ) : w *ᵥ f a = f (w *ᵥ a) := by
  have q : ∀ b, w *ᵥ (b + w *ᵥ b) = b + w *ᵥ b := fun b => by rw [mulVec_add, i, add_comm]
  have h1 := p _ (q a)
  have h2 : f (a - w *ᵥ a) + w *ᵥ f (a - w *ᵥ a) = 0 := s.v253188 fun b => by
    have := k (a - w *ᵥ a) (b + w *ᵥ b) ((sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((o a _).trans (by rw [p' _ (q b)])).symm))
    rwa [v027078, add_dotProduct, show (w *ᵥ _) ⬝ᵥ _ = _ from o _ b, ← dotProduct_add, ← mulVec_add]
  rw [map_add, mulVec_add] at h1
  rw [map_sub, mulVec_sub] at h2
  linear_combination (norm := module) (2 : ℂ)⁻¹ • (h1 + h2)
theorem v959090 (h : w609625 L S e) (s : w496833 L S) {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a0 : a ≠ 0) (a1 : e *ᵥ a = a) (f : k.1 *ᵥ a = a)
    (m : ∀ x b, e *ᵥ b = b → e *ᵥ w059037 L (k.1 *ᵥ e *ᵥ x) b = w059037 L (k.1 *ᵥ e *ᵥ x) b) (b : w295602 n ℂ) :
    e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b :=
  h.min (LinearMap.eqLocus (e.mulVecLin ∘ₗ k.1.mulVecLin) k.1.mulVecLin) (fun x u b v r => by
    change e *ᵥ k.1 *ᵥ _ = k.1 *ᵥ _
    rw [h.v089970 s (s.sub x u) r, w059037, w954675.w059037 (show w954675 L k.1 from g.1.1)]
    exact m x _ v) a (by change e *ᵥ k.1 *ᵥ a = k.1 *ᵥ a; rw [f, a1]) a1 a0 b
theorem w613361 {m m' : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin m') (Fin n) ℚ} (h : ∀ b, A *ᵥ b = 0 → B *ᵥ b = 0)
    (k : w871141 A *ᵥ y = 0) : w871141 B *ᵥ y = 0 :=
  w210872 (W := LinearMap.ker A.mulVecLin) (V := ⊥) (fun b m => (w342161 B b).trans (by rw [h b m, map_zero])) y
    (w101330.2 fun φ => funext fun i => by
      simpa [w871141, mulVec, dotProduct, map_sum, ← Rat.smul_def] using congrArg φ (congrFun k i))
theorem w475653 {D : w063846} {ω : w427199 D.n ℂ} (h : ω ∈ w481399 D.L ℂ) : ω ∈ Submodule.span ℂ (w871141 '' W.w137743 D) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  rw [show ω = ∑ b ∈ univ.biUnion fun p : _ × _ => (B.repr (ω p.1 p.2)).support, B b • w871141 (ω.map (B.coord b)) from ext fun i j => by
    rw [← B.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (subset_biUnion_of_mem (fun p : _ × _ => (B.repr (ω p.1 p.2)).support) (mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
    exact sum_congr rfl fun b _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun x => ext fun i j => ?_, rfl⟩)
  have := congrArg (B.coord b) (congrFun₂ (h (w512442 _ x)) i j)
  simp only [w953561, mul_apply, map_apply, map_sum, ← Algebra.smul_def, mul_comm (ω _ _), map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (B.coord b _)] using this

end w581521.w608183.w252491
