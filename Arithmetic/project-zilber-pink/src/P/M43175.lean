import P.M41664

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : w719592 r} {s : Finset (w719592 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem w744000 {π : ℤ} {p : s} : p ∈ w938593 s I π ↔ Even (w875373 I p.1 + π) := by simp [w938593]
theorem w727561 (π : ℤ) : w514042 (w938593 s I π) = diagonal fun p : s => -(-1 : ℂ) ^ (w875373 I p.1 + π) := congrArg _ (funext fun p => by
  simp only [w744000]
  split_ifs with h
  exacts [by rw [h.neg_one_zpow], by rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_neg]])
theorem w598464 (π : ℤ) : w514042 (w938593 s I π) * w248530 A ϖ s col v = (-1 : ℂ) ^ w875373 I v • (w248530 A ϖ s col v * w514042 (w938593 s I π)) := by
  rw [w727561, ← Matrix.mul_smul, ← diagonal_smul]
  refine v608009 fun p q e => ?_
  rw [Pi.smul_apply, e, w225935, smul_eq_mul, mul_neg, ← zpow_add₀ (by norm_num)]
  exact congrArg _ (v551004 ⟨-w875373 I v, by ring⟩)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι)
theorem w352645 : w514042 U * w514042 U = 1 := by
  rw [w514042, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun p => by split_ifs <;> simp)
theorem w556586 : (w514042 U)ᴴ = w514042 U := by
  rw [w514042, diagonal_conjTranspose]
  exact congrArg _ (funext fun p => by simp [apply_ite star])
theorem w552056 {C : w892880 ι} (h : v424999 U * C = C * v424999 U) {p q : ι} (n : C p q ≠ 0) : p ∈ U ↔ q ∈ U := by
  have := congrFun₂ h p q
  simp only [v424999, diagonal_mul, mul_diagonal] at this
  grind
end
theorem w295487 {C : w892880 s} (a : ∀ v, w816339 A I v → C * w248530 A ϖ s col v = w248530 A ϖ s col v * C)
    (b : ∀ i ∈ I, C * w035300 A ϖ s (Pi.single i 1) = w035300 A ϖ s (Pi.single i 1) * C) : w145145 (v817012 A ϖ s col I) C := fun _ m =>
  sub_eq_zero.1 (w954509 (W := ⊥) m (fun v h => sub_eq_zero.2 (a v h)) fun v h => sub_eq_zero.2 (b v h))
theorem w312179 (π : ℤ) : w145145 (v817012 A ϖ s col I) (v424999 (w938593 s I π)) :=
  w295487 (fun _ h => v608009 fun p q e => by simp only [w744000, e, w225935, h.w875373, add_zero]) fun _ _ => w396367 _ _
theorem w945789 (E : IntermediateField ℚ ℂ) : w853093 E (w248530 A ϖ s col v) := fun p q => by
  rw [w248530, of_apply]
  split_ifs
  exacts [zpow_mem (neg_mem (one_mem _)) _, zero_mem _]
theorem w745028 : (w248530 A ϖ s col v)ᴴ = (w248530 A ϖ s col v)ᵀ := Matrix.ext fun p q => by simp [w248530, v458770, apply_ite star]
theorem w596053 {η : Fin r → ℂ} (n : ∀ i, η i ≠ 0) : (diagonal fun p : s => ∏ i, η i ^ p.1 i) * (w248530 A ϖ s col v)ᵀ =
    (∏ i, η i ^ v i) • ((w248530 A ϖ s col v)ᵀ * diagonal fun p : s => ∏ i, η i ^ p.1 i) := by
  refine transpose_injective ?_
  rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.smul_mul, ← diagonal_smul]
  exact (v608009 fun p q e => by simp [e, zpow_add₀ (n _), prod_mul_distrib, mul_comm]).symm
theorem w678752 (μ : w719592 r) : w248530 A ϖ s col v * v201174 (fun p : s => p.1 ⬝ᵥ μ) - v201174 (fun p : s => p.1 ⬝ᵥ μ) * w248530 A ϖ s col v =
    (v ⬝ᵥ μ) • w248530 A ϖ s col v := by
  rw [← neg_sub, w399664 (c := -(v ⬝ᵥ μ)) fun p q e => by simp [e]]
  simp [← Int.cast_smul_eq_zsmul ℂ]
theorem w600245 {μ : w719592 r} (a : |v ⬝ᵥ μ| ≤ 1) (b : v ⬝ᵥ μ ≠ 0) : w728383 (fun p : s => p.1 ⬝ᵥ μ) (w248530 A ϖ s col v) := fun p q n => by
  simp only [(ite_ne_right_iff.1 n).1, add_dotProduct, add_sub_cancel_left]
  rw [← sq_abs, le_antisymm a (Int.one_le_abs b), one_pow]
theorem w921015 {μ : w719592 r} {Z : w892880 s} (m : Z ∈ v817012 A ϖ s col I) (h : w728383 (fun p : s => p.1 ⬝ᵥ μ) Z) {p q : s} (n : Z p q ≠ 0) :
    (q.1 - p.1) ⬝ᵥ μ ≠ 0 ∧ q.1 - p.1 ≠ 0 ∧ w816339 A I (q.1 - p.1) := by
  have a : (q.1 - p.1) ⬝ᵥ μ ≠ 0 := fun z => by simpa [← sub_dotProduct, z] using h p q n
  have b : q.1 - p.1 ≠ 0 := fun z => a (by rw [z, zero_dotProduct])
  exact ⟨a, b, ((rep m).1 p q n).resolve_left b⟩

namespace w977970
variable (w : w977970 A ϖ s col)
include w
theorem w743703 {C : w892880 s} (h : C * w035300 A ϖ s (Pi.single i 1) = w035300 A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) :
    wt A ϖ p i = wt A ϖ q i ∧ (A *ᵥ (q.1 - p.1)) i = 0 := by
  have := w983612 h n
  exact ⟨by simpa using this, by simpa using (w.v489123 p q).symm.trans (sub_eq_zero.2 this)⟩
theorem w839333 {C : w892880 s} (h : ∀ i, C * w035300 A ϖ s (Pi.single i 1) = w035300 A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) : q = p :=
  Subtype.ext (sub_eq_zero.1 (w.w999366 (I := univ) (by simp) fun i _ => (w.w743703 (h i) n).2))
theorem w395834 (c : v542655 A I) {μ x : w719592 r} (a : ∃ j ∈ I, μ j ≠ 0) (h : ∀ v, w816339 A I v → v ⬝ᵥ μ ≠ 0 → v ⬝ᵥ x = 0) : ∀ j ∈ I, x j = 0 := by
  classical
  have w785338 : ∀ i ∈ I, ∀ v, w816339 A I v → w816339 A I (v + Pi.single i (-(A *ᵥ v) i)) := fun i m v b => w.w412464 m b.2 (by rw [b.1]; ring)
  have k := (c.2 {i ∈ I | ∃ v, w816339 A I v ∧ v ⬝ᵥ μ ≠ 0 ∧ (A *ᵥ v) i ≠ 0} (filter_subset _ _) (a.imp fun j b => mem_filter.2
    ⟨b.1, _, w.w093693 b.1, by simpa using b.2, by simp [w.two]⟩) fun i b j m z => by
      obtain ⟨b, v, w747348, w583709, w462446⟩ := mem_filter.1 b
      rw [← congrFun₂ w.sym i j, transpose_apply] at z
      refine mem_filter.2 ⟨m, ?_⟩
      by_cases e : μ i = 0
      · by_cases q : (A *ᵥ v) j = 0
        exacts [⟨_, w785338 i b v w747348, by simpa [e] using w583709, by simp [mulVec_add, q, z, w462446]⟩, ⟨v, w747348, w583709, q⟩]
      · exact ⟨_, w.w093693 b, by simpa using e, by simpa using z⟩).ge
  intro j m
  obtain ⟨-, v, w747348, w583709, w462446⟩ := mem_filter.1 (k m)
  by_cases e : μ j = 0
  · simpa [h v w747348 w583709, w462446] using h _ (w785338 j m v w747348) (by simpa [e] using w583709)
  · simpa using h _ (w.w093693 m) (by simpa using e)
theorem v870094 (c : v542655 A I) {d : s → ℂ} (h : w145145 (v817012 A ϖ s col I) (diagonal d)) (a : i ∈ I)
    (z : ∑ p : s, (if wt A ϖ p i = 1 then d p else 0) = 0) : ∀ X ∈ v817012 A ϖ s col I, (X * X * diagonal d).trace = 0 := by
  let W := v817012 A ϖ s col I ⊓ ⨅ Z ∈ v817012 A ϖ s col I, LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (Z * diagonal d))
  have w487940 : ∀ X, X ∈ W ↔ X ∈ v817012 A ϖ s col I ∧ ∀ Z ∈ v817012 A ϖ s col I, (X * (Z * diagonal d)).trace = 0 := by simp [W, mul_assoc]
  refine fun X m => mul_assoc X X _ ▸ ((w487940 X).1 ((((w.w942729 c).min W inf_le_left fun Y b X m => ?_).resolve_left
    fun e => w.w205532 i (transpose_eq_zero.1 (e.le ((w487940 _).2 ⟨w.w764670 (w.w093693 a), fun Z m => ?_⟩)))).ge m)).2 X m
  · refine (w487940 _).2 ⟨w.v056009 Y b X m.1, fun Z k => ?_⟩
    have := ((w487940 X).1 m).2 _ (w.v056009 Z k Y b)
    simp only [sub_mul, mul_sub, trace_sub, mul_assoc, trace_mul_comm Y, h Y b] at this ⊢
    exact this
  obtain ⟨t, e⟩ := (rep m).2.2 (Pi.single i 1) (by simp)
  have : ((w248530 A ϖ s col (Pi.single i 1))ᵀ * (Z * diagonal d)).trace =
      ((w248530 A ϖ s col (Pi.single i 1))ᵀ * (t • w248530 A ϖ s col (Pi.single i 1) * diagonal d)).trace := by
    simp only [← e, trace, Matrix.diag, mul_apply (M := _ᵀ), mul_diagonal, transpose_apply, w.w101976, of_apply, sub_eq_iff_eq_add']
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [this, Matrix.smul_mul, Matrix.mul_smul, ← h _ (w598701 (w.w093693 a)), trace_smul, trace_mul_comm, mul_assoc,
    (w.w695273 (w.w093693 a)).1]
  simp [v424999, z, -univ_eq_attach]
end w977970

theorem v836415 : w249175 := by
  intro r A ϖ s col E η μ w hη w236842
  have w954675 := fun I i (a : i ∈ I) => w838024 (A := A) (ϖ := ϖ) (s := s) (col := col) (w.w093693 a).2
  have w512593 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  refine ⟨w.w942729 w.con, fun C h => ⟨C ⟨0, w.z.1⟩ ⟨0, w.z.1⟩, ?_⟩, fun U C h => w337623 fun p q n => by
    rw [w.w839333 (fun i => h _ (w954675 _ i (mem_univ i)) (w396367 _ _)) n], fun I I' β t i π => ⟨?_, fun o a X m => ?_⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, C = diagonal d := ⟨_, (IsDiag.diagonal_diag fun p q n => by_contra fun z =>
      n (w.w839333 (fun i => h _ (w954675 _ i (mem_univ i))) z).symm).symm⟩
    rw [smul_one_eq_diagonal, diagonal_apply_eq]
    refine congrArg _ (funext fun p => w.v777704 (P := fun m => ∀ a, d ⟨m, a⟩ = d ⟨0, w.z.1⟩) (fun _ => rfl) (fun m a i _ k b => ?_) _ p.2 _)
    have := congrFun₂ (h _ (w598701 (w.w093693 (mem_univ i)))) ⟨m, a⟩ ⟨_, b⟩
    rw [diagonal_mul, mul_diagonal, w.w101976, if_pos rfl, mul_one, one_mul] at this
    exact this ▸ k a
  swap
  · have c : ∀ (P : w719592 r → Prop) [DecidablePred P], (#{m ∈ s | P m} : ℂ) = ∑ p : s, if P p then 1 else 0 := fun P _ => by
      rw [sum_coe_sort s fun m => if P m then (1 : ℂ) else 0, sum_boole]
    generalize e : (#{m ∈ s | wt A ϖ m o = 1} : ℂ) = N
    generalize e' : (#{m ∈ s | Even (w875373 (I' i) m + π) ∧ wt A ϖ m o = 1} : ℂ) = N'
    have k : diagonal (fun p => N * (if p ∈ w938593 s (I' i) π then 1 else 0) - N') = N • v424999 (w938593 s (I' i) π) - N' • 1 := by
      rw [v424999, ← diagonal_smul, smul_one_eq_diagonal, diagonal_sub]; rfl
    have := w.v870094 (d := fun p => N * (if p ∈ w938593 s (I' i) π then 1 else 0) - N') (t.sub i).2
      (fun X m => by rw [k]; simp [sub_mul, mul_sub, w312179 π X m]) a (by
      refine Eq.trans ?_ (sub_eq_zero.2 (mul_comm N N'))
      nth_rw 2 [← e']
      nth_rw 3 [← e]
      rw [c, c, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [w744000]; grind) X m
    rw [k] at this
    simpa [mul_sub, sub_eq_zero, mul_comm] using this
  obtain ⟨le, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, nd⟩ := t.nd i
  have w735378 : w853093 E (w514042 (w938593 s (I' i) π)) := fun p q => by
    rw [w514042, diagonal_apply]
    split_ifs
    exacts [neg_mem (one_mem _), one_mem _, zero_mem _]
  have w627172 : ∀ d, w514042 (w938593 s (I' i) π) * diagonal d * w514042 (w938593 s (I' i) π) = diagonal d := fun d => by
    rw [show w514042 _ * diagonal d = _ from w396367 _ _, mul_assoc]
    exact (congrArg _ (w352645 _)).trans (mul_one _)
  refine ⟨⟨⟨w352645 _, w735378, w735378, by rw [w556586, w627172]⟩, fun _ => w396367 _ _, fun X m => and_self_iff.2 (w757164 (P := .comap
    (LinearMap.mulRight ℂ (w514042 (w938593 s (I' i) π)) ∘ₗ LinearMap.mulLeft ℂ (w514042 (w938593 s (I' i) π))) (v817012 A ϖ s col I)) (fun v a => ?_)
      (fun j a => (congrArg (· ∈ v817012 A ϖ s col I) (w627172 _)).mpr (w954675 _ j a)) m)⟩,
    ⟨w.w942729 cn, w757164 (fun v a => w598701 (a.mono le)) fun j a => w954675 _ j (le a), w312179 π⟩, fun τ X m pp c => w437290 m fun p q n => ?_,
    ⟨σ, fun W lw h Z m => ?_⟩, ?_⟩
  · show w514042 _ * w248530 A ϖ s col v * w514042 _ ∈ v817012 A ϖ s col I
    rw [w598464, Matrix.smul_mul, mul_assoc, w352645, mul_one]
    exact Submodule.smul_mem _ _ (w598701 a)
  · obtain ⟨a1, a2, a3⟩ := w921015 m pp n
    have := w552056 _ c n
    rw [w744000, w744000, ← sub_add_cancel q.1 p.1, w225935] at this
    exact ⟨a2, w598701 (t.w499190 i _ _ ⟨τ, rfl⟩ a3 a1 (by grind))⟩
  · convert comp (𝒟 := (fun v (p : s) => v ⬝ᵥ wt A ϖ p.1) '' {v | w816339 A (I' i) v ∧ v ⬝ᵥ μ σ ≠ 0}) (Set.forall_mem_image.2 fun v a => ?_) m
      (fun p q => -((q.1 - p.1) ⬝ᵥ μ σ : ℤ)) fun p q p' q' n n' k => ?_ using 1
    · ext p q
      simp [v201174]; ring
    · have b := w600245 (A := A) (ϖ := ϖ) (s := s) (col := col) (w236842 σ v (a.1.mono (subset_univ _))) a.2
      exact (congrArg (v568754 · W) (w.w607346 a.1)).mp ((h _ (w598701 a.1) b).w059037 (h _ (w.w764670 a.1) fun p q n => by rw [← b q p n]; ring))
    · rw [nd _ _ ((rep (lw m)).1 p q n) ((rep (lw m)).1 p' q' n') fun j a => sub_eq_zero.1 (w.w395834 cn m0 (x := A *ᵥ _ - A *ᵥ _)
        (fun v b c => by rw [dotProduct_sub, ← w.v489123, ← w.v489123]; exact sub_eq_zero.2 (k _ ⟨v, ⟨b, c⟩, rfl⟩)) j a)]
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.w093693 (g1 a)
  refine ⟨_, A.submatrix g g, fun a => w248530 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.w205532 _, w945789 E, ?_, fun τ => by rw [w678752, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.v056009, fun a => w.v540313.1.2 _ (g1 a)⟩,
    fun W h => w.v540313.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [w745028, w596053 w512593, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [w512593]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.w059037 (re a) (re b).v480196 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.w060009, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.w607346 (re b), w.w679305, w.v426578, Int.cast_smul_eq_zsmul]
    simp

end w581521.w441269
