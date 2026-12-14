module

public import P.M05498

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
namespace w674267
variable {A : v746865} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def v463352 (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, v639631 e S = S'

theorem w884040 {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : v639631 e S = S' :=
  w208474 fun x => (w805911 e S x).trans (h x)

theorem w184123 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : v639631 e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, w805911]

theorem v463352.v419109 (S : A.M.Sub ι) : v463352 S S := ⟨.refl ι, w884040 _ fun _ => Iff.rfl⟩

theorem v463352.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : v463352 S S') : v463352 S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, w884040 _ fun x => ?_⟩
  rw [← w184123 h]
  simp

theorem v463352.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : v463352 S S') (h' : v463352 S' S'') :
    v463352 S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', w884040 _ fun x => ?_⟩
  rw [← w184123 h', ← w184123 h]
  rfl

theorem v463352.w550236 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : v463352 S S') (h' : v463352 T T') :
    v463352 (w550236 S T) (w550236 S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', w884040 _ fun x => ?_⟩
  rw [w081799, w081799, ← w184123 h', ← w184123 h]
  rfl

theorem v463352.w427422 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : v463352 S S') (n : ℕ) : v463352 (w427422 n S) (w427422 n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), w884040 _ fun x => ?_⟩
  rw [v089462, v089462]
  refine forall_congr' fun j => ?_
  rw [← w184123 h]
  rfl

theorem w182462 (S : A.M.Sub ι) (T : A.M.Sub κ) : v463352 (w550236 S T) (w550236 T S) :=
  ⟨Equiv.sumComm ι κ, w884040 _ fun x => by rw [w081799, w081799, and_comm]; rfl⟩

theorem w077104 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    v463352 (w550236 (w550236 S T) V) (w550236 S (w550236 T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, w884040 _ fun x => by simp only [w081799, and_assoc]; rfl⟩

theorem w394133 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : v463352 (w550236 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, w884040 _ fun x => ?_⟩
  rw [w081799, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem w832338 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    v463352 (w427422 n (w550236 S T)) (w550236 (w427422 n S) (w427422 n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, w884040 _ fun x => by simp only [w081799, v089462, forall_and]; rfl⟩

theorem w259591 (n : ℕ) (U : ι → A.M.Sub Unit) :
    w427422 n (w904492.w264436 U) = w904492.w264436 fun p : ι × Fin n => U p.1 :=
  w208474 fun x => by
    simp only [v089462, w380618, Prod.forall]
    exact forall_comm

theorem w645748 (m n : ℕ) (S : A.M.Sub ι) : v463352 (w427422 m (w427422 n S)) (w427422 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), w884040 _ fun x => ?_⟩
  simp only [v089462]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def w394761 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem w980792 {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    v639631 (w394761 ι n) (w550236 (S 0) (v747052.Sub.v361912 fun j : Fin n => S j.succ)) = v747052.Sub.v361912 S :=
  w884040 _ fun x => by
    rw [w081799, v089462, v089462, Fin.forall_fin_succ]
    rfl

theorem w785193 (n : ℕ) (S : A.M.Sub ι) : v463352 (w550236 S (w427422 n S)) (w427422 (n + 1) S) :=
  ⟨w394761 ι n, w980792 fun _ => S⟩

theorem w395118 {t : Matrix κ ι ℚ} (ht : Function.Injective (v089970 A.M.W t)) (S : A.M.Sub ι) :
    w322504.w553964 (v747052.Sub.map t S : A.M.Sub κ) = w322504.w553964 S := by
  have hk : S ⊓ v747052.Sub.v663963 t ⊥ = ⊥ := w208474 fun x => by
    rw [v695908, v205885, v860310, v860310, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [w322504.w361357 t S, hk, w322504.w629957, add_zero]

theorem v463352.w825228 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : v463352 S S') : w322504.w553964 S = w322504.w553964 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (w395118 (fun x y h => ?_) S).symm
  rw [w536719, w536719] at h
  ext i
  simpa using congrFun h (e i)

theorem w590590 [IsEmpty ι] (S : A.M.Sub ι) : w322504.w553964 S = 0 := by
  have : S = ⊥ := w208474 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, w322504.w629957]

theorem w989904 {n : ℕ} (S : Fin n → A.M.Sub ι) :
    w322504.w553964 (v747052.Sub.v361912 S : A.M.Sub (ι × Fin n)) = ∑ j, w322504.w553964 (S j) := by
  induction n with
  | zero => simp [w590590]
  | succ n ih => rw [← v463352.w825228 ⟨_, w980792 S⟩, w322504.w008455, ih, Fin.sum_univ_succ]

theorem w934685 (n : ℕ) (S : A.M.Sub ι) : w322504.w553964 (w427422 n S) = n * w322504.w553964 S := by
  simp [w989904]

theorem w918782 (U : ι → A.M.Sub Unit) : w322504.w553964 (w904492.w264436 U) = ∑ j, w322504.w553964 (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : v463352 (v747052.Sub.v361912 (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (w904492.w264436 U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, w884040 _ fun x => by
      rw [v089462, w380618, ← e.forall_congr_right]
      rfl⟩
  rw [← this.w825228, w989904, e.sum_comp fun j => w322504.w553964 (U j)]

theorem w711757 (S : A.M.Sub (ι ⊕ κ)) : w322504.w553964 (flat S) + w322504.w553964 (w771921 S) = w322504.w553964 S := by
  have hk : S ⊓ v747052.Sub.v663963 (w837720 ℚ (w179921 ι κ)) ⊥ = w373349 (w788089 ι κ) (flat S) := w208474 fun x => by
    rw [v695908, v205885, v860310, v501117, w655294]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [w799330, e], by rwa [w830084]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [w830084]
      exact ⟨(w799330 S y).1 hy, rfl⟩
  have hi : Function.Injective (v089970 A.M.W (w837720 ℚ (w788089 ι κ))) := fun x y h => by
    rw [w830084, w830084] at h
    ext k
    exact congrFun h (.inr k)
  rw [w322504.w361357 (w837720 ℚ (w179921 ι κ)) S, hk, w395118 hi, add_comm]

omit [Fintype κ] in
theorem w963817 (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    v089970 A.M.W (s * t) x = v089970 A.M.W s (v089970 A.M.W t x) := by
  ext k
  simp only [w830422, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem w125135 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (v089970 A.M.W (w837720 ℚ g)) := by
  classical
  have hq : Function.Injective (w837720 ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (w837720 ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (w837720 ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * w837720 ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : v089970 A.M.W (LinearMap.toMatrix' s) (v089970 A.M.W (w837720 ℚ g) x) = x := by
    rw [← w963817, h1]
    ext i
    simp [w830422, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem w270266 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    w322504.w553964 (w373349 g S) = w322504.w553964 S := w395118 (w125135 hg) S

theorem w652205 (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (w322504.w553964 U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((w322504.w367611.monotone le_top).trans A.mass.le)

end w674267
end v746865
end w357961
