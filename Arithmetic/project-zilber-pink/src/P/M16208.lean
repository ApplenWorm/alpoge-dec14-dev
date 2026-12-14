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
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : v639631 e S = S' := by
  refine w208474 fun x => ?_
  rw [w805911]
  exact h x

theorem w184123 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : v639631 e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  subst h
  exact (w805911 e S x).symm

theorem v463352.v419109 (S : A.M.Sub ι) : v463352 S S := ⟨Equiv.refl ι, w884040 _ fun _ => Iff.rfl⟩

theorem v463352.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : v463352 S S') : v463352 S' S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, w884040 _ fun x => ?_⟩
  have key := w184123 he (fun k => x (e.symm k))
  simp only [Equiv.symm_apply_apply] at key
  exact key.symm

theorem v463352.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : v463352 S S') (h' : v463352 S' S'') :
    v463352 S S'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, w884040 _ fun x => (w184123 he fun k => x (f k)).trans (w184123 hf x)⟩

theorem v463352.w550236 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : v463352 S S') (h' : v463352 T T') :
    v463352 (w550236 S T) (w550236 S' T') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.sumCongr f, w884040 _ fun x => ?_⟩
  simp only [w081799, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact and_congr (w184123 he fun k => x (.inl k)) (w184123 hf fun k => x (.inr k))

theorem v463352.w427422 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : v463352 S S') (n : ℕ) : v463352 (w427422 n S) (w427422 n S') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.prodCongr (Equiv.refl _), w884040 _ fun x => ?_⟩
  simp only [v089462, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact forall_congr' fun j => w184123 he fun k => x (k, j)

theorem w182462 (S : A.M.Sub ι) (T : A.M.Sub κ) : v463352 (w550236 S T) (w550236 T S) := ⟨Equiv.sumComm ι κ, w884040 _ fun x => by simp [w081799, and_comm]⟩

theorem w077104 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    v463352 (w550236 (w550236 S T) V) (w550236 S (w550236 T V)) := ⟨Equiv.sumAssoc ι κ μ, w884040 _ fun x => by simp [w081799, and_assoc]⟩

theorem w394133 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : v463352 (w550236 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, w884040 _ fun x => ?_⟩
  have h0 : (fun k : κ => x (Equiv.sumEmpty ι κ (.inr k))) = 0 := funext fun k => isEmptyElim k
  rw [w081799, h0]
  simp only [Equiv.sumEmpty_apply_inl]
  exact and_iff_left T.1.zero_mem

theorem w832338 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    v463352 (w427422 n (w550236 S T)) (w550236 (w427422 n S) (w427422 n T)) := ⟨Equiv.sumProdDistrib ι κ (Fin n), w884040 _ fun x => by
  simp [w427422, v089462, w081799, forall_and]⟩

theorem w259591 (n : ℕ) (U : ι → A.M.Sub Unit) :
    w427422 n (w904492.w264436 U) = w904492.w264436 fun p : ι × Fin n => U p.1 := by
  refine w208474 fun x => ?_
  simp only [w427422, v089462, w380618, Prod.forall]
  exact forall_comm

theorem w645748 (m n : ℕ) (S : A.M.Sub ι) : v463352 (w427422 m (w427422 n S)) (w427422 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc ι (Fin n) (Fin m)).trans ((Equiv.refl ι).prodCongr finProdFinEquiv),
    w884040 _ fun x => ?_⟩
  simp only [w427422, v089462, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  constructor
  · intro hx k
    have hk := hx (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  · intro hx j j'
    exact hx _

def w394761 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem w980792 {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    v639631 (w394761 ι n) (w550236 (S 0) (v747052.Sub.v361912 fun j : Fin n => S j.succ)) = v747052.Sub.v361912 S := by
  refine w208474 fun x => ?_
  simp only [w805911, w081799, v089462, Fin.forall_fin_succ (P := fun j => (fun i => x (i, j)) ∈ (S j).1)]
  rfl

theorem w785193 (n : ℕ) (S : A.M.Sub ι) : v463352 (w550236 S (w427422 n S)) (w427422 (n + 1) S) := ⟨w394761 ι n, w980792 fun _ => S⟩

theorem w395118 {t : Matrix κ ι ℚ} (ht : Function.Injective (v089970 A.M.W t)) (S : A.M.Sub ι) :
    w322504.w553964 (v747052.Sub.map t S : A.M.Sub κ) = w322504.w553964 S := by
  have hk : v747052.Sub.v663963 t (⊥ : A.M.Sub κ) = ⊥ := w208474 fun x => by
    rw [v205885, v860310, v860310]
    exact ⟨fun hx => ht (hx.trans (map_zero _).symm), fun hx => hx ▸ map_zero _⟩
  rw [w322504.w361357 t S, hk, inf_bot_eq, w322504.w629957, add_zero]

theorem v463352.w825228 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : v463352 S S') : w322504.w553964 S = w322504.w553964 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (w395118 (fun x y hxy => ?_) S).symm
  rw [w536719, w536719] at hxy
  funext i
  simpa using congrFun hxy (e i)

theorem w590590 [IsEmpty ι] (S : A.M.Sub ι) : w322504.w553964 S = 0 := by
  have hS : S = ⊥ := w208474 fun x => by
    have hx : x = 0 := funext fun i => isEmptyElim i
    subst hx
    exact iff_of_true S.1.zero_mem (⊥ : A.M.Sub ι).1.zero_mem
  rw [hS, w322504.w629957]

theorem w989904 {n : ℕ} (S : Fin n → A.M.Sub ι) :
    w322504.w553964 (v747052.Sub.v361912 S : A.M.Sub (ι × Fin n)) = ∑ j, w322504.w553964 (S j) := w322504.w476142 S

theorem w934685 (n : ℕ) (S : A.M.Sub ι) : w322504.w553964 (w427422 n S) = n * w322504.w553964 S := by
  rw [w427422, w322504.w476142]
  simp

theorem w918782 (U : ι → A.M.Sub Unit) : w322504.w553964 (w904492.w264436 U) = ∑ j, w322504.w553964 (U j) := by
  rw [w286086, ← v463352.w825228 ⟨Equiv.uniqueProd ι Unit, rfl⟩, w322504.w476142]

theorem w711757 (S : A.M.Sub (ι ⊕ κ)) : w322504.w553964 (flat S) + w322504.w553964 (w771921 S) = w322504.w553964 S := by
  have w441061 : S ⊓ v747052.Sub.v663963 (w837720 ℚ (w179921 ι κ)) ⊥ = v747052.Sub.map (w837720 ℚ (w788089 ι κ)) (flat S) := by
    refine w208474 fun x => ?_
    rw [v695908, v205885, w655294, v860310, v501117]
    constructor
    · rintro ⟨hx, h0⟩
      have hx' : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        funext z
        cases z with
        | inl i => exact (congrFun h0 i).symm
        | inr k => rfl
      refine ⟨fun k => x (.inr k), ?_, ?_⟩
      · rw [w799330, hx']
        exact hx
      · rw [w830084, hx']
    · rintro ⟨y, hy, rfl⟩
      rw [w799330] at hy
      rw [w830084]
      exact ⟨hy, rfl⟩
  have hinj : Function.Injective (v089970 A.M.W (w837720 ℚ (w788089 ι κ))) := fun y y' w315725 => by
    rw [w830084, w830084] at w315725
    funext k
    exact congrFun w315725 (.inr k)
  rw [w322504.w361357 (w837720 ℚ (w179921 ι κ)) S, w441061, w395118 hinj, add_comm]

omit [Fintype κ] in
theorem w963817 (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    v089970 A.M.W (s * t) x = v089970 A.M.W s (v089970 A.M.W t x) := w357961.w963817 s t x

theorem w125135 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (v089970 A.M.W (w837720 ℚ g)) := by
  classical
  have hq : ∀ u : ι → ℚ, (w837720 ℚ g).mulVec u = 0 → u = 0 := by
    intro u hu
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ u
    choose z hz using fun i => hb i (Finset.mem_univ i)
    have w101753 : g.mulVec z = 0 := by
      funext k
      have hk := congrFun hu k
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mulVec, dotProduct, w837720, Matrix.map_apply, Pi.zero_apply] at hk ⊢
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hz
      simp only [hz, zsmul_eq_mul]
      rw [← mul_zero ((b : ℤ) : ℚ), ← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have w333658 : z = 0 := hg (w101753.trans (Matrix.mulVec_zero g).symm)
    funext i
    have hi := hz i
    rw [w333658, Pi.zero_apply, map_zero, zsmul_eq_mul] at hi
    have w055743 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    exact (mul_eq_zero.mp hi.symm).resolve_left w055743
  have hinj : Function.Injective (Matrix.toLin' (w837720 ℚ g)) := fun v w hvw => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hvw
    exact sub_eq_zero.mp (hq _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hs : LinearMap.toMatrix' h * w837720 ℚ g = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (w837720 ℚ g), ← LinearMap.toMatrix'_comp, hh, LinearMap.toMatrix'_id]
  intro x y hxy
  have key := congrArg (v089970 A.M.W (LinearMap.toMatrix' h)) hxy
  rwa [← w357961.w963817, ← w357961.w963817, hs, w357961.v834731, w357961.v834731] at key

theorem w270266 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    w322504.w553964 (w373349 g S) = w322504.w553964 S := w395118 (w125135 hg) S

theorem w652205 (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (w322504.w553964 U) := by
  have h0 : 0 ≤ w322504.w553964 U := ENNReal.toReal_nonneg
  refine Real.binEntropy_nonneg h0 ((w322504.w367611.monotone (le_top : U ≤ ⊤)).trans ?_)
  rw [w322504.w038050, A.mass]
  simp

end w674267
end v746865
end w357961
