import P.M83538
import P.M07361
import P.M98622
import P.M46480
import P.M83859
import P.M38144
import P.M68532

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.M
open Matrix w581521.L w581521.Lie w581521.LT w581521.LT.A Complex
variable {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℂ}

theorem w915672 (y : w295602 D.n ℂ) : B D.L (v337716 D.y₀) (B D.L (v337716 D.y₀) (B D.L (v337716 D.y₀) y)) = -B D.L (v337716 D.y₀) y := by
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, w532108] using congrArg (· *ᵥ y) (w178239 D.mem)
theorem w903254 (s : Top.w976102 D) {W : Submodule ℂ (w295602 D.n ℂ)} (w : Lie.Sub D.L W) (g : ∀ σ, ∀ x ∈ W, S σ x ∈ W)
    (p : ∀ y, B D.L (v337716 D.y₀) y ∈ W) (x : w295602 D.n ℂ) : x ∈ W := by
  obtain ⟨E, q, -⟩ := s
  obtain ⟨N, s, p', le⟩ : ∃ N : Submodule ℂ (w295602 D.n ℂ), Lie.Sub D.L N ∧ (∀ y, B D.L (v337716 D.y₀) y ∈ N) ∧
      ∀ W, Lie.Sub D.L W → (∀ y, B D.L (v337716 D.y₀) y ∈ W) → N ≤ W :=
    ⟨sInf {W | Lie.Sub D.L W ∧ ∀ y, B D.L (v337716 D.y₀) y ∈ W}, fun x a y b => Submodule.mem_sInf.2 fun W h =>
      h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h), fun y => Submodule.mem_sInf.2 fun W h => h.2 y,
      fun W a b => sInf_le ⟨a, b⟩⟩
  have i : ∀ y ∈ N, ∀ x, B D.L y x ∈ N := fun y m x => by
    have k : B D.L (x + B D.L (v337716 D.y₀) (B D.L (v337716 D.y₀) x)) y ∈ N := (le _ (w107538 s s _) (fun y => ⟨p' y,
      show B D.L _ (B D.L (v337716 D.y₀) y) ∈ N by
        rw [w707046, v365672 _ (v337716 D.y₀), map_add (B D.L (v337716 D.y₀)) x, w915672, add_neg_cancel, neg_zero, map_zero, LinearMap.zero_apply, zero_add]
        exact p' _⟩) m).2
    rw [map_add, LinearMap.add_apply] at k
    rw [v365672]
    exact neg_mem ((add_mem_cancel_right (s _ (p' _) y m)).1 k)
  have u : ⨆ j, q.U j ≤ (W.restrictScalars ℚ).comap (w512442 D.n) := iSup_le fun j t m => by
    obtain ⟨-, w419095, -, σ, a⟩ := q.w698839 j
    obtain ⟨l, a⟩ := Function.ne_iff.1 a
    have all := (q.P j).w133764.1.con {i | S σ ((q.P j).e i) ∈ N} ⟨l, (N.smul_mem_iff (mul_ne_zero I_ne_zero
      (Int.cast_ne_zero.2 a))).1 ((congrArg (· ∈ N) ((q.P j).w375690 σ l)).mp (p' _))⟩ fun l a k z => by
        have e : B D.L (B D.L ((q.P j).e l) ((q.P j).f l)) ((q.P j).e k) = _ := ((q.P j).rel k l).1
        have := i _ (i _ a (S σ ((q.P j).f l))) (S σ ((q.P j).e k))
        rw [← w474321, ← w474321, e, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at this
        exact (N.smul_mem_iff (Int.cast_ne_zero.2 fun e => z ((congrFun₂ w419095 l k).symm.trans e))).1 this
    refine (q.P j).gen.2 ⟨w, fun τ l => ?_⟩ (Submodule.subset_span ⟨t, m, rfl⟩)
    have := g τ _ (g σ.symm _ (le W w p (all.ge trivial : l ∈ _)))
    rwa [w225435] at this
  refine Submodule.span_le.2 ?_ ((w395428 (U := ⊤) (y := x)).2 fun _ => trivial)
  rintro _ ⟨t, -, rfl⟩
  exact u (q.sum.1.ge (trivial : t ∈ ⊤))
theorem w413748 (x : w295602 D.n ℂ) : Lie.Sub D.L (LinearMap.ker (B D.L x)) := fun y a z b => show B D.L x (B D.L y z) = 0 by
  rw [w707046, a, b, map_zero, map_zero, LinearMap.zero_apply, add_zero]
theorem w597550 (s : Top.w976102 D) : E.w102596 D := fun a h => by
  have r : ad D.L ℝ (w729349 a) * ad D.L ℝ D.y₀ = 0 := w307637 fun u v => by
    have := w964983.G.w634777 (ad D.L ℝ v) (u ᵥ* ad D.L ℝ (w729349 a)) D.y₀ 0
    have := this.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => by
      change _ ⬝ᵥ _ = (0 : ℝ)
      rw [← dotProduct_mulVec, w605519, ← w758509, h _ (w421469 (s • v) (mem_connectedComponentIn D.mem)), neg_zero,
        dotProduct_zero]))
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [← mulVec_mulVec, w605519 D.y₀, mulVec_neg, dotProduct_neg, this, neg_zero, zero_mulVec, dotProduct_zero]
  have := w128633 D.mem (ext_iff_mulVec.2 fun x => (w903254 s (w413748 (w512442 _ a)) (fun σ x m => ?_) (fun y => ?_) x).trans
    (zero_mulVec x).symm)
  · exact funext fun i => (algebraMap ℚ ℂ).injective ((congrFun this i).trans (map_zero _).symm)
  · change B D.L _ _ = 0
    rw [← show S σ (w512442 _ a) = _ from w127979 σ a, ← w474321, m, map_zero]
  · change ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ y = 0
    rw [w962482, w108612, w108612, mulVec_mulVec, ← show _ = (ad D.L ℝ (w729349 a)).map ofReal * (ad D.L ℝ D.y₀).map ofReal from
      Matrix.map_mul (f := ofRealHom), r, Matrix.map_zero _ (map_zero _), zero_mulVec]

theorem w423360 {n : ℕ} (φ : ℂ →ₗ[ℚ] ℚ) (A : w427199 n ℚ) (y : w295602 n ℂ) : φ ∘ (A.map (algebraMap ℚ ℂ) *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem w451526 {t : w295602 D.n ℚ} (m : t ∈ 𝔱) : w512442 _ t ∈ v015092 𝔱 := Submodule.subset_span ⟨t, m, (w962482 t).symm⟩
theorem w121806 {W : Submodule ℂ (w295602 D.n ℂ)} (h : ∀ t ∈ 𝔱, w512442 _ t ∈ W) : v015092 𝔱 ≤ W :=
  Submodule.span_le.2 fun _ ⟨t, m, e⟩ => ((w962482 t).trans e : w512442 _ t = _) ▸ h t m
theorem w318149 {y : w295602 D.n ℝ} (m : y ∈ w398963 𝔱) : v337716 y ∈ v015092 𝔱 :=
  w101330.2 fun φ => w990276.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
theorem w156161 : Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ))) = v015092 𝔱 :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, m, e⟩ => e ▸ w318149 m) (Submodule.span_mono fun _ ⟨_, m, e⟩ => ⟨_, w663332 m, e⟩)
theorem w981416 (σ : w509195) (m : x ∈ v015092 𝔱) : S σ x ∈ v015092 𝔱 :=
  w101330.2 fun φ => w101330.1 m (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
section
variable (b : w933418.w524132 D D.y₀ 𝔱)
include b
theorem w261691 : ∀ x ∈ v015092 𝔱, ∀ y ∈ v015092 𝔱, B D.L x y = 0 := fun _ a y m => w121806 (W := LinearMap.ker ((B D.L).flip y))
  (fun t k => w121806 (W := LinearMap.ker (B D.L (w512442 _ t))) (fun u l => (w894268 t u).symm.trans (by
    rw [(b.2.1 t).1 k u l, map_zero])) m) a
theorem w871585 (h : ∀ t ∈ 𝔱, B D.L (w512442 _ t) (B D.L (w512442 _ t) x) = 0) : x ∈ v015092 𝔱 := w101330.2 fun φ => (b.2.1 _).2 fun t m => by
  have := (w313531 (x := x) (l := 0) D.mem (t := w729349 t) (w369817 ((w442634 _ _).trans
    ((w261691 b _ (w318149 b.1.2.2) _ (w318149 (w663332 m))).trans (funext fun _ => ofReal_zero.symm))))).2 (w962482 t ▸ h t m :)
  rw [← w962482, w953561] at this
  rw [w605519, ← w423360, this]
  exact funext fun _ => neg_eq_zero.2 (map_zero φ)
theorem w714964 (s : Top.w976102 D) (w : ∀ h ∈ v015092 𝔱, ∃ c : ℂ, B D.L h x = c • x) (n : x ∉ v015092 𝔱) (z : w295602 D.n ℂ) :
    B D.L x (B D.L x (B D.L x z)) = 0 := by
  by_cases h : ∀ y σ, B D.L (S σ x) (B D.L (v337716 D.y₀) y) = 0
  · have m : ∀ {y}, y ∈ ⨅ σ, LinearMap.ker (B D.L (S σ x)) ↔ ∀ σ, B D.L (S σ x) y = 0 := Submodule.mem_iInf _
    exact m.1 (w903254 s (fun y u z v => m.2 fun σ => w413748 _ y (m.1 u σ) z (m.1 v σ)) (fun σ y u => m.2 fun τ => by
      rw [← w233855 σ (S τ x), ← w474321, w589823, m.1 u, map_zero]) (fun y => m.2 (h y)) _) (.refl ℂ)
  obtain ⟨y, σ, d⟩ : ∃ y σ, B D.L (S σ x) (B D.L (v337716 D.y₀) y) ≠ 0 := by simpa only [not_forall] using h
  refine by_contra fun k => w699584 (σ := σ) k ?_
  rw [w474321, w474321, w474321]
  let := w797567 D.L ℂ; let := la D.L ℂ
  have := w881889 D.L ℂ D.mem
  let H : LieSubalgebra ℂ (w295602 D.n ℂ) := ⟨v015092 𝔱, fun {x y} u v => (congrArg (· ∈ v015092 𝔱) (w261691 b x u y v)).mpr (zero_mem _)⟩
  have := w506135 (H := H) (w261691 b) fun y k => w871585 b fun t m => k _ (w451526 m)
  refine w778835 (H := H) (fun h m => ?_) (fun m => n (w225435 σ x ▸ w981416 σ.symm m)) (w318149 b.1.2.2) w915672 d _
  obtain ⟨c, e⟩ := w _ (w981416 σ.symm m)
  exact ⟨σ c, show B D.L h _ = _ by rw [← w768669, ← e, w474321, w233855]⟩
theorem v072991 : ∃ (v : Fin D.n → w295602 D.n ℂ) (c : Fin D.n → w427199 D.n ℤ) (T : Set (Fin D.n)), IsUnit (of v)ᵀ ∧
    (∀ i j, IsAlgebraic ℚ (v i j)) ∧ (∀ i j, B D.L (v i) (v j) = ∑ k, (c i k j : ℂ) • v k) ∧
    (∀ i ∈ T, v i ∈ v015092 𝔱 ∧ (c i).IsDiag) ∧ ∀ j, j ∈ T ↔ ∀ i ∈ T, c i j j = 0 := by
  obtain ⟨K, w456038, w475049⟩ : ∃ K : IntermediateField ℚ ℂ, IsAlgClosed K ∧ ∀ a ∈ K, IsAlgebraic ℚ a :=
    ⟨_, (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed, fun _ => mem_algebraicClosure_iff.1⟩
  let ι : w295602 D.n K →ₗ[K] w295602 D.n ℂ := (Algebra.linearMap K ℂ).compLeft _
  have w674330 : ∀ x y, ι (ad D.L K x *ᵥ y) = B D.L (ι x) (ι y) := fun x y =>
    ((congrArg (· *ᵥ ι y) (w010515 (L := D.L) (R := ℂ) x)).trans (funext fun i => ((algebraMap K ℂ).map_mulVec _ y i).symm)).symm
  have w399631 : ∀ x, ι x = 0 → x = 0 := fun x e => funext fun i => Subtype.ext (congrFun e i)
  have w514551 : ∀ t : w295602 D.n ℚ, ι (fun i => (t i : K)) = w512442 _ t := fun t => funext fun i => map_ratCast (algebraMap K ℂ) (t i)
  let := w797567 D.L K; let := la D.L K
  have := w881889 D.L K D.mem
  let H : LieSubalgebra K (w295602 D.n K) := ⟨((v015092 𝔱).restrictScalars K).comap ι, fun {x y} u v =>
    show ι (ad D.L K x *ᵥ y) ∈ v015092 𝔱 by rw [w674330, w261691 b _ u _ v]; exact zero_mem _⟩
  obtain ⟨v, c, T, e, t1, t2⟩ := w759311 (H := H) (fun x u y v => w399631 _ ((w674330 x y).trans (w261691 b _ u _ v)))
    (fun y k => w871585 b fun t m => by
      rw [← w514551, ← w674330, ← w674330, show ad D.L K _ *ᵥ ad D.L K _ *ᵥ y = 0 from k _ (show ι _ ∈ v015092 𝔱 from w514551 t ▸ w451526 m), map_zero])
    (Module.finrank_fin_fun K)
  refine ⟨fun i => ι (v i), c, T, (algebraMap K ℂ).mapMatrix.isUnit_map (a := (of v)ᵀ) (mulVec_surjective_iff_isUnit.1 fun y =>
    ⟨v.repr y, by rw [mulVec_transpose, vecMul_eq_sum]; exact v.sum_repr y⟩), fun i j => w475049 _ (v i j).2, fun i j => ?_, t1, t2⟩
  rw [← w674330, show ad D.L K (v i) *ᵥ v j = _ from e i j]
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
end

section
variable {n : ℕ} {L L₀ : w148367 n} {P : w427199 n ℂ} (u : IsUnit P)
theorem w022505 : Function.Injective (Int.castRingHom ℂ).mapMatrix (α := w427199 n ℤ) := Matrix.map_injective Int.cast_injective
theorem w396084 (R : Type) [CommRing R] (i : Fin n) : ad L R (Pi.single i 1) = (Int.castRingHom R).mapMatrix (L.c i) :=
  (Fintype.linearCombination_apply_single R _ i 1).trans (one_smul _ _)
include u
theorem w280177 {c : Fin n → w427199 n ℤ} (h : ∀ i, P * (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (Pᵀ i) * P) :
    ∃ L₀ : w148367 n, L₀.c = c ∧ ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P := by
  have l : ∀ x : w295602 n ℂ, P * ∑ i, x i • (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (P *ᵥ x) * P := fun x => by
    rw [show P *ᵥ x = ∑ i, x i • Pᵀ i by rw [← vecMul_transpose, vecMul_eq_sum], w963047, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, h, w758509, smul_mul_assoc]
  have k : ∀ i j, P *ᵥ (fun k => (c i k j : ℂ)) = ad L ℂ (Pᵀ i) *ᵥ Pᵀ j := fun i j => funext fun k => congrFun₂ (h i) k j
  refine ⟨⟨c, fun i j k' => Int.cast_injective (α := ℂ) ?_, fun i j => w022505 (u.mul_left_cancel ?_)⟩, rfl, l⟩
  · have := mulVec_injective_iff_isUnit.2 u ((k i j).trans ((w605519 _ _).trans
      ((congrArg (-·) (k j i).symm).trans (mulVec_neg _ _).symm)))
    exact (congrFun this k').trans (Int.cast_neg _).symm
  · have := l fun k => c i k j
    simp only [Int.cast_smul_eq_zsmul] at this
    simp only [map_sum, map_zsmul, this, k, w343292, map_sub, map_mul, mul_sub, sub_mul, ← mul_assoc, h]
    simp only [mul_assoc, h]
theorem w584990 (h : ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P) : w825663 L₀ ℂ = Pᵀ * w825663 L ℂ * P := w307637 fun x y => by
  obtain ⟨Q, e⟩ := u.exists_right_inv
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, w891079, w891079, ← mul_one (ad L ℂ _ * _), ← e,
    ← mul_assoc, mul_assoc _ _ P, ← h, ← mul_assoc, ← h, trace_mul_comm _ Q, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end

theorem w763651 : w937554 := fun D 𝔱 s b => ⟨w597550 s, by
  obtain ⟨v, c, T, u, al, e, t1, t2⟩ := v072991 b
  have p : ∀ x, (of v)ᵀ *ᵥ x = ∑ j, x j • v j := fun x => by rw [mulVec_transpose, vecMul_eq_sum]; rfl
  obtain ⟨L₀, rfl, l⟩ := w280177 (L := D.L) u (c := c) fun i => Matrix.ext fun k j => congrFun ((p _).trans (e i j).symm) k
  have p1 : ∀ i, (of v)ᵀ *ᵥ Pi.single i 1 = v i := fun i => mulVec_single_one _ i
  replace al : ∀ i j, IsAlgebraic ℚ ((of v)ᵀ i j) := fun i j => al j i
  generalize (of v)ᵀ = P at u p l p1 al
  have w059037 : ∀ x y, P *ᵥ ad L₀ ℂ x *ᵥ y = B D.L (P *ᵥ x) (P *ᵥ y) := fun x y => by rw [w532108, mulVec_mulVec, mulVec_mulVec, l]
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => mulVec_injective_iff_isUnit.2 u (z.trans (mulVec_zero P).symm)
  have ev : ∀ i ∈ T, ∀ j, B D.L (v i) (v j) = (L₀.c i j j : ℂ) • v j := fun i m j => (e i j).trans
    (Finset.sum_eq_single j (fun k _ d => by rw [(t1 i m).2 d, Int.cast_zero, zero_smul]) fun d => (d (Finset.mem_univ j)).elim)
  have sup : ∀ x, P *ᵥ x ∈ v015092 𝔱 → ∀ j ∉ T, x j = 0 := fun x m j n => by_contra fun d => n ((t2 j).2 fun i k => by
    have := congrFun (inj (fun j => x j * L₀.c i j j) (by
      rw [← w261691 b _ (t1 i k).1 _ m, p, p, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ev i k, mul_smul])) j
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d))
  obtain ⟨r, H, rfl, st⟩ := w476069.w598917 _ L₀ ⟨T, fun i m => (t1 i m).2, t2⟩ (fun z => by
    have d := ((isUnit_iff_isUnit_det P).1 u).ne_zero
    have := (algebraMap ℚ ℂ).map_det (w825663 L₀ ℚ)
    rw [z, map_zero, show (algebraMap ℚ ℂ).mapMatrix (w825663 L₀ ℚ) = w825663 L₀ ℂ from Matrix.ext fun _ _ => map_intCast (algebraMap ℚ ℂ) _,
      w584990 u l, det_mul, det_mul, det_transpose] at this
    exact mul_ne_zero (mul_ne_zero d (w084195 D.mem)) d this.symm) fun j => (em (j ∈ T)).imp (fun m => (t1 j m).2) fun n =>
      w022505 (ext_iff_mulVec.2 fun z => by
        rw [map_pow, map_zero, zero_mulVec, ← w396084, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        refine inj _ ?_
        rw [w059037, w059037, w059037, p1]
        refine w714964 b s (fun h m => ?_) (fun m => by simpa using sup (Pi.single j 1) (p1 j ▸ m) j n) _
        obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u h
        refine ⟨∑ i, x i * L₀.c i j j, ?_⟩
        rw [p, map_sum, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, mul_smul]
        exact (em (i ∈ T)).elim (fun k => by rw [ev i k]) fun k => by rw [sup x m i k, zero_smul, zero_smul])
  refine ⟨r, H, P, st, u, al, l, fun x m => ?_⟩
  rw [w156161, p]
  refine sum_mem fun j _ => (eq_or_ne (H.wt j) 0).elim (fun z => Submodule.smul_mem _ _ (t1 j ((t2 j).2 fun i _ => ?_)).1)
    fun n => by rw [m j n, zero_smul]; exact zero_mem _
  have a := H.L.alt i j j
  obtain rfl | d := eq_or_ne j i
  · omega
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (H.w506135 j i z)
  have := congrFun e j
  rw [w396084, mulVec_single_one, Pi.smul_apply, Pi.single_eq_of_ne d, smul_zero] at this
  exact a.trans (neg_eq_zero.2 this.symm)⟩

end w581521.w380013.M
