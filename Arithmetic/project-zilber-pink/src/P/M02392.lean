import P.M93422
import P.M95035

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w674209
open Matrix w581521.L
variable {D : w063846}

theorem w418333 {n : ℕ} (A : w427199 n ℤ) (a : w295602 n ℤ) : w729349 (w684624 (A *ᵥ a)) = w283547 A *ᵥ w729349 (w684624 a) := funext fun i => by
  simp [w729349, w684624, mulVec, dotProduct]
theorem w158903 (g : w295602 D.n ℤ) : w283547 (ad D.L ℤ g) = ad D.L ℝ (w729349 (w684624 g)) := Matrix.ext fun i j => by
  simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    Int.cast_id, eq_intCast, w729349, w684624, Rat.cast_intCast]
theorem w093296 (t : w295602 D.n ℝ) : ad D.L ℝ t = ∑ i, t i • w283547 (ad D.L ℤ (Pi.single i 1)) := by
  rw [congrArg (ad D.L ℝ) (pi_eq_sum_univ' t), w963047]
  exact Finset.sum_congr rfl fun i _ => by
    rw [w758509, w158903, w360149]
    exact congrArg (t i • ad D.L ℝ ·) (funext fun j => by simp [w729349, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])
theorem w204346 {z : w427199 D.n ℤ} (h : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) (t : w295602 D.n ℝ) :
    w283547 z * ad D.L ℝ t = ad D.L ℝ t * w283547 z := by
  simp only [w093296 t, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, h]
theorem w180654 {z : w427199 D.n ℝ} (h : ∀ t, z * ad D.L ℝ t = ad D.L ℝ t * z) (y : w295602 D.n ℝ) :
    zᵀ * w814766 D.L y = w814766 D.L y * z := by
  have e : ∀ t, ad D.L ℝ (z *ᵥ t) = z * ad D.L ℝ t := fun t => ext_iff_mulVec.2 fun w => by
    rw [w605519, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, w605519 t, mulVec_neg]
  have k : zᵀ * w825663 D.L ℝ = w825663 D.L ℝ * z := w307637 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, w891079, w891079, e, e, h a, mul_assoc]
  simp only [w814766, w178655, two_smul]
  linear_combination (norm := noncomm_ring) -(2 * (w825663 D.L ℝ * (h y * ad D.L ℝ y + ad D.L ℝ y * h y))) -
    k * (1 + 2 * ad D.L ℝ y ^ 2)
theorem w903254 {x : w295602 D.n ℝ} (c : D.w296332 x) (I : Submodule ℤ (w295602 D.n ℤ)) (h1 : ∀ a, w776185 D x (w684624 a) → a ∈ I)
    (h2 : ∀ g, ∀ a ∈ I, ad D.L ℤ g *ᵥ a ∈ I) (a : w295602 D.n ℤ) : ∃ t : ℤ, t ≠ 0 ∧ t • a ∈ I := by
  let ι : w295602 D.n ℤ →ₗ[ℤ] w295602 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨V, hV⟩ : ∃ V : w508236 D.n, V = Submodule.span ℚ (I.map ι : Set _) := ⟨_, rfl⟩
  have m : ∀ a ∈ I, w684624 a ∈ V := fun a k => hV ▸ Submodule.subset_span ⟨a, k, rfl⟩
  have w942729 : ∀ (r : ℚ) (w : w295602 D.n ℚ), w729349 (r • w) = (r : ℝ) • w729349 w := fun r w => funext fun i => Rat.cast_mul _ _
  have hd : ∀ w, w776185 D x w → w ∈ V := fun w k => by
    obtain ⟨⟨d, d0⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w
    choose A e using e
    replace e : w684624 A = (d : ℚ) • w := funext fun i => (e i).trans (zsmul_eq_mul _ _)
    exact (V.smul_mem_iff (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))).1 (e ▸ m A (h1 A (by
      rw [w776185, e, w942729, mulVec_smul, k, smul_zero])))
  have id : ∀ t, ∀ w ∈ V, ad D.L ℝ t *ᵥ w729349 w ∈ w398963 V := fun t w k => by
    rw [hV] at k
    induction k using Submodule.span_induction with
    | mem w k =>
      obtain ⟨a, k, rfl⟩ := k
      rw [w093296, sum_mulVec]
      refine sum_mem fun i _ => ?_
      rw [smul_mulVec]
      exact (w398963 V).smul_mem _ ((congrArg (· ∈ w398963 V) (w418333 _ a)).mp (w663332 (m _ (h2 _ a k))))
    | zero => rw [show w729349 (0 : w295602 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
    | add v w _ _ a b => rw [w969224, mulVec_add]; exact add_mem a b
    | smul r w _ a => rw [w942729, mulVec_smul]; exact (w398963 V).smul_mem _ a
  have M := w958473 c.1
  have x1 : x ∈ w398963 V := w156905.2 (fun w k => hd w (w776037 c.2 x M.2.2 _ (w663332 k))) M.2.2
  have z : ∀ w, (∀ v ∈ V, w ⬝ᵥ w825663 D.L ℚ *ᵥ v = 0) → w = 0 := fun w k => funext fun j => Rat.cast_eq_zero.1 (congrFun
    (w585499 ⟨c.1, fun a _ b e => w619814.1 (w412362 a b ▸ id _ b e), id x⟩ _ (w663332 (hd w (w585499 (U := ⊤)
      ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => w889875⟩ _ w889875 fun t _ => by
        rw [w519622, w605519, mulVec_neg, dotProduct_neg, neg_neg, w630102 k _ (w922871 (id t) x x1)]))) (w630102 k)) j)
  obtain ⟨b, w747348, w583709⟩ := w582146 V (fun w _ => z w) (w684624 a)
  rw [← sub_eq_zero.1 (z _ w583709), hV] at w747348
  obtain ⟨⟨t, t0⟩, e⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ w747348
  rw [Submodule.span_eq] at e
  obtain ⟨A, k, e⟩ := e
  exact ⟨t, nonZeroDivisors.ne_zero t0, (show A = t • a from funext fun i => Int.cast_injective (α := ℚ)
    ((congrFun e i).trans (congrFun (ι.map_smul t a) i).symm)) ▸ k⟩

theorem w373194 (w207706 : w931733) (m0 : v132643) (w265582 : w692049) (pc : w516496) (w088828 : w424230) (w059456 : F.w406020) : w001289 := by
  intro D C σ y y' u h z hz N p
  have w504776 : ∀ σ x x' v a, C.w180751 σ x x' v → w776185 D x (w684624 a) → ∃ a', w776185 D x' (w684624 a') ∧
      ∀ N, 0 < N → w622489 N (v N) *ᵥ w569478 N a = w569478 N a' := fun σ x x' v a k H => by
    obtain ⟨v', w, -⟩ := (m0 D (w964141 C) σ x x' v k).1
    obtain ⟨a', H', l⟩ := w088828 D (w964141 C) σ x x' v _ (pc D D C C) k H
    obtain ⟨a', rfl, e⟩ := ((w265582 D v v' w).1 _ _ l).2.2.2.2.2 a rfl
    exact ⟨a', H', fun N p => w675324.symm.trans (w908368.1 (e N p))⟩
  obtain ⟨x, -, c⟩ := closure_nonempty_iff.1 ⟨y, (w059456 D).2.2 ⊤ y ⟨(C.wf _ _ _ _ h).1, fun _ _ _ _ => trivial, w889875⟩⟩
  have q : 0 < 3 * N := by omega
  obtain ⟨x', v, k, e⟩ := (w964141 C).tot _ σ y y' u q (dvd_mul_right _ _) h x c.1
  obtain ⟨v', w, k', -⟩ := (m0 D (w964141 C) σ x x' v k).1
  have w674330 := fun N p => w545402.1 (w.inv N p).1
  have w399631 := fun N p => w545402.1 (w.inv N p).2
  simp only [map_mul, map_one] at w674330 w399631
  have st : ∀ z ∈ {z : w427199 D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, (w283547 z)ᵀ * w814766 D.L x = w814766 D.L x * w283547 z ∧
      ∃ z' ∈ {z : w427199 D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, w290879 v' z z' := fun z hz => by
    have cm : ∀ N, 0 < N → ∀ g, w622489 N (v' N * z * v N) * w622489 N (ad D.L ℤ g) = w622489 N (ad D.L ℤ g) * w622489 N (v' N * z * v N) :=
      fun N p g => by
        have a := w545402.1 (w.w059037 N p g).1
        have b := congrArg (w622489 N) (hz (v N *ᵥ g))
        have w630743 := w674330 N p
        have w367541 := w399631 N p
        simp only [map_mul] at a b ⊢
        generalize w622489 N (v N) = V, w622489 N (v' N) = V', w622489 N z = Z, w622489 N (ad D.L ℤ g) = G,
          w622489 N (ad D.L ℤ (v N *ᵥ g)) = G' at a b w630743 w367541 ⊢
        linear_combination (norm := noncomm_ring) V' * Z * a + V' * b * V - V' * G' * w367541 * Z * V - V' * a * V' * Z * V +
          w630743 * G * V' * Z * V
    let I : Submodule ℤ (w295602 D.n ℤ) := AddSubgroup.toIntSubmodule
      { carrier := {a | ∃ b, ∀ N, 0 < N → w622489 N (v' N * z * v N) *ᵥ w569478 N a = w569478 N b}
        add_mem' := fun ⟨a, s⟩ ⟨b, t⟩ => ⟨a + b, fun N p => by rw [map_add, map_add, mulVec_add, s N p, t N p]⟩
        zero_mem' := ⟨0, fun N p => by rw [map_zero, mulVec_zero]⟩
        neg_mem' := fun ⟨a, s⟩ => ⟨-a, fun N p => by rw [map_neg, map_neg, mulVec_neg, s N p]⟩ }
    have s : ∀ i j, ∃ c, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ (v' N * z * v N) i j - c := fun i j => by
      obtain ⟨t, t0, b, hb⟩ := w903254 c I (fun a H => by
        obtain ⟨a', H', s⟩ := w504776 _ _ _ _ a k H
        obtain ⟨b, -, t⟩ := w504776 _ _ _ _ (z *ᵥ a') k' (by
          rw [w776185, w418333, mulVec_mulVec, ← w204346 hz, ← mulVec_mulVec, H', mulVec_zero])
        exact ⟨b, fun N p => by rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, s N p, ← t N p, w675324]⟩)
        (fun g a ⟨b, s⟩ => ⟨ad D.L ℤ g *ᵥ b, fun N p => by
          rw [w675324, w675324, mulVec_mulVec, cm N p, ← mulVec_mulVec, s N p]⟩) (Pi.single j 1)
      exact (v609327 (f := fun N => (v' N * z * v N) i j) (c := b i) (fun N N' p d => (w545402.2 (by
        simp only [map_mul, w545402.1 (w.w555095 N N' p d).1, w545402.1 (w.w555095 N N' p d).2]) :
          w217210 N (v' N * z * v N) (v' N' * z * v N')) i j) t0 fun N p => by
            have := w908368.2 (w675324.trans (hb N p)) i
            rwa [mulVec_smul, mulVec_single_one] at this).imp fun _ => And.right
    choose z' s using s
    replace s : ∀ N, 0 < N → w622489 N (v' N * z * v N) = w622489 N (of z') := fun N p => w545402.1 fun i j => s i j N p
    exact ⟨w180654 (w204346 hz) x, of z', fun g => w998535 fun N p => by rw [map_mul, map_mul, ← s N p, cm N p],
      fun N p => by rw [← s N p, map_mul, map_mul, mul_assoc _ (w622489 N (v N)), w399631 N p, mul_one]⟩
  obtain ⟨z', -, r⟩ := (st z hz).2
  obtain rfl := w902996 w207706 (w396750 (connectedComponentIn_subset _ _ c.1)) (fun N N' p d => (w.w555095 N N' p d).2)
    (fun N p => (w.inv N p).1) (C.wf _ _ _ _ k').2.2.1 _ st z hz z' r
  have d := dvd_mul_left N 3
  rw [w545402, map_mul, map_mul, w545402.1 ((C.wf _ _ _ _ h).2.2.2.1 N _ q d),
    ← w545402.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (e i j), ← w545402.1 (w.w555095 N _ q d).1]
  linear_combination (norm := noncomm_ring) w399631 N p * w622489 N z' * w622489 N (v N) - w622489 N (v N) * r N p * w622489 N (v N) -
    w622489 N (v N) * w622489 N z' * w674330 N p

end w581521.w234091.w674209
