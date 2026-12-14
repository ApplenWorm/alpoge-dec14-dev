import P.M58032

set_option autoImplicit false
noncomputable section
namespace w228282.w973823
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def ev (T : w300491 G) : v460876 G ℂ →ₗ[ℂ] w300491 G where
  toFun A := w805591 T * A * w073643 T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem w333653 (𝔩 : Lie G) (T : w300491 G) : w481299 𝔩 T = (v015092 𝔩).map (ev T) := by
  rw [v015092, Submodule.map_span, Set.image_image]; rfl

theorem w101330 {𝔩 : Lie G} {A : v460876 G ℚ} (h : A ∈ 𝔩) : toC A ∈ v015092 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem w714319 {𝔩 : Lie G} {U : Submodule ℂ (v460876 G ℂ)} {X : v460876 G ℂ} (h : ∀ A ∈ 𝔩, X * toC A - toC A * X ∈ U)
    {Y : v460876 G ℂ} (hY : Y ∈ v015092 𝔩) : X * Y - Y * X ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X))).2
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) hY

theorem w526584 {𝔩 : Lie G} {A : v460876 G ℚ} (hA : A ∈ 𝔩) {Y : v460876 G ℂ} (hY : Y ∈ v015092 𝔩) :
    toC A * Y - Y * toC A ∈ v015092 𝔩 := w714319 (fun B hB => by
  have e : toC (A * B - B * A) = toC A * toC B - toC B * toC A := by ext i j; simp [toC, mul_apply]
  exact e ▸ w101330 (𝔩.lie_mem hA hB)) hY

theorem w972485 {𝔩 : Lie G} {A : v460876 G ℚ} (h : toC A ∈ v015092 𝔩) : A ∈ 𝔩 := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have e : ∀ (z : ℂ) (B : v460876 G ℚ), (z • toC B).map f = f z • B := fun z B => by
    ext i j
    show f (z * (B i j : ℂ)) = f z * B i j
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ Y ∈ v015092 𝔩, ∀ z : ℂ, (z • Y).map f ∈ 𝔩 := fun Y hY => by
    induction hY using Submodule.span_induction with
    | mem _ h => obtain ⟨B, hB, rfl⟩ := h; exact fun z => e z B ▸ 𝔩.smul_mem _ hB
    | zero => exact fun z => by rw [smul_zero, Matrix.map_zero _ (map_zero f)]; exact zero_mem _
    | add _ _ _ _ h1 h2 => exact fun z => by rw [smul_add, Matrix.map_add _ (map_add f)]; exact add_mem (h1 z) (h2 z)
    | smul a _ _ h1 => exact fun z => by rw [smul_smul]; exact h1 _
  have := key _ h 1
  rwa [e, show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, one_smul] at this

def v780494 (X A : v460876 G ℂ) : v460876 G ℂ :=
  I • (X * A - A * X) - (2 : ℂ)⁻¹ • (X * (X * A - A * X) - (X * A - A * X) * X)

theorem w719578 {𝔩 : Lie (g + r)} {T : w300491 (g + r)} (h : w496948 𝔩 T) {Y : v460876 (g + r) ℂ} (hY : Y ∈ v015092 𝔩) :
    v780494 (w779923 T) Y ∈ v015092 𝔩 :=
  sub_mem (Submodule.smul_mem _ _ (w714319 h.2.2 hY)) (Submodule.smul_mem _ _ (w714319 h.2.2 (w714319 h.2.2 hY)))

theorem v761929 {T : w300491 G} {Q : Matrix (w613553 G) (Fin G) ℂ} (h : (fromCols (w073643 T) Q).det ≠ 0) {X : v460876 G ℂ}
    (hX : X = fromCols (w073643 T) Q * fromBlocks (I • 1) 0 0 (-I • 1) * (fromCols (w073643 T) Q)⁻¹) :
    ∃ (U : Matrix (w613553 G) (Fin G) ℂ) (V : Matrix (Fin G) (w613553 G) ℂ), w805591 T * U = 1 ∧ V * w073643 T = 1 ∧
      ∀ A, v780494 X A = (4 : ℂ) • (U * ev T A * V) := by
  have h1 := mul_nonsing_inv _ h.isUnit
  have h2 := nonsing_inv_mul _ h.isUnit
  rw [← fromRows_toRows (fromCols (w073643 T) Q)⁻¹] at h1 h2 hX
  generalize (fromCols (w073643 T) Q)⁻¹.toRows₁ = V, (fromCols (w073643 T) Q)⁻¹.toRows₂ = W at h1 h2 hX
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at h2
  rw [fromCols_mul_fromBlocks] at hX
  rw [fromCols_mul_fromRows] at h1 hX
  have h0 : w805591 T * w073643 T = 0 := by simp [w805591, w073643, fromCols_mul_fromRows]
  have h3 : w805591 T * Q * W = w805591 T := by
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, h0] using congrArg (w805591 T * ·) h1
  obtain ⟨Z, h4⟩ : ∃ Z : w300491 G, w805591 T * Q * Z = 1 := ⟨W * fromRows (1 : w300491 G) (0 : w300491 G), by
    rw [← Matrix.mul_assoc, h3]; simp [w805591, fromCols_mul_fromRows]⟩
  have h5 : Z * w805591 T = W := by
    rw [← h3, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul]
  refine ⟨Q * Z, V, by rw [← Matrix.mul_assoc, h4], h2.1, fun A => ?_⟩
  have w911673 : Q * Z * ev T A * V = Q * W * A * (w073643 T * V) := by
    rw [← h5]
    show _ * (w805591 T * A * w073643 T) * _ = _
    simp only [Matrix.mul_assoc]
  have h7 : w073643 T * V * (w073643 T * V) = w073643 T * V := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h2.1, Matrix.one_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at hX
  rw [w911673]
  rw [eq_sub_of_add_eq' h1] at hX ⊢
  generalize w073643 T * V = P at hX h7 ⊢
  have w376869 : ∀ B, P * (P * B) = P * B := fun B => by rw [← mul_assoc, h7]
  simp only [v780494, hX, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, h7, w376869]
  match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

theorem w951127 (R : Type) [Field R] (S : w599178 r R) : v602622 0 0 (0 : w772616 g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [v602622, w683382, w694113]

theorem w822734 (c : ℂ) (a : v460876 g ℂ) (v : w772616 g r ℂ) (s S : w599178 r ℂ) :
    v602622 c a v s * v602622 0 0 0 S = -c • v602622 0 0 0 S ∧ v602622 0 0 0 S * v602622 c a v s = c • v602622 0 0 0 S := by
  simp only [v602622, w683382, reindex_apply, submatrix_mul_equiv]
  constructor <;> ext i j <;> obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;>
    obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
    simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows]

theorem w375688 {T : w300491 (g + r)} (h : (w676138 T).det ≠ 0) : ContinuousAt w779923 T := by
  have h0 : ∀ a b, Continuous fun T : w300491 (g + r) => w073643 T a b := by
    rintro (a | a) b
    exacts [continuous_id.matrix_elem a b, continuous_const]
  have h1 : Continuous (w676138 : w300491 (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact h0 a b
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) b <;> simp only [w676138, fromCols_apply_inr, of_apply,
        Fin.addCases_left, Fin.addCases_right]
      exacts [(h0 _ _).star, continuous_const]
  exact (h1.continuousAt.mul continuousAt_const).mul ((continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)).comp h1.continuousAt)

theorem w517517 (w258653 : w781981) (w743280 : w008834) (w844132 : w858415) : w149117 := by
  intro g r 𝔩 T h
  obtain ⟨D, Φ, Ξ, C⟩ := w844132 g r 𝔩 T h
  obtain ⟨U, V, hU, hV, hp⟩ := v761929 (w258653 g r T h.1).1 (X := w779923 T) rfl
  refine ⟨⟨h.1, by simp⟩, fun T' h' => ⟨⟨h'.1, h.2.1, fun A hA => ?_⟩, Set.ext fun T'' => and_congr_right fun _ =>
    ⟨fun e => by simpa using add_mem e h'.2, fun e => by simpa using sub_mem e h'.2⟩, ?_⟩,
    fun T' h1 h2 => ⟨h1, ?_⟩, fun 𝔨 hk => ?_, fun S hS => w972485 ?_⟩
  · convert sub_mem (h.2.2 A hA) (w526584 hA h'.2) using 1
    noncomm_ring
  · obtain ⟨w, hw, rfl⟩ := C.op.2.2.2.2.superset h'
    let f : (Fin (w457948 𝔩 T) → ℂ) →ₗ[ℂ] w300491 (g + r) := (fderiv ℂ (fun w i j => Φ w i j) w).toLinearMap
    have e : w481299 𝔩 (Φ w) = LinearMap.range f :=
      Submodule.ext fun Δ => ((C.tan w hw).2 Δ).trans (exists_congr fun _ => eq_comm)
    show Module.finrank ℂ (w481299 𝔩 (Φ w)) = _
    rw [e, LinearMap.finrank_range_of_inj (f := f) (C.tan w hw).1, Module.finrank_fin_fun]
  · exact (v015092 𝔩).closed_of_finiteDimensional.closure_subset
      (((w375688 (w258653 g r T' h1).1).sub continuousAt_const).continuousWithinAt.mem_closure h2 fun _ e => e.2)
  · have e1 : v015092 (𝔩 ⊓ 𝔨) = v015092 𝔩 ⊓ v015092 𝔨 := by rw [← sInf_pair, (w743280 g r).1, iInf_pair]
    have e2 : w481299 (𝔩 ⊓ 𝔨) T = w481299 𝔩 T ⊓ w481299 𝔨    T := by
      simp only [w333653, e1]
      refine le_antisymm (Submodule.map_inf_le               _) ?_
      rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
      refine ⟨(4 : ℂ)⁻¹ • v780494 (w779923 T) a, Submodule.smul_mem _ _ ⟨w719578 h ha, by rw [hp, ← e, ← hp]; exact w719578 hk hb⟩, ?_⟩
      rw [hp, inv_smul_smul₀ (by norm_num : (4               : ℂ) ≠ 0)]
      show w805591 T * (_ : v460876 (g + r) ℂ) * w073643 T   = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,            hU, Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_one]
    refine ⟨⟨h.1, fun A hA => h.2.1 A hA.1, fun              A hA => e1.ge ⟨h.2.2 A hA.1, hk.2.2 A hA.2⟩⟩,
      Set.ext fun T' => ⟨fun a => ⟨⟨a.1, (e1.le              a.2).1⟩, a.1, (e1.le a.2).2⟩, fun a => ⟨a.1.1, e1.ge ⟨a.1.2, a.2.2⟩⟩⟩,
      e2, ?_, fun hn => ?_⟩
    · obtain ⟨W, a1, a2, -⟩ := C.sub 𝔨 hk
      rw [← a1, ← C.op.2.2.2.2]
      refine ⟨fun a => ?_, fun a => ?_⟩
      · rw [W.eq_top_of_nonempty_interior' ⟨0,               mem_interior.2 ⟨D, fun w hw => (a2 w hw).1 (a ⟨w, hw, rfl⟩), C.op.1,
          C.op.2.2.1⟩⟩, finrank_top, Module.finrank_fin_fun]
      · rintro _ ⟨w, hw, rfl⟩
        rw [a2 w hw, Submodule.eq_top_of_finrank_eq          (W.finrank_le.antisymm ((Module.finrank_fin_fun ℂ).trans_le a))]
        trivial
    · let 𝔪 : Lie (g + r) := { 𝔩.toSubmodule ⊔               𝔨.toSubmodule with
        lie_mem' := fun {x y} hx hy => by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1  hx
          obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1  hy
          refine Submodule.mem_sup.2 ⟨_, add_mem             (add_mem (𝔩.lie_mem ha hc) ((𝔩.mem_normalizer_iff' d).1 (hn hd) a ha))
            ((𝔩.mem_normalizer_iff b).1 (hn hb)              c hc), _, 𝔨.lie_mem hb hd, ?_⟩
          rw [add_lie, lie_add, lie_add, add_assoc]          }
      have w694113 : v015092 (𝔩 ⊔ 𝔨) = v015092 𝔩 ⊔ v015092 𝔨 := by
        refine le_antisymm (Submodule.span_le.2              ?_) (sup_le (Submodule.span_mono (Set.image_mono
          (le_sup_left : 𝔩 ≤ 𝔩 ⊔ 𝔨))) (Submodule.span_mono   (Set.image_mono (le_sup_right : 𝔨 ≤ 𝔩 ⊔ 𝔨))))
        rintro _ ⟨A, hA, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1    ((sup_le (fun _ => Submodule.mem_sup_left)
          (fun _ => Submodule.mem_sup_right) :               𝔩 ⊔ 𝔨 ≤ 𝔪) hA)
        exact Submodule.mem_sup.2 ⟨_, w101330 ha,            _, w101330 hb, by ext i j; simp [toC]⟩
      obtain ⟨𝔭, hP, -⟩ := (w743280 g r).2.1
      refine ⟨⟨h.1, fun A hA => (hP A).1 ((sup_le            (fun B hB => (hP B).2 (h.2.1 B hB))
        (fun B hB => (hP B).2 (hk.2.1 B hB)) :               𝔩 ⊔ 𝔨 ≤ 𝔭) hA), fun A hA => ?_⟩, ?_⟩
      · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1      (w694113.le (w101330 hA))
        exact w694113.ge (Submodule.mem_sup.2 ⟨_, w714319    h.2.2 ha, _, w714319 hk.2.2 hb, by rw [← e]; noncomm_ring⟩)
      · show Module.finrank ℂ (w481299 _ T) + Module.finrank ℂ (w481299 _ T) = _
        rw [e2, w333653, w694113, Submodule.map_sup,         ← w333653, ← w333653]
        exact Submodule.finrank_sup_add_finrank_inf_eq       _ _
  · obtain ⟨a, ha, e⟩ := (w333653 𝔩 T).le hS
    have e1 : toC (v602622 0 0 (0 : w772616 g r ℚ) S) = v602622 0 0 0 (v708981 (w343542 S)) := by
      rw [w951127, w951127]
      ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [toC, v708981, w343542]
    have e2 : ev T (v602622 0 0 0 (v708981 (w343542 S))) = v394629 g (v708981 (w343542 S)) := by
      show w805591 T * (_ : v460876 (g + r) ℂ) * w073643 T = _
      simp [w951127, w805591, w073643, v394629, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    have w694113 := Submodule.smul_mem _ (4 : ℂ)⁻¹ (w719578 h ha)
    rw [hp, e, ← e2, ← hp, (w258653 g r T h.1).2.2.1] at w694113
    simp only [v780494, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, w822734] at w694113
    convert w694113 using 1
    rw [e1]
    match_scalars
    ring_nf
    simp only [I_sq]
    ring

end w228282.w973823
