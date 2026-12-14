import P.M31021
import P.M78705
import P.M56834

set_option autoImplicit false
noncomputable section
namespace w228282.w334846
open Matrix Complex w810138 Filter Topology Metric MvPolynomial w228282.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w200442 {m n m' n' : Type} (φ : Matrix m n ℚ → Matrix m' n' ℚ)
    (hφ : ∀ i j, (∀ A, φ A i j = 0) ∨ ∃ a b, ∀ A, φ A i j = A a b) {U : Submodule ℚ (Matrix m n ℚ)}
    {U' : Submodule ℚ (Matrix m' n' ℚ)} {N : ℕ} (h : w591806 U N) (e : ∀ A', A' ∈ U' ↔ ∃ A ∈ U, A' = φ A) : w591806 U' N := by
  have lin : IsLinearMap ℚ φ := ⟨fun A B => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z],
    fun c A => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z]⟩
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := (e _).1 hA'
  refine (Submodule.mem_comap (f := lin.mk' φ) (x := A)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, b, rfl⟩
  have : ∀ i j, ∃ z : ℤ, |z| ≤ N ∧ (z : ℚ) = φ (B.map Int.cast) i j := fun i j => by
    rcases hφ i j with z | ⟨a, c, z⟩
    exacts [⟨0, by simp, by simp [z]⟩, ⟨B a c, b a c, (z (B.map Int.cast)).symm⟩]
  choose B' w747348 w583709 using this
  exact Submodule.subset_span ⟨(e _).2 ⟨_, a, rfl⟩, Matrix.of B', w747348, Matrix.ext w583709⟩
theorem w860859 (l : w326116) (g : ℕ) {𝔲 : Sub r} {N : ℕ} (h : w591806 𝔲 N) : w117227 (v482476 g 𝔲) N := by
  refine ⟨1, w822929 l (M := 0) (one_mem _), le_trans (w200442 (U' := (v482476 g 𝔲).toSubmodule) (v602622 0 0 (0 : w772616 g r ℚ))
    (fun i j => ?_) h ((l.w057649 g r).2.2.1 𝔲)) (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨a, B, b, ?_⟩)⟩
  · obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
      first
      | (refine .inl fun A => ?_; simp [v602622, w683382]; done)
      | (refine .inr ⟨i, j, fun A => ?_⟩; simp [v602622, w683382])
  · rw [inv_one, show v886128 (1 : w467740 (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul,
      Matrix.mul_one]
    exact c

theorem w267972 (G : w486896) (l : w326116) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hs : w591806 𝔲 N₀) : ∀ (𝔥 : Lie (g + r)) T₀ N, w668408 𝔥 T₀ → w117227 𝔥 N →
    ∃ w643958, w117227 w643958 (N + N₀) ∧ ∀ T ∈ w982834 g r, w668408 w643958 T ↔ ∃ T' ∈ v460018 (v482476 g 𝔲) T, w668408 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.w057649 g r
  obtain ⟨γ₀, w586492, g1⟩ := w860859 l g hs
  have ce : ∀ γ : w467740 (g + r), w419489 γ → ∀ A ∈ v482476 g 𝔲, v886128 γ.1 * A * v886128 γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.w051665 g r).2.2.1 γ h
    have := (((l.w051665 g r).1 ℚ).2.2 _ ((G.f.w586532 g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [w238469])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← w231131, mul_inv_cancel]
    simp [w601501, v886128]
  intro 𝔥 T₀ N h ⟨γ, s1, s2⟩
  have nm := w182339 l 𝔲 h.2.1
  obtain ⟨w643958, e⟩ : ∃ w643958 : Lie (g + r), w643958.toSubmodule = (v482476 g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((v482476 g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : v482476 g 𝔲 ≤ w643958 := fun _ h => e.ge (Submodule.mem_sup_left h)
  have w079641 : 𝔥 ≤ w643958 := fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨𝔭, p1, -⟩ := (l.w556812 g r).2.1
  refine ⟨w643958, ⟨γ, s1, e.trans_le (sup_le (g1.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨l1 a, B, fun i j =>
    (b i j).trans (by omega), by rw [c, ce _ w586492 A a, ce _ s1 A a]⟩)) (s2.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ =>
      ⟨w079641 a, B, fun i j => (b i j).trans (by omega), c⟩)))⟩, fun T hT => ⟨fun a => ?_, fun ⟨T', a, b⟩ => ⟨hT, fun A hA =>
        (p1 A).1 (e.trans_le (sup_le (c := 𝔭.toSubmodule) (fun B hB => (p1 B).2 ((((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲
          hu).2.1.2.1 B hB)) fun B hB => (p1 B).2 (h.2.1 B hB)) hA), by
      simpa using sub_mem (w819045 w079641 b.2.2) (w819045 l1 a.2)⟩⟩⟩
  obtain ⟨Y, w223984, Y', y2, w501625⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := v015092 (v482476 g 𝔲) ⊔ v015092 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show toC (a + b) = toC a + toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) a.2.2)
  have z : ∀ t (S S' : w599178 r ℂ), v602622 0 0 (0 : w772616 g r ℂ) S + t • v602622 0 0 (0 : w772616 g r ℂ) S' = v602622 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : v602622 0 0 (0 : w772616 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, w747348, rfl⟩ : ∃ S : w599178 r ℂ, S.IsSymm ∧ Y = v602622 0 0 0 S := by
    clear w501625
    induction w223984 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
        simp [toC, v602622, w683382]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (l.w176739 g r).2.1 _ hT.2 (w340883 T) _ (((l.w176739 g r).1 T hT).2.1.add (w747348.smul (I / 2)))
  have w383179 := (l.w751528 g r _ c1).2.2.1
  rw [c2, w915672, w905775, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at w383179
  have w550517 := w383179.trans (Eq.trans (by simp [v918804]) ((congrArg (· + (-1 : ℂ) • v602622 0 0 0 S) (l.w751528 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [w550517, add_sub_cancel_left]; exact Submodule.smul_mem _ _ w223984⟩, c1, h.2.1, by
    rw [w550517, ← w501625]; simpa using y2⟩

theorem w216120 (G : w486896) (l : w326116) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hn : w591806 𝔲 N₀) (g₁ r₁ : ℕ) :
    ∀ (𝔥 : Lie ((g₁ + g) + (r₁ + r))) X N, w668408 𝔥 X → w117227 𝔥 N → ∃ w643958, w117227 w643958 (N + N₀) ∧ ∀ s ∈ w982834 g₁ r₁, ∀ T ∈ w982834 g r,
      w668408 w643958 (w228578 s T) ↔ ∃ T' ∈ v460018 (v482476 g 𝔲) T, w668408 𝔥 (w228578 s T') := by
  have hu' : ∀ S ∈ 𝔲.map (w255345 ℚ r₁ r), S.IsSymm := by
    rintro _ ⟨S, h, rfl⟩
    exact (IsSymm.fromBlocks isSymm_zero transpose_zero (hu S h)).submatrix _
  have e1 : w821985 ℂ (𝔲.map (w255345 ℚ r₁ r)) = (w821985 ℂ 𝔲).map (w255345 ℂ r₁ r) := by
    rw [w821985, w821985, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun S => Matrix.ext fun i j => ?_)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [w255345]
  have e2 : ∀ (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) S, w228578 s (T + v394629 g S) = w228578 s T + v394629 (g₁ + g) (w255345 ℂ r₁ r S) :=
    fun s T S => by
      rw [← one_smul ℂ (v394629 g S), w058403, one_smul]
      congr 1
      ext i j
      obtain ⟨i | i, rfl⟩ := (w573246 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g₁ r₁ g r).surjective j <;>
        rw [w228578, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [w255345, v394629, w573246]
  have hn' : w591806 (𝔲.map (w255345 ℚ r₁ r)) N₀ := w200442 (w255345 ℚ r₁ r) (fun i j => by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    exacts [.inl fun A => by simp [w255345], .inl fun A => by simp [w255345], .inl fun A => by simp [w255345],
      .inr ⟨i, j, fun A => by simp [w255345]⟩]) hn fun A => exists_congr fun _ => and_congr_right' eq_comm
  refine fun 𝔥 X N h1 h2 => (w267972 G l hu' hn' 𝔥 X N h1 h2).imp fun w643958 h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.w055765 g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.w556812 _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.w556812 _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

theorem w080628 (G : w486896) (l : w326116) (X : w228282.B.v479324) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) {𝔲 : Sub r}
    (Z : w380327 g r M 𝔲) {γ : w467740 (g + r)} (hγ : w419489 γ) : ∃ Z' : w380327 g r M 𝔲, (∀ i, (Z'.β' i).degree = 4 * M * (Z.β' i).degree) ∧ ∀ δ ∈ w457624 g r M, ∀ T ∈ Z.v129527 ∩ Z.Z,
      v089970 (γ * δ).1 T ∈ Z'.v129527 ∩ Z'.Z := by
  obtain ⟨π, n, h2⟩ := X.w536674 hM hd hγ
  have h1 : ∀ k, ex (n k / (4 * M)) ^ (4 * M) = 1 := fun k => by
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [w228282.B.w118667, ← w228282.B.w158689 (n k)]
    congr 1
    push_cast
    field_simp
  have e0 : 0 < 4 * M := by omega
  generalize 4 * M = e at h1 e0 ⊢
  have t := w228282.N.w731930 (fun _ : w570889 r => π) e
  refine ⟨⟨_, _, fun i => (t _).1.trans ((congrArg _ (Z.deg i)).trans (t _).1.symm), fun S hS a => Z.ind S hS fun i =>
    ⟨Z.deg i, fun S' b => mul_left_cancel₀ (Nat.cast_ne_zero.2 e0.ne') (((t _).2.1 fun o => v821038 o ⬝ᵥ S' *ᵥ v821038 o).symm.trans
      (((a i).2 S' b).trans ((t _).2.1 fun o => v821038 o ⬝ᵥ S' *ᵥ v821038 o)))⟩⟩, fun i => (t _).1, fun δ hδ T ⟨⟨a, b⟩, c⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := (w841755.mem δ).1 hδ
  obtain ⟨u, -, d3⟩ := d2 T a
  obtain ⟨s, -, w485701⟩ := h2 _ (w893910 G l d1 a)
  rw [← w963817 G l d1 hγ a, d3] at w485701
  have m := w893910 G l (w698765 l hγ d1) a
  have w531433 : ∀ k : w247873 g r M, co M (v089970 (γ * δ).1 T) (k.1, π k.2) ^ e = (s * u) ^ e * co M T k ^ e := fun k => by
    rw [w485701, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow, h1, mul_one, mul_pow, mul_pow, mul_assoc]
  have w644158 : (s * u) ^ e ≠ 0 := fun z => ((w841755.off _ m).2 none).elim fun k hk => pow_ne_zero e hk (by
    simpa [z] using w531433 (none, π.symm k))
  have w933416 := fun β => (t β).2.2 _ _ _ w531433
  exact ⟨⟨m, fun i => ⟨(w933416 _).trans_ne (mul_ne_zero (pow_ne_zero _ w644158) (pow_ne_zero _ (b i).1)), (w933416 _).trans_ne
    (mul_ne_zero (pow_ne_zero _ w644158) (pow_ne_zero _ (b i).2))⟩⟩, m, funext fun i => (w933416 _).trans
      ((congrArg₂ (_ ^ · * · ^ e) (Z.deg i) (congrFun c.2 i)).trans (w933416 _).symm)⟩

end w228282.w334846
