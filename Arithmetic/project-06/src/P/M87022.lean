module
public import P.M67838
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w232270
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

private theorem v994837 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [w439130.V.v294081.val, hx]

theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [v994837 z hx, v994837 z hy, v994837 z (add_mem hx hy), ← map_add]
  rfl

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [v994837 z hx, v994837 z hy, v994837 z (mul_mem hx hy), ← map_mul]
  rfl

private theorem v767216 : z.val 0 = 0 := by
  rw [v994837 z z.A.zero_mem]
  exact map_zero z.φ

private theorem v511997 : z.val 1 = 1 := by
  rw [v994837 z z.A.one_mem]
  exact map_one z.φ

theorem v082918 {σ : Type} (s : Finset σ) (x : σ → K) (hx : ∀ i ∈ s, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v767216 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      v854966 z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

theorem v122144 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (v767216 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← v939105 z hx hx', mul_inv_cancel₀ hx0, v511997 z]
end Values

private theorem v834441 (𝒢 : Germ ℚ) {x y : 𝒢.K} (hx : x ∈ 𝒢.z.A) (hy : y ∈ 𝒢.z.A) (h : 𝒢.z.val y ≠ 0) :
    x / y ∈ 𝒢.z.A ∧ 𝒢.z.val (x / y) = 𝒢.z.val x / 𝒢.z.val y := by
  have hy' := 𝒢.isLocal y hy h
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_mem hx hy', by rw [v939105 _ hx hy', v122144 _ hy hy' h]⟩

private theorem w910200 {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (c : σ → K)
    (w : σ → Derivation ℚ K K) (x : K) : (∑ k ∈ s, c k • w k) x = ∑ k ∈ s, c k * w k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.v938478 𝒢')

theorem w631600 {y : 𝒢.K} (hy : y ∈ 𝒢.z.A) : ε.j y ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j y) = 𝒢.z.val y := by
  obtain ⟨h₁, h₂⟩ := ε.val y hy
  exact ⟨h₁, by simpa using h₂⟩

variable {a X L r : ℕ} {ι : Type} [Fintype ι] {n : ℕ} (f : ι → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (v' : Fin r ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)

private theorem w319369 (w333706 : w311652) (hR : 𝒢.w131981 a X L 2) (w573381 : 𝒢.v810589 X L v) (hf : 𝒢.v502187 a X L f)
    (k : Fin r) (l : ι) :
    v k (f l) / f l ∈ 𝒢.z.A ∧ 𝒢.z.val (v k (f l) / f l) = 𝒢.z.val (v k (f l)) / 𝒢.z.val (f l) :=
  v834441 𝒢 ((w333706 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v k) hR (hf.2 l).1 (w573381.2 k)).1 (hf.2 l).1.1 (hf.2 l).2

omit [Fintype ι] in
private theorem w031881 (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) :
    (Matrix.of fun k b => v' (.inl k) (ε.j (f (I b))) / ε.j (f (I b))) =
      ε.j.mapMatrix (Matrix.of fun k b => v k (f (I b)) / f (I b)) := by
  ext k b
  simp [hlift, map_div₀]

private theorem w803519 (w333706 : w311652) (hR : 𝒢.w131981 a X L 2) (w573381 : 𝒢.v810589 X L v)
    (hf : 𝒢.v502187 a X L f) (w557112 : (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I).det ≠ 0) :
    (Matrix.of fun k b => v k (f (I b)) / f (I b)).det ≠ 0 := by
  have hm := fun k b => w319369 f v w333706 hR w573381 hf k (I b)
  let N : Matrix (Fin r) (Fin r) 𝒢.z.A := Matrix.of fun k b => ⟨_, (hm k b).1⟩
  have h₁ : (Matrix.of fun k b => v k (f (I b)) / f (I b)) = 𝒢.z.A.subtype.mapMatrix N := by
    ext k b
    rfl
  have h₂ : w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I = 𝒢.z.φ.mapMatrix N := by
    ext k b
    simp only [w544777, Germ.w581994, Matrix.of_apply, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, N]
    rw [← v994837 _ (hm k b).1]
    exact (hm k b).2.symm
  intro h₀
  rw [h₁, ← RingHom.map_det] at h₀
  have hN : N.det = 0 := by simpa using h₀
  apply w557112
  rw [h₂, ← RingHom.map_det, hN, map_zero]

theorem w748504 (w333706 : w311652) (hR : 𝒢.w131981 a X L 2) (w573381 : 𝒢.v810589 X L v) (hf : 𝒢.v502187 a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (w557112 : (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I).det ≠ 0) :
    (Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))).det ≠ 0 := by
  rw [w031881 ε f I v v' hlift, ← RingHom.map_det]
  exact (map_ne_zero ε.j).2 (w803519 f I v w333706 hR w573381 hf w557112)

omit [Fintype ι] in
private theorem w119196 (g : Fin r → 𝒢'.K) (k : Fin r) :
    w563317 (ε.j ∘ f ∘ I) g (v' (.inl k)) =
      ((Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))) *ᵥ g) k := by
  simp only [w563317, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem w468145 (w333706 : w311652) (hR : 𝒢.w131981 a X L 2) (w573381 : 𝒢.v810589 X L v) (hf : 𝒢.v502187 a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (g : Fin r → 𝒢'.K) (hg : ∀ b, g b ∈ 𝒢'.z.A) (a : Fin r) :
    w563317 (ε.j ∘ f ∘ I) g (v' (.inl a)) ∈ 𝒢'.z.A ∧
      𝒢'.z.val (w563317 (ε.j ∘ f ∘ I) g (v' (.inl a))) =
        (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I *ᵥ (𝒢'.z.val ∘ g)) a := by
  have hm := fun b => w319369 f v w333706 hR w573381 hf a (I b)
  have heq : w563317 (ε.j ∘ f ∘ I) g (v' (.inl a)) = ∑ b, g b * ε.j (v a (f (I b)) / f (I b)) := by
    simp only [w563317, Function.comp_apply, hlift, map_div₀]
  have hmem : ∀ b ∈ Finset.univ, g b * ε.j (v a (f (I b)) / f (I b)) ∈ 𝒢'.z.A :=
    fun b _ => mul_mem (hg b) (w631600 ε (hm b).1).1
  rw [heq]
  refine ⟨𝒢'.z.A.sum_mem hmem, ?_⟩
  rw [v082918 _ _ _ hmem]
  simp only [Matrix.mulVec, dotProduct, w544777, Germ.w581994, Matrix.of_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [v939105 _ (hg b) (w631600 ε (hm b).1).1, (w631600 ε (hm b).1).2, (hm b).2, mul_comm]

theorem w657843 (w333706 : w311652) (hR : 𝒢.w131981 a X L 2) (w573381 : 𝒢.v810589 X L v)
    (hf : 𝒢.v502187 a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (w557112 : (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I).det ≠ 0) (y : Fin r → 𝒢'.K) :
    ∃ d ∈ Submodule.span 𝒢'.K (Set.range v'), ∀ i, d (ε.j (f (I i))) / ε.j (f (I i)) = y i := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have w584815 : IsUnit M.det := isUnit_iff_ne_zero.2 (w748504 ε f I v v' w333706 hR w573381 hf hlift w557112)
  set c := y ᵥ* M⁻¹
  refine ⟨∑ k, c k • v' (.inl k),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun i => ?_⟩
  have hc : c ᵥ* M = y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M w584815, Matrix.vecMul_one]
  rw [← hc, w910200, Finset.sum_div]
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, mul_div_assoc]

theorem w517746 (w333706 : w311652) (hR : 𝒢.w131981 a X L 2) (w573381 : 𝒢.v810589 X L v)
    (hf : 𝒢.v502187 a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (w557112 : (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I).det ≠ 0) (γ g : Fin r → 𝒢'.K)
    (h : ∀ a, w563317 (ε.j ∘ f ∘ I) γ (v' (.inl a)) = w563317 (ε.j ∘ f ∘ I) g (v' (.inl a))) : γ = g := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have w584815 : IsUnit M.det := isUnit_iff_ne_zero.2 (w748504 ε f I v v' w333706 hR w573381 hf hlift w557112)
  have w975856 : M *ᵥ γ = M *ᵥ g := funext fun k => by
    rw [hM, ← w119196 ε f I v', ← w119196 ε f I v', h k]
  calc γ = M⁻¹ *ᵥ (M *ᵥ γ) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M w584815, Matrix.one_mulVec]
    _ = g := by rw [w975856, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M w584815, Matrix.one_mulVec]

theorem w518554 (w333706 : w311652) (hR : 𝒢.w131981 a X L 2) (w573381 : 𝒢.v810589 X L v)
    (hf : 𝒢.v502187 a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hnew : ∀ y i, v' (.inr i) (ε.j y) = 0)
    (w557112 : (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I).det ≠ 0) {τ : Type} (c : τ → 𝒢'.K)
    (hc : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) (d : Derivation ℚ 𝒢'.K 𝒢'.K)
    (hd : d ∈ Submodule.span 𝒢'.K (Set.range v')) (w641150 : ∀ i, d (ε.j (f (I i))) = 0) (hdc : ∀ i, d (c i) = 0) :
    d = 0 := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have w584815 : IsUnit M.det := isUnit_iff_ne_zero.2 (w748504 ε f I v v' w333706 hR w573381 hf hlift w557112)
  obtain ⟨coef, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
  have happ : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = ∑ k, coef (.inl k) * v' (.inl k) (ε.j x) := by
    intro x
    rw [w910200, Fintype.sum_sum_type]
    simp [hnew]
  have w579418 : (coef ∘ Sum.inl) ᵥ* M = 0 := funext fun i => by
    simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Function.comp_apply, Pi.zero_apply, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [← happ, w641150 i, zero_div]
  have hinl : coef ∘ Sum.inl = 0 := by
    rw [← Matrix.vecMul_one (coef ∘ Sum.inl), ← Matrix.mul_nonsing_inv M w584815, ← Matrix.vecMul_vecMul, w579418,
      Matrix.zero_vecMul]
  have w225853 : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = 0 := by
    intro x
    rw [happ]
    exact Finset.sum_eq_zero fun k _ => by simp [show coef (.inl k) = 0 from congrFun hinl k]
  refine w997786.w181630 w333706 𝒢' _ fun k => ?_
  by_cases hk : k ∈ Set.range ε.e
  · obtain ⟨i, rfl⟩ := hk
    rw [ε.coord]
    exact w225853 _
  · obtain ⟨t, ht⟩ := hc k hk
    rw [← ht]
    exact hdc t

section w738162
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (t g : κ → K)

private theorem w933468 (x y : Derivation ℚ K K) : w563317 t g (x + y) = w563317 t g x + w563317 t g y := by
  simp only [w563317, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

private theorem w227809 (c : K) (x : Derivation ℚ K K) : w563317 t g (c • x) = c * w563317 t g x := by
  simp only [w563317, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem w522401 : w563317 t g 0 = 0 := by
  simp [w563317]
end w738162

theorem w800737 {K κ κ' μ : Type} [Field K] [CharZero K] [Fintype κ] [Fintype κ'] (t g : κ → K)
    (t' g' : κ' → K) (e : μ → Derivation ℚ K K) (h : ∀ m, w563317 t g (e m) = w563317 t' g' (e m))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range e)) : w563317 t g d = w563317 t' g' d := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact h m
  | zero => rw [w522401, w522401]
  | add x y _ _ hx hy => rw [w933468, w933468, hx, hy]
  | smul c x _ hx => rw [w227809, w227809, hx]

theorem w265999 {K ι κ : Type} [Field K] [Fintype κ] [DecidableEq κ] {R : ℕ} (hR : 0 < R)
    (f : ι → K) (γ : κ → K) (l : κ) (hl : γ l = 1) (h : w700153 R f γ) (i : κ) (hi : i ≠ l) :
    γ i ∈ Set.range f ∨ γ i + 1 ∈ Set.range f := by
  have h₁ := h l (fun j => if j = i then 1 else 0) fun j => by split_ifs <;> (simp; try omega)
  have h₂ := h l (fun j => (if j = i then 1 else 0) + if j = l then 1 else 0) fun j => by
    by_cases hji : j = i
    · subst hji
      simp [hi]
      omega
    · by_cases hjl : j = l <;> (simp [hji, hjl, Ne.symm hi]; try omega)
  simp only [hl, div_one, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.cast_add, add_mul, Finset.sum_add_distrib] at h₁ h₂
  rcases h₁ with h₁ | h₁
  · right
    rcases h₂ with h₂ | h₂
    · rw [h₁, zero_add] at h₂
      exact absurd h₂ one_ne_zero
    · exact h₂
  · exact Or.inl h₁

end w439130.V.w121505.w232270
