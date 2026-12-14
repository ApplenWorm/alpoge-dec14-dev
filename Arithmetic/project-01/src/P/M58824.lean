import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.v261831
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem w305434 (n : ℕ+) (a b : Matrix ι ι w603599) : w293067 n (a * b) = w293067 n a * w293067 n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp w603599.subtype)

def w357067 (L : w911996 Γ ι) (c : Γ →* Γ) (n : ℕ+) : AddSubgroup (ι ⊕ ι → ZMod n) where
  carrier := {v | (∀ i, v (Sum.inl i) = v (Sum.inr i)) ∧
    ∀ s, w293067 n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl) = w293067 n (L.ρ s) *ᵥ (v ∘ Sum.inl)}
  zero_mem' := by
    refine ⟨fun _ => rfl, fun s => ?_⟩
    have e : ((0 : ι ⊕ ι → ZMod n) ∘ Sum.inl) = 0 := rfl
    rw [e, mulVec_zero, mulVec_zero]
  add_mem' {v w} w573381 hw := by
    refine ⟨fun i => ?_, fun s => ?_⟩
    · simp [w573381.1 i, hw.1 i]
    · have e : (v + w) ∘ Sum.inl = v ∘ Sum.inl + w ∘ Sum.inl := rfl
      rw [e, mulVec_add, mulVec_add, w573381.2 s, hw.2 s]
  neg_mem' {v} w573381 := by
    refine ⟨fun i => ?_, fun s => ?_⟩
    · simp [w573381.1 i]
    · have e : (-v) ∘ Sum.inl = -(v ∘ Sum.inl) := rfl
      rw [e, mulVec_neg, mulVec_neg, w573381.2 s]

theorem w545224 (L : w911996 Γ ι) (c : Γ →* Γ) (n : ℕ+) (v : ι ⊕ ι → ZMod n) : v ∈ w357067 L c n ↔
    (∀ i, v (Sum.inl i) = v (Sum.inr i)) ∧
      ∀ s, w293067 n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl) = w293067 n (L.ρ s) *ᵥ (v ∘ Sum.inl) := Iff.rfl

theorem w006465 (L : w911996 Γ ι) (c : Γ →* Γ) (n : ℕ+) : Stab (L.v078602 (L.w199037 c)) n (w357067 L c n) := by
  intro s v w573381
  rw [w545224] at w573381
  obtain ⟨h1, h2⟩ := w573381
  have ev : v ∘ Sum.inr = v ∘ Sum.inl := funext fun i => (h1 i).symm
  have hr : w293067 n ((L.v078602 (L.w199037 c)).ρ s) = fromBlocks (w293067 n (L.ρ s)) 0 0 (w293067 n (L.ρ (c s))) := by
    ext (a | a) (b | b) <;> rfl
  rw [hr, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, ev, w545224]
  refine ⟨fun i => ?_, fun t => ?_⟩
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h2 s]
  · rw [Sum.elim_comp_inl]
    calc w293067 n (L.ρ (c t)) *ᵥ (w293067 n (L.ρ s) *ᵥ (v ∘ Sum.inl))
        = w293067 n (L.ρ (c t)) *ᵥ (w293067 n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl)) := by rw [h2 s]
      _ = w293067 n (L.ρ (c (t * s))) *ᵥ (v ∘ Sum.inl) := by rw [mulVec_mulVec, ← w305434, map_mul, map_mul]
      _ = w293067 n (L.ρ (t * s)) *ᵥ (v ∘ Sum.inl) := h2 (t * s)
      _ = w293067 n (L.ρ t) *ᵥ (w293067 n (L.ρ s) *ᵥ (v ∘ Sum.inl)) := by rw [mulVec_mulVec, ← w305434, map_mul]

theorem w647514 (q : ι → ℤ) (k : ι) : ∃ x : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ,
    (∀ m, x *ᵥ m = (m (Sum.inl k) - m (Sum.inr k)) • Sum.elim q q) ∧
      ∑ i, x (Sum.inl i) (Sum.inl i) = q k := by
  refine ⟨of fun a b => Sum.elim q q a * Sum.elim (Pi.single k 1) (-Pi.single k 1) b, fun m => ?_, ?_⟩
  · funext a
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] <;> ring
  · simp [Pi.single_apply]

theorem w073096 (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) :
    (A * fromBlocks 1 0 0 0).trace = ∑ i, A (Sum.inl i) (Sum.inl i) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem w049706 (L : w911996 Γ ι) (c : Γ →* Γ) :
    (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0) ∈ Hom (L.v078602 (L.w199037 c)) (L.v078602 (L.w199037 c)) ⊥ := by
  refine ⟨?_, fun s hs => ?_⟩
  · show v930430 ℝ (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0) * fromBlocks L.j 0 0 (-L.j) =
      fromBlocks L.j 0 0 (-L.j) * v930430 ℝ (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0)
    simp [v930430, fromBlocks_map, fromBlocks_multiply]
  · rw [Subgroup.mem_bot] at hs
    subst hs
    simp

theorem v034485 (L : w911996 Γ ι) (c : Γ →* Γ) (hj : L.j * L.j = -1) (y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
    (hy : y ∈ Hom (L.v078602 (L.w199037 c)) (L.v078602 (L.w199037 c)) ⊥) : ∑ i, y (Sum.inr i) (Sum.inl i) = 0 := by
  have hy1 : v930430 ℝ y * fromBlocks L.j 0 0 (-L.j) = fromBlocks L.j 0 0 (-L.j) * v930430 ℝ y := hy.1
  set C : Matrix ι ι ℝ := of fun i k => (y (Sum.inr i) (Sum.inl k) : ℝ) with w517777
  have hC : C * L.j = -(L.j * C) := by
    ext i k
    have := congrFun (congrFun hy1 (Sum.inr i)) (Sum.inl k)
    simp [mul_apply, Fintype.sum_sum_type, v930430] at this
    simp [C, mul_apply, this]
  have e1 : C.trace = (L.j * (C * L.j)).trace := by
    rw [hC, Matrix.mul_neg, ← Matrix.mul_assoc, hj, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  have e2 : (L.j * (C * L.j)).trace = -C.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hj, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h0 : C.trace = 0 := by linarith
  have : ((∑ i, y (Sum.inr i) (Sum.inl i) : ℤ) : ℝ) = 0 := by
    rw [← h0]; simp [C, Matrix.trace]
  exact_mod_cast this

end w872523.P.v261831

open w872523 w872523.P.v261831 Matrix in
theorem w872523.P.tor : w872523.w804198 := by
  intro Γ ι _ _ _ L c X hj hA n
  obtain ⟨N, w595136, hNX, hN⟩ := hA n (w357067 L c n) (w006465 L c n)
  refine ⟨N, w595136, hNX, fun p hp => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ι → ℤ, ∀ i, ((q i : ℤ) : ZMod n) = p i :=
    ⟨fun i => (ZMod.intCast_surjective (p i)).choose, fun i => (ZMod.intCast_surjective (p i)).choose_spec⟩
  funext k
  obtain ⟨x, hx, hxd⟩ := w647514 q k
  have hkx : w646443 n (w357067 L c n) x := by
    intro m hm
    rw [w545224] at hm
    have w062960 : ((m (Sum.inl k) - m (Sum.inr k) : ℤ) : ZMod n) = 0 := by
      have h := hm.1 k
      push_cast
      rw [h, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 w062960
    refine ⟨t • Sum.elim q q, ?_, ?_⟩
    · rw [w545224]
      refine ⟨fun i => by simp, fun s => ?_⟩
      have e : (fun i => (((t • Sum.elim q q) i : ℤ) : ZMod n)) ∘ Sum.inl = (t : ZMod n) • p := by
        funext i; simp [hq]
      rw [e, mulVec_smul, mulVec_smul, hp s]
    · rw [hx, ht]
      funext a
      simp [mul_assoc]
  obtain ⟨y, hy, w026327, w592256⟩ := hN x hkx
  have h3 : (N : ℤ) * q k = ∑ i, y (Sum.inl i) (Sum.inl i) := by
    have h := w592256 _ (w049706 L c)
    rw [w073096] at h
    have e : ∀ i, (N • x - y) (Sum.inl i) (Sum.inl i) =
        (N : ℤ) * x (Sum.inl i) (Sum.inl i) - y (Sum.inl i) (Sum.inl i) := fun i => by
      rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]
    simp only [e, Finset.sum_sub_distrib] at h
    rw [← Finset.mul_sum, hxd] at h
    linarith
  have h1 : ∀ i, (y (Sum.inl i) (Sum.inl i) : ZMod n) = y (Sum.inr i) (Sum.inl i) := by
    intro i
    have e0 : (fun a => ((((n : ℕ) • Pi.single (Sum.inl i) (1 : ℤ) : ι ⊕ ι → ℤ) a : ℤ) : ZMod n)) = 0 := by
      funext a; simp
    obtain ⟨m', hm', w895458⟩ := w026327 _ (e0 ▸ (w357067 L c n).zero_mem)
    have hcol : ∀ a, y a (Sum.inl i) = m' a := by
      intro a
      have h := congrFun w895458 a
      rw [mulVec_smul, mulVec_single_one] at h
      simp only [Pi.smul_apply, Matrix.transpose_apply, nsmul_eq_mul] at h
      exact mul_left_cancel₀ (by positivity) h
    rw [w545224] at hm'
    have h := hm'.1 i
    rw [hcol, hcol]
    exact h
  show N • p k = 0
  rw [← hq k, nsmul_eq_mul]
  have h5 : (((N : ℤ) * q k : ℤ) : ZMod n) = 0 := by
    rw [h3, Int.cast_sum, Finset.sum_congr rfl (fun i _ => h1 i), ← Int.cast_sum, v034485 L c hj y hy, Int.cast_zero]
  simpa using h5
