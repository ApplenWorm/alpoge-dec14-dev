import P.M47962
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
variable {K : Type} [Field K] {S S' S'' : Set ℤ} {h y v : w295602 n K}

variable (H h) in
def w820043 (S : Set ℤ) : Submodule K (w295602 n K) := .span K {v | ∃ j ∈ S, ad H.L K h *ᵥ v = (j : K) • v}
theorem w464624 {j} (a : j ∈ S) (b : ad H.L K h *ᵥ v = (j : K) • v) : v ∈ w820043 H h S := Submodule.subset_span ⟨j, a, b⟩
theorem w783725 {W : Submodule K (w295602 n K)} (e : ∀ j ∈ S, ∀ v, ad H.L K h *ᵥ v = (j : K) • v → v ∈ W) : w820043 H h S ≤ W :=
  Submodule.span_le.2 fun v ⟨j, a, b⟩ => e j a v b
theorem w259485 (e : S ⊆ S') : w820043 H h S ≤ w820043 H h S' := Submodule.span_mono fun _ ⟨j, a, b⟩ => ⟨j, e a, b⟩
theorem w119676 {M : Type} [AddCommGroup M] [Module K M] (f : w295602 n K →ₗ[K] w295602 n K →ₗ[K] M) {W : Submodule K M}
    (e : ∀ i ∈ S, ∀ j ∈ S', ∀ y v, ad H.L K h *ᵥ y = (i : K) • y → ad H.L K h *ᵥ v = (j : K) • v → f y v ∈ W)
    (hy : y ∈ w820043 H h S) (w573381 : v ∈ w820043 H h S') : f y v ∈ W :=
  w783725 (W := W.comap (f.flip v)) (fun i a y b => w783725 (W := W.comap (f y)) (fun j c v d => e i a j c y v b d) w573381) hy
theorem w052609 (e : ∀ i ∈ S, ∀ j ∈ S', i + j ∈ S'') (hy : y ∈ w820043 H h S) (w573381 : v ∈ w820043 H h S') : ad H.L K y *ᵥ v ∈ w820043 H h S'' :=
  w119676 (mulVecBilin K K ∘ₗ w447472 H.L K) (fun i a j b y v c d => w464624 (e i a j b) (by
    have := congrArg (· *ᵥ v) (w343292 (L := H.L) h y)
    simp only [c, w758509, smul_mulVec, sub_mulVec, ← mulVec_mulVec, d, mulVec_smul] at this
    show ad H.L K h *ᵥ ad H.L K y *ᵥ v = _ • ad H.L K y *ᵥ v
    rw [Int.cast_add, add_smul, this, sub_add_cancel])) hy w573381
variable [CharZero K]
theorem w037747 (e : ∀ i ∈ S, ∀ j ∈ S', i + j ≠ 0) (hy : y ∈ w820043 H h S) (w573381 : v ∈ w820043 H h S') : y ⬝ᵥ w825663 H.L K *ᵥ v = 0 :=
  (toLinearMap₂'_apply' _ y v).symm.trans (w119676 (toLinearMap₂' K (w825663 H.L K)) (W := ⊥) (fun i a j b y v c d => by
    have := w519622 (L := H.L) h y v
    rw [c, d, mulVec_smul, smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, ← Int.cast_add] at this
    exact (toLinearMap₂'_apply' _ y v).trans ((smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (e i a j b)))) hy w573381)
theorem w738863 : ∃ N : ℕ, ∀ S, w820043 H h S ≤ w820043 H h (S ∩ Set.Ioo (-N) N) := by
  obtain ⟨N, hN⟩ := (((Module.End.finite_hasEigenvalue (toLin' (ad H.L K h))).preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  refine ⟨N + 1, fun S => w783725 fun j a v b => (em (v = 0)).elim (fun e => e ▸ zero_mem _) fun e => ?_⟩
  have := hN ⟨j, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, e⟩, rfl⟩
  exact w464624 ⟨a, by push_cast; omega, by push_cast; omega⟩ b
theorem w753623.v509967 (γ : w753623 H K) (t : ∀ v, v ∈ w820043 H h Set.univ) :
    ∃ k ∈ G H ⊤ (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K) := by
  obtain ⟨N, hN⟩ := w738863 (H := H) (h := h)
  have lo : ∀ v, v ∈ w820043 H h (Set.Ici (-N)) := fun v => w259485 (fun _ a => a.2.1.le) (hN _ (t v))
  have hi : ∀ j : ℤ, N ≤ j → ∀ v ∈ w820043 H h (Set.Ici j), v = 0 := fun j a v b =>
    w783725 (W := ⊥) (fun _ c _ _ => (c.2.2.not_ge (a.trans c.1)).elim) (hN _ b)
  have up : ∀ {z j v}, z ∈ w820043 H h (Set.Ici 1) → v ∈ w820043 H h (Set.Ici j) → ad H.L K z *ᵥ v ∈ w820043 H h (Set.Ici (j + 1)) :=
    w052609 fun i a e b => by rw [Set.mem_Ici] at *; omega
  have w110838 : ∀ z ∈ w820043 H h (Set.Ici 1), IsNilpotent (ad H.L K z) := fun z a => ⟨N + N, Matrix.ext_of_mulVec_single fun b => by
    have : ∀ m : ℕ, ad H.L K z ^ m *ᵥ Pi.single b 1 ∈ w820043 H h (Set.Ici (-N + m)) := fun m => by
      induction m with
      | zero => simpa using lo _
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, ← add_assoc]; exact up a ih
    rw [zero_mulVec]; exact hi _ (by push_cast; omega) _ (this _)⟩
  have sp : ∀ (j : ℤ) v, ∃ p ∈ w820043 H h (Set.Ici j), ∃ q ∈ w820043 H h (Set.Iio j), p + q = v := fun j v => Submodule.mem_sup.1
    (w783725 (fun i _ v b => (le_or_gt j i).elim (fun c => Submodule.mem_sup_left (w464624 (S := Set.Ici j) c b))
      fun c => Submodule.mem_sup_right (w464624 (S := Set.Iio j) c b)) (t v))
  have st : ∀ (j : ℤ), ∀ v ∈ w820043 H h (Set.Ici j), ad H.L K h *ᵥ v - (j : K) • v ∈ w820043 H h (Set.Ici (j + 1)) := fun j v a => by
    have := w783725 (W := (w820043 H h (Set.Ici (j + 1))).comap (ad H.L K h - (j : K) • 1).mulVecLin) (fun i b v c => by
      rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, c, ← sub_smul]
      exact (eq_or_lt_of_le (Set.mem_Ici.1 b)).elim (fun e => by simp [e]) fun e =>
        Submodule.smul_mem _ _ (w464624 (Set.mem_Ici.2 (Int.add_one_le_of_lt e)) c)) a
    rwa [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec] at this
  obtain ⟨h0, d, hd, c0, d1, -⟩ := γ.v675756
  have r := v011509.w546576 (Λ := ⊤) γ.w739279
  obtain ⟨y, w223984, y2⟩ := γ.w507279 r w110838 (P := w820043 H h (Set.Ici 0)) (fun v a => by
    obtain ⟨p, p1, q, w087246, rfl⟩ := sp 0 v
    rwa [mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.w825663) (a₁ := q) (a₂ := 0) (funext fun b => by
      obtain ⟨s, s1, z, w617143, e⟩ := sp 1 (Pi.single b 1)
      have := a s s1
      rw [mulVec_add, dotProduct_add, w037747 (fun i c j f => by have : 1 ≤ i := c; have : 0 ≤ j := f; omega) s1 p1, zero_add] at this
      rw [mulVec_zero, ← single_one_dotProduct b (_ *ᵥ _), ← e, add_dotProduct, this,
        w037747 (fun i c j f => by have : i < 1 := c; have : j < 0 := f; omega) w617143 w087246, zero_add, Pi.zero_apply]), add_zero]) c0
  obtain ⟨u, u1, w780697⟩ := γ.w358394 (Λ := ⊤) (ν := 1) hd c0 (fun a f => d1 a (w123341 f)) fun a f => w223984 a fun b => f ⟨trivial, b⟩
  obtain ⟨u', -, w991243, u4⟩ := γ.w340419 u1
  have m := (γ.w171840.1 u1).1
  have w595371 : ∀ v, ad H.L K y *ᵥ v = 0 → u *ᵥ v ∈ w617979 H K {0} := fun v a b c => (d1 b c).mul_right_eq_zero.1 (by
    rw [← mulVec_diagonal, ← hd, ← w780697, ← m.w059037, a, mulVec_zero, Pi.zero_apply])
  have s1 : ∀ v ∈ w820043 H h (Set.Ici 1), (ad H.L K y).mulVecLin v ∈ w820043 H h (Set.Ici 1) := fun v =>
    w052609 (fun i a e b => by rw [Set.mem_Ici] at *; omega) y2
  obtain ⟨⟨z, w617143⟩, w020316⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L K y).mulVecLin.restrict s1)).2
    fun v a => Subtype.ext (by
      rw [← one_mulVec v.1, ← u4, ← mulVec_mulVec, γ.w001271 (w595371 v.1 (congrArg Subtype.val a)) (w513018 m w991243 (w110838 _ v.2)), mulVec_zero]; rfl))
    ⟨ad H.L K y *ᵥ h, by rw [w605519]; simpa using st 0 y y2⟩
  have c1 := w595371 (h - z) (by rw [mulVec_sub, sub_eq_zero]; exact (congrArg Subtype.val w020316).symm)
  obtain ⟨s, hs⟩ := γ.w739279.w605435 c1
  have q : ∀ (i : ℕ) (j : ℤ), N ≤ j + i → ∀ v ∈ w820043 H h (Set.Ici j), ∀ a, (u *ᵥ v) a ≠ 0 → ∃ e : ℤ, j ≤ e ∧ (fun k => (H.wt a k : K)) ⬝ᵥ s = e := fun i => by
    induction i with
    | zero => exact fun j a v b c e => (e (by simp [hi j (by simpa using a) v b])).elim
    | succ i ih =>
      refine fun j a v b c e => (em _).elim (fun f => ⟨j, le_rfl, f⟩) fun f =>
        (ih (j + 1) (by push_cast at a; omega) _ (sub_mem (st j v b) (up w617143 b)) c ?_).imp fun _ p => ⟨by omega, p.2⟩
      rw [sub_right_comm, ← sub_mulVec, ← w550753, mulVec_sub, m.w059037, hs, v201174, mulVec_smul, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 f) e
  choose b hb using γ.w739279.base.1
  choose ν _ hν using fun k => q (N + N) (-N) (by push_cast; omega) _ (lo (u' *ᵥ Pi.single (b k) 1)) (b k) (by simp [mulVec_mulVec, w991243, -mulVec_single])
  have e : ∀ a, (fun k => (H.wt a k : K)) ⬝ᵥ s = (H.wt a ⬝ᵥ ν : ℤ) := fun a => by simp [dotProduct, ← hν, hb, Pi.single_apply]
  simp only [v201174, e] at hs q
  obtain ⟨w, w247127, w187560⟩ := γ.w358394 (Λ := ⊤) (ν := ν) (y := u *ᵥ h) hs c1 (fun a f => (Int.cast_ne_zero.2 f.2.ne').isUnit) fun a f => by
    rw [← mulVec_sub, sub_sub_cancel]
    exact by_contra fun p => let ⟨_, p1, p2⟩ := q N 1 (by omega) z w617143 a p; f ⟨trivial, p1.trans_eq (Int.cast_injective p2).symm⟩
  exact ⟨_, mul_mem (w828747 w247127) (w828747 u1), ν, by rw [← mulVec_mulVec, w187560, hs]⟩
theorem w336384 : w968118 := fun n l H σ => ⟨1, one_pos, fun _ K _ _ h t => by
  obtain ⟨c, -, -, hc⟩ := σ.w507285
  have γ := hc c le_rfl K (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  rw [w749008 γ.two]
  exact γ.v509967 fun v => (iSup_le fun j v a => w464624 (Set.mem_univ j) (Module.End.mem_eigenspace_iff.1 a) : _ ≤ w820043 H h _)
    (t.ge Submodule.mem_top)⟩

end w581521.w476069
