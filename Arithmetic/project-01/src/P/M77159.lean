module
public import P.M69832
public import P.M54617
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

theorem w651927.w231699 (T : w651927 g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    aeval (fun l => w223371 T (Sum.inl l)) F = algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 F) := by
  rw [w651927.w968783]
  have h : (aeval (fun l => w223371 T (Sum.inl l)) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] w660187 g).toRingHom =
      (w415910 g).comp T.ρ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 := eq_intCast ((aeval (fun l => w223371 T (Sum.inl l)) :
        MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] w660187 g).toRingHom.comp C) r
      have h2 := eq_intCast (((w415910 g).comp T.ρ).comp C) r
      simp only [RingHom.comp_apply] at h1 h2
      rw [h1, h2]
    · simp [w223371]
      rfl
  exact RingHom.congr_fun h F

theorem w651927.w297230 (T : w651927 g M) (c : w935068 g M) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (X (Sum.inl (T.w693887.symm c)))) =
      w837711 g (w252331 M c) := by
  rw [w651927.w968783, T.w527834, Equiv.apply_symm_apply, w894224]

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (w951798 (Option τ) (Option τ) a b H H).1 hab hb, hz⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : w854558 b y 0 :=
  ⟨X none, X_ne_zero _, (w951798 (Option τ) (Option τ) 1 b (X none) (X none)).1 hb
    ((w951798 (Option τ) (Option τ) 1 b (X none) (X none)).2.2.1 none), by simp⟩

open scoped Classical in
theorem w981642 {G : ℕ → ℕ} (hG : w767388 G) (hA : w247482 G) {s : ℕ} {T : w651927 g M}
    (hs : w284411 T s) (k : Fin T.r) (r : w935068 g M) :
    ∃ (N' : ℕ) (U : w935068 g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ), 0 < N' ∧ N' ≤ G^[2] s ∧
      (∀ c, v992012 (G^[2] s) (U c)) ∧
      (N' : w660187 g) * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) =
        ∑ c, algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (U c)) *
          (if w319653 c r then w837711 g (w252331 M c) else 0) := by
  classical
  obtain ⟨τ, _, y, hy, w887369⟩ := hs.sized
  have hs1 : s ≤ G s := (w767388.v269580 hG s).le
  have w417284 : 1 ≤ G s := by have := w767388.w188650 hG s; omega
  set w : (T.cone.θ ⊕ T.cone.η) → w660187 g := fun l => w223371 T (Sum.inl l) with w032782
  have w568529 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
    have h := w887369.2.1
    simp only [Fintype.card_sum] at h ⊢
    omega
  have w132578 : card (w935068 g M) ≤ s := by
    have h := w887369.2.1
    have hc : card (w935068 g M) = card T.cone.θ := (Fintype.card_congr T.w693887).symm
    simp only [Fintype.card_sum] at h
    omega
  have hθ : ∀ c, w837711 g (w252331 M c) = w (Sum.inl (T.w693887.symm c)) := fun c => by
    rw [← w651927.w297230 T c, ← w651927.w231699, aeval_X]
  have hw : (w198150.mk (w660187 g) τ y hy).w889322 (G s) w :=
    ⟨w887369.1.trans hs1, w568529.trans hs1, fun l => w968506 hs1 (w887369.2.2 (Sum.inl l))⟩
  set v : w935068 g M × Unit → w660187 g :=
    fun p => if w319653 p.1 r then w837711 g (w252331 M p.1) else 0 with w895335
  have w573381 : (w198150.mk (w660187 g) τ y hy).w889322 (G s) v := by
    refine ⟨w887369.1.trans hs1, by rw [Fintype.card_prod, Fintype.card_unit, mul_one]; omega, fun p => ?_⟩
    rw [w895335]
    dsimp only
    split_ifs
    · rw [hθ]
      exact w968506 hs1 (w887369.2.2 (Sum.inl _))
    · exact w568469 _ w417284
  set x : Unit → w660187 g := fun _ => algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k))
    with w366543
  have hx : (w198150.mk (w660187 g) τ y hy).w889322 (G s) x := by
    refine ⟨w887369.1.trans hs1, by simp only [Fintype.card_unit]; exact w417284, fun _ => ?_⟩
    refine (hA.1.1.2.1 (w198150.mk (w660187 g) τ y hy) s (T.cone.θ ⊕ T.cone.η)).1 w _
      (fun l => w887369.2.2 (Sum.inl l)) ⟨T.ch k, 1, hs.w382262.2.2.1 k, ?_, by simp, ?_⟩
    · exact (w951798 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) s s 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · rw [map_one, one_mul, w032782, w651927.w231699]
  set t₀ : w935068 g 2 := (fun j => ⟨(r.1 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩,
    fun j => ⟨(r.2 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩) with ht₀
  have w592256 : ∀ σ : w935068 g 2 → w935068 g M, w908040 σ → w319653 (σ t₀) r :=
    fun σ hσ j => ⟨(hσ t₀ j).1, (hσ t₀ j).2⟩
  obtain ⟨w186996, w057238, hρ⟩ := T.w042816 k
  set R : (w935068 g 2 → w935068 g M) → w660187 g :=
    fun σ => ∏ t ∈ Finset.univ.erase t₀, w837711 g (w252331 M (σ t)) with w758988
  set w752815 : w935068 g M → w660187 g :=
    fun c => ∑ σ, if σ t₀ = c then (w186996 σ : w660187 g) * R σ else 0 with w916880
  have w602108 : ∀ c, w837711 g (w252331 M c) ∈ w978860 w := fun c => by
    rw [hθ]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hmem : ∀ c, w752815 c ∈ w978860 w := fun c => by
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.prod_mem _ fun t _ => w602108 _)
    · exact Subalgebra.zero_mem _
  have w691744 : x () = ∑ c, w752815 c * v (c, ()) := by
    have h1 : x () = ∑ σ, (w186996 σ : w660187 g) * ∏ t, w837711 g (w252331 M (σ t)) := by
      rw [w366543]
      dsimp only
      rw [w651927.w968783]
      refine ((congrArg (w415910 g) hρ).trans
        (w510949 w186996 fun σ => (w890875 M σ).1)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_intCast, w890875]
      simp [map_prod]
    rw [h1, w916880]
    dsimp only
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h0 : w186996 σ = 0
    · simp [h0]
    · rw [w895335]
      dsimp only
      simp only [w592256 σ (w057238 σ h0), ↓reduceIte]
      rw [w758988]
      dsimp only
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  obtain ⟨N', a, hpos, hle, w700477, heq⟩ := hA.2.2.2.1 (w198150.mk (w660187 g) τ y hy) (G s)
    (T.cone.θ ⊕ T.cone.η) (w935068 g M) Unit w v x hw w573381 hx (by omega)
    ⟨fun c => ⟨w752815 c, hmem c⟩, fun _ => w691744⟩
  refine ⟨N', a, hpos, hle, w700477, ?_⟩
  have h := heq ()
  rw [w366543] at h
  dsimp only at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [w032782, w651927.w231699]

end w439130.w611278.w808686
