import P.M17472
import P.M63434
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w882135
open w581521 Matrix w399838.w060607 Submodule
open w581521.Top (w559729)
open w581521.LT.M (v208099 w032377 w592866 w980156 w162223 w133160 w208015)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F G : Sc} {R n r : ℕ} {L : w148367 n} {ι σ τ : Type} [Fintype ι] [DecidableEq ι] {E : w559729} {h : ι → ℂ} {J : w295602 n ℝ}

theorem w652651 [Fintype σ] [DecidableEq σ] (g : w265480 F) (b : w524132 R) (c : Fintype.card σ ≤ R) (ψ : τ → (σ → ℚ) →+ ℂ)
    (m : ∀ t s, w123946 R (ψ t (Pi.single s 1))) {x : σ → ℚ} (e : ∀ t, ψ t x = 0) :
    x ∈ span ℚ {y | (∀ t, ψ t y = 0) ∧ w734571 (F R) y} := by
  have z := (K.v783589.w153067 σ R (Set.range fun t s => ψ t (Pi.single s 1)) b c (by rintro _ ⟨t, rfl⟩ k; exact m t k.1)).1
  have U : ∀ y : σ → ℚ, (∀ l ∈ Set.range fun t s => ψ t (Pi.single s 1), l ⬝ᵥ (fun i => (y i : ℂ)) = 0) ↔ ∀ t, ψ t y = 0 :=
    fun y => Set.forall_mem_range.trans (forall_congr' fun t => Eq.congr_left (by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_rat_smul, Rat.smul_def, dotProduct, mul_comm]))
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {y | (∀ t, ψ t y = 0) ∧ w734571 (F R) y}).toAddSubgroup).2
    (fun y a => subset_span (s := {y | (∀ t, ψ t y = 0) ∧ w734571 (F R) y}) ⟨(U y).1 a.1, fun i => ?_⟩)
    (z _ ((U _).2 fun t => by rw [map_rat_smul, e, smul_zero]) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact w511838 (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (w476376 (F := F) g R (k := 1)))) (w583709 (w774495 (F := F) g b))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem w029846 (g : w265480 F) (b : w524132 R) {q : ℚ} (h : w123946 R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q ∧ |z| ≤ F R := by
  have w := (K.v783589.w085240 _ _ (w174985 (Rat.castHom ℂ) h)).2.2.2.2.2.2 _ rfl
  obtain ⟨t, e⟩ := Nat.dvd_factorial q.den_pos w.1
  refine ⟨t * q.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring, ?_⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ e.symm))) w.2 (abs_nonneg _)
    (Int.natCast_nonneg _)).trans (by exact_mod_cast (w693945.v665522 b (w693945.w249014 (j := 0) b le_rfl) (w693945.v381367 le_rfl)).trans (w476376 (F := F) g R))
theorem w803672 (ln : w013658 F) (b : w524132 R) (c : n ≤ R) (e : w592866 E h ≃ₗ[ℚ] w295602 n ℚ) (s : ∀ k, w943200 R (e.symm (Pi.single k 1)).1) (N : w592866 E h)
    (m : w943200 R N.1) : w734571 (F R) (e N) := by
  let Θ := of fun (t : ι × ι) k => (e.symm (Pi.single k 1)).1 t.1 t.2
  have M : ∀ y : w295602 n ℚ, Θ *ᵥ (fun j => (y j : ℂ)) = fun t => (e.symm y).1 t.1 t.2 := fun y => funext fun t => by
    rw [← w162223 e y]; simp [Θ, w980156, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v⟩ := (ln R _ _ Θ (fun t => N.1 t.1 t.2) ⊤ b ((Fintype.card_fin n).trans_le c) (fun t k => s k t.1 t.2)
    fun t => m t.1 t.2).2 (e N) ((M _).trans (by rw [e.symm_apply_apply]))
  rwa [← e.symm_apply_eq.1 (Subtype.ext (Matrix.ext fun p q => congrFun ((M y).symm.trans u) (p, q)) : e.symm y = N)]
theorem w016404 (ln : w013658 F) (b : w524132 R) (c : n ≤ R) (Q : v208099 L J E ι) (s : ∀ k, w943200 R (Q.ρ (Pi.single k 1))) {x : w295602 n ℂ}
    (m : ∀ σ : w509195, w943200 R (Q.ρ (σ ∘ x))) : w734571 (F R) x := by
  let Θ := of fun (t : w509195 × ι × ι) k => t.1 (Q.ρ (Pi.single k 1) t.2.1 t.2.2)
  have M : ∀ y, Θ *ᵥ y = fun t => t.1 (Q.ρ (t.1.symm ∘ y) t.2.1 t.2.2) := fun y => funext fun t => by
    rw [w208015 Q.ρ (_ ∘ y)]; simp [Θ, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v, -⟩ := ((ln R _ _ Θ (fun t => t.1 (Q.ρ (t.1.symm ∘ x) t.2.1 t.2.2)) ⊤ b ((Fintype.card_fin n).trans_le c)
    (fun t k => w174985 t.1.toRingHom (s k _ _)) fun t => w174985 t.1.toRingHom (m t.1.symm _ _)).1
      fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x (M x)
  have : y - x = 0 := Q.inj _ fun σ => Matrix.ext fun p q => by
    have := congrFun (M (y - x)) (σ.symm, p, q)
    rw [mulVec_sub, u, M, sub_self] at this
    exact (map_eq_zero σ.symm).1 this.symm
  rwa [← sub_eq_zero.1 this]
theorem w757368 (g : w265480 F) (w145165 : w121271 F) (s : w812906 R L) {A : w290879 r} {U} (P : w581521.Lie.w290982 L J E A U) (i) (h : w734571 R (P.e i)) :
    w734571 (F^[5] R) (P.f i) := fun k => by
  have t := LT.A.w881442 P
  have w582664 : w734571 R (star (P.e i)) := fun k => w174985 (starRingEnd ℂ) (h k)
  have e : ad L ℂ (ad L ℂ (P.e i) *ᵥ star (P.e i)) *ᵥ P.e i = (P.c i * 2) • P.e i := by
    rw [(P.mem i).2.2, mulVec_smul, w581521.L.w758509, smul_mulVec, mul_smul]; exact congrArg _ (t.v273172 i)
  have a := (w145165 _ _ (w244288 g s.1 3) ((Fintype.card_fin n).trans_le (s.2.1.trans (up g R 0 3)))).2 _ _ _
    (w747043 (F := F) g (s.mono (up g R 0 2)) (w036493 (F := F) g s h w582664)) (t.e0 i) e
  have : P.f i k = (P.c i * 2)⁻¹ * (star (P.e i) k + star (P.e i) k) := by
    rw [(P.mem i).2.2, Pi.smul_apply, smul_eq_mul, ← mul_two, mul_right_comm, inv_mul_cancel_left₀ (mul_ne_zero (t.v130047 i) two_ne_zero)]
  exact this ▸ w063907 (F := F) g (w244288 g s.1 4) (w128281 a) (w758391 (w321025 (F := F) g s.1 (w582664 k) (w582664 k)) (up g R 1 4))
section
variable [FiniteDimensional ℚ E] (g : w265480 F) (b : w524132 R) (c : Fintype.card ι ≤ R) (sh : w734571 R h) (κ : w032377 E) (d : κ.d ≤ R) (a : w734571 R κ.a)
include g b c sh d a
theorem w252395 : Module.finrank ℚ (w592866 E h) ≤ F R ∧ ⊤ ≤ span ℚ {N : w592866 E h | w943200 (F^[5] R) N.1} := by
  let Φ : ((ι × ι) × Fin κ.d → ℚ) →+ Matrix ι ι ℂ := .mk' (fun y => of fun p q => ∑ k, (y ((p, q), k) : ℂ) * κ.a k)
    fun x y => Matrix.ext fun p q => by simp [add_mul, Finset.sum_add_distrib]
  have w373885 : ∀ j y, w734571 (F^[j] R) y → w943200 (F (F^[j] R)) (Φ y) := fun j y s p q => w229536 (F := F) g (w244288 g b j)
    ((Finset.card_fin _).trans_le (d.trans (up g R 0 j))) (fun k => w174985 (Rat.castHom ℂ) (s ((p, q), k))) (a.mono (up g R 0 j))
  have on : ∀ N : w592866 E h, ∃ x, Φ x = N.1 := fun N => by
    choose q _ e using fun p p' => κ.exp (N.2.1 p p')
    exact ⟨fun s => q s.1.1 s.1.2 s.2, Matrix.ext e⟩
  have cs : Fintype.card ((ι × ι) × Fin κ.d) ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (w693945.v665522 b (w693945.v665522 (j := 0) b c c) (w693945.v381367 d)).trans (w476376 (F := F) g R)
  let T : Option (ι × ι) → Matrix ι ι ℂ →+ ℂ := fun t => t.elim (traceAddMonoidHom ι ℂ) fun p =>
    .mk' (fun N => (Nᴴ * diagonal h + diagonal h * N) p.1 p.2) fun M N => by
      rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm]; rfl
  refine ⟨(Submodule.finrank_mono (s := (w592866 E h).toSubmodule) (t := LinearMap.range Φ.toRatLinearMap) fun N m => on ⟨N, m⟩).trans
    ((LinearMap.finrank_range_le _).trans ((Module.finrank_fintype_fun_eq_card ℚ).trans_le cs)), fun N _ => ?_⟩
  obtain ⟨x, e⟩ := on N
  have l := w652651 g (w244288 g b 3) (cs.trans (up g R 1 3)) (fun t => (T t).comp Φ) (fun t s => by
    have u := w373885 0 _ (w337737 b s)
    have v := sh.mono (w389279 (F := F) g R)
    rcases t with _ | p
    · exact w758391 (w339864 (F := F) g (w774495 (F := F) g b) (c.trans (w389279 (F := F) g R)) fun i _ => u i i) (up g R 2 3)
    · show w123946 _ (((Φ (Pi.single s 1))ᴴ * diagonal h) p.1 p.2 + (diagonal h * Φ (Pi.single s 1)) p.1 p.2)
      rw [mul_diagonal, diagonal_mul]
      exact w321025 (F := F) g (w244288 g b 2) (w063907 (F := F) g (w774495 (F := F) g b) (w174985 (starRingEnd ℂ) (u _ _)) (v _)) (w063907 (F := F) g (w774495 (F := F) g b) (v _) (u _ _)))
    (x := x) fun t => by
      rw [AddMonoidHom.comp_apply, e]
      rcases t with _ | p
      exacts [N.2.2.1, congrFun₂ N.2.2.2 p.1 p.2]
  obtain ⟨N', m, e'⟩ := (span_le (p := ((span ℚ {N : w592866 E h | w943200 (F^[5] R) N.1}).map (w592866 E h).toSubmodule.subtype).comap
    Φ.toRatLinearMap)).2 (fun y u => ⟨⟨Φ y, fun p q => show ∑ k, (y ((p, q), k) : ℂ) * κ.a k ∈ E from
      sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (κ.mem k).1,
      u.1 none, Matrix.ext fun p q => u.1 (some (p, q))⟩, subset_span (w373885 4 y u.2), rfl⟩) l
  exact (Subtype.ext (e'.trans e) : N' = N) ▸ m
theorem w855773 (ln : w013658 F) : ∃ (n : ℕ) (L : w148367 n) (e : w592866 E h ≃ₗ[ℚ] w295602 n ℚ), (∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) ∧
    w812906 (F^[10] R) L ∧ ∀ k, w943200 (F^[10] R) (e.symm (Pi.single k 1)).1 := by
  obtain ⟨f, sp⟩ := w252395 g b c sh κ d a
  obtain ⟨β, s⟩ : ∃ β : Module.Basis (Fin (Module.finrank ℚ (w592866 E h))) ℚ (w592866 E h), ∀ k, w943200 (F^[5] R) (β k).1 :=
    ⟨(Module.Basis.ofSpan sp).reindex ((Module.Basis.ofSpan sp).indexEquiv (Module.finBasis ℚ _)), fun k => by
      rw [Module.Basis.reindex_apply]; exact Module.Basis.ofSpan_subset sp ⟨_, rfl⟩⟩
  have e1 : ∀ k, β.equivFun.symm (Pi.single k 1) = β k := fun k => by simp [Pi.single_apply]
  have m := fun i j => w047662 (F := F) g (w244288 g b 5) (c.trans (up g R 0 5)) (s i) (s j)
  choose t t1 t2 using fun p : _ × _ × _ => w029846 (F := F) g (w244288 g b 8) (w803672 (F := F) ln (w244288 g b 7) (f.trans (up g R 1 7)) β.equivFun
    (fun k => (e1 k).symm ▸ (s k).mono (up g R 5 7)) ⁅β p.1, β p.2.2⁆ (fun i j => w639463 (F := F) g (w244288 g b 6) (m _ _ i j) (m _ _ i j)) p.2.1)
  obtain ⟨L, e, he, cl, w779527⟩ := w133160 (LinearMap.mk₂ ℚ (fun x y : w592866 E h => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
    (fun x y => (lie_skew x y).symm) (fun x y z => (lie_lie x y z).symm) β (Nat.cast_ne_zero.2 (F^[8] R).factorial_ne_zero) t t1
  refine ⟨_, L, e, he, ⟨w244288 g b 10, f.trans (up g R 1 10), fun i k j => cl i k j ▸ (t2 _).trans (Int.ofNat_le.2 (up g R 9 10))⟩,
    fun k p q => ?_⟩
  rw [w779527]
  show w123946 _ (((F^[8] R).factorial : ℚ) • (β k).1 p q)
  rw [Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
  exact w063907 (F := F) g (w244288 g b 9) (w511838 ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((w693945.w249014 (j := 0) (w244288 g b 8) le_rfl).trans (w476376 (F := F) g _))))
    (w583709 (w244288 g b 9))) (w758391 (s k p q) (up g R 5 9))
end
theorem w942989 (h : w961495 F G) (ln : w013658 F) (w145165 : w121271 F) (kt : w705646 F) (w460362 : w916794 F) : w417869 G := fun D E r A P R s cm sp z w085426 => by
  have g := h.1
  obtain ⟨t, ne, Q, c, sh, w439196⟩ := w460362 D E r A P R s cm sp w085426
  obtain ⟨_, -, ⟨κ, d, a, -⟩, -⟩ := kt R E s.1 sp.1
  have p := ne.card_pos
  obtain ⟨Q', e1, e2⟩ := Q.w913679 (Fintype.equivFinOfCardEq (α := t × Fin 3) (n := t.card * 3 - 1 + 1) (by simp; omega)).symm
  have b := w244288 g s.1
  have c' : Fintype.card (Fin (t.card * 3 - 1 + 1)) ≤ F^[2] R := by
    rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)]
    exact (w693945.v665522 (j := 0) (b 1) ((Fintype.card_coe t).ge.trans c) (w583709 (b 1))).trans (w476376 (F := F) g _)
  have h' : w734571 (F R) Q'.h := e1 ▸ fun j => sh _
  have ρ' : ∀ k, w943200 (F R) (Q'.ρ (Pi.single k 1)) := fun k p q => by
    rw [e2, submatrix_apply, blockDiagonal_apply]; split_ifs; exacts [w439196 k _ _, w031921 (w583709 (b 1))]
  obtain ⟨n, L, e, he, sl, w302158⟩ := w855773 g (b 2) c' (h'.mono (w389279 (F := F) g _)) κ (d.trans (w389279 (F := F) g _)) (a.mono (w389279 (F := F) g _)) ln
  rw [← Function.iterate_add_apply] at sl w302158
  obtain ⟨α, pt, w384715, P', ⟨w338389, mu⟩, Q'', h2, w468430, k, v⟩ := Q'.w879491 cm (by omega) z e he
  have w398963 := fun x m => (w016404 (F := F) ln (b 12) sl.2.1 Q'' (x := x) (fun k => by
    rw [w468430, w980156, Fintype.linearCombination_apply_single, one_smul]; exact w302158 k) m).mono (Function.iterate_succ_apply' F 12 R).ge
  have sα : w943200 (F^[13] R) α := fun i l => w661304 (Rat.castHom ℂ) Rat.cast_injective (w398963 (fun i => (α i l : ℂ)) (fun σ => by
    rw [show σ ∘ (fun i => (α i l : ℂ)) = Top.U.w246276 ℂ α *ᵥ Pi.single l 1 from
      (funext fun _ => map_ratCast σ _).trans (mulVec_single_one (Top.U.w246276 ℂ α) l).symm, k]
    exact (ρ' l).mono (up g R 1 12)) i)
  have w392112 : ∀ i, w734571 (F^[13] R) (P'.e i) := fun i => w398963 _ fun σ p q => by
    have o : ∀ p q, w123946 (F R) (Q''.ρ (P'.e i) p q) := fun p q => by
      rw [(v i).1, single_apply]; split_ifs; exacts [w428646 (b 1), w031921 (w583709 (b 1))]
    rcases v208099.w352511 σ cm (v i).2 (fun k => ((P'.mem i).2.1 k).1) with u | u | u <;> rw [u]
    · exact w758391 (o p q) (up g R 1 12)
    · rw [(eq_inv_mul_iff_mul_eq₀ (Q''.v750528 p)).2 (Q''.v940888 _ p q), h2]
      exact w758391 (w063907 (F := F) g (b 3) (w128281 (w758391 (h' p) (up g R 1 3))) (w063907 (F := F) g (b 2)
        (w060798 (F := F) g (b 1) (w174985 (starRingEnd ℂ) (o q p))) (w758391 (h' q) (up g R 1 2)))) (up g R 4 12)
    · exact w031921 (w583709 (b 12))
  exact ⟨⟨n, L, _, pt⟩, α, w384715, sα.mono (h.v858917 R 13), w428210.2 ⟨sl.mono (h.v858917 R 12), (w931953 (F := F) g (b 13) ((Fintype.card_fin _).trans_le
    (s.2.1.1.trans (up g R 0 13))) (sα.map (Rat.castHom ℝ)) ((w428210.1 s).2.mono (up g R 0 13))).mono
      ((Function.iterate_succ_apply' F 13 R).ge.trans (h.v858917 R 14))⟩, _, by omega, P', w338389, mu, sp.1.mono (h.v858917 R 0), fun i =>
    ⟨(w392112 i).mono (h.v858917 R 13), (w757368 g w145165 (sl.mono (up g R 12 13)) P' i (w392112 i)).mono
      ((Function.iterate_add_apply F 5 13 R).ge.trans (h.v858917 R 18))⟩⟩

end w399838.w424436.w882135
