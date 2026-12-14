import Mathlib
import P.M98100
import P.M08350

set_option autoImplicit false

namespace w299695.w933413

open w160848.K w160848.K.w273655 w160848.K.w766571 w160848.K.w615339 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ w269957 μ ι : Type} [Fintype κ] [Fintype w269957] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : w151962 X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem w691979 [DecidableEq w269957] (hB : IsOpen B) (hd : finrank ℝ X = finrank ℝ (w269957 ⊕ μ → ℝ)) {g : (μ → ℝ) → w269957 → ℝ}
    (hg : Continuous g) (S : Finset w269957) {b : ℕ → ℕ} (w841755 : Monotone b) (hC : w759782 C M ξ) (hb : w763517 C b)
    (h : w527648 C M ξ l B ψ K) (h2 : 2 ≤ M) (hM : finrank ℝ X ≤ M) {H : X → w269957 → ℝ} (hH : ∀ i, w704041 C M fun x => H x i)
    (s : w269957 → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim (S.piecewise (g n) s) n ∈ w329431 C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b ((4 * finrank ℝ X + 4) ^ S.card * M) : ℕ) := by
  classical
  induction S using Finset.induction_on generalizing C M b H s with
  | empty =>
    simpa only [Finset.piecewise_empty, Finset.card_empty, pow_zero, one_mul] using
      w021963 hC.smooth (w673627 hC.smooth hb M hM) h hB hd hH s
  | insert a S ha ih =>
  obtain ⟨m, m1, w066881⟩ := h.w379032
  have cH := w653308 hC.smooth (w288885 hH)
  have c1 := w370067 cH h.cd
  have hd' : finrank ℝ X = finrank ℝ ((w269957 → ℝ) × (μ → ℝ)) := by simp [hd]
  obtain ⟨J, w630743, w367541⟩ := ((w182767 X C).2.2.1 _ (M + M) (fun x => ((fderiv ℝ H x).prod
    ((m x).comp (fderiv ℝ l x))).comp (ξ x)) fun e => w610567 (w305014 w182767 hC (w288885 hH) e)
      (w251131 (w066881 e) (M.le_add_right M))).1 hd'.symm
  have w094317 : (C.v807956 J).U = w799124 C.U fun x => Sum.elim (H x) (l x) := Set.ext fun x => and_congr_right fun hx => by
    have e := w065174 ((cH.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
      ((h.cd.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
    rw [w367541, ContinuousLinearMap.coe_comp', Bijective.of_comp_iff _ (hC.bij x hx)]
    refine ⟨fun u ζ η v => u.1 ?_, fun u => w619743 hd' fun ζ η v => u ?_⟩
    · rw [e, e, Sum.elim_eq_iff] at v
      exact Prod.ext v.1 (congrArg (m x) v.2)
    · rw [e, e]
      exact congrArg₂ Sum.elim (congrArg Prod.fst v) (m1 x hx (congrArg Prod.snd v))
  have hN := w444089 hC w630743
  have le : M ≤ M + finrank ℝ X * (M + M) + 2 := by omega
  obtain ⟨ρ, p1, -, p2⟩ := hN.w749805
  have w764425 := w392932 hN.smooth p1
  have hL := w094317 ▸ w415785 hd hC.smooth.1 c1
  have w837062 : ∀ i, w704041 (C.v807956 J) (M + finrank ℝ X * (M + M) + 2) fun x => update (H x) a (ρ x) i := fun i => by
    by_cases e : i = a
    · simpa only [e, update_self] using p1
    · simpa only [update_of_ne e] using (w119816 J (hH i)).mono le
  have cl := h.cd.mono (show (C.v807956 J).U ⊆ C.U from fun _ h => h.1)
  have w321856 : Continuous fun n => Sum.elim ((insert a S).piecewise (g n) s) n := continuous_pi (by
    rintro (i | i)
    · simp only [Sum.elim_inl, Finset.piecewise]
      split_ifs <;> fun_prop
    · exact continuous_apply i)
  let G : ℕ → Set (μ → ℝ) := fun k => B ∩ (fun n => Sum.elim ((insert a S).piecewise (g n) s) n) ⁻¹'
    w329431 ((C.v807956 J).U ∩ ρ ⁻¹' Iio k) (fun x => Sum.elim (H x) (l x)) N
  have mG : Monotone G := fun k k' u n ⟨v, Z, w617143, w020316⟩ => ⟨v, Z, w617143, fun x hx => ⟨⟨⟨(w020316 x hx).1.1.1,
    preimage_mono (Iio_subset_Iio (Nat.cast_le.2 u)) (w020316 x hx).1.1.2⟩, (w020316 x hx).1.2⟩, (w020316 x hx).2⟩⟩
  refine (mul_le_mul_right (measure_mono (t := ⋃ k, G k) fun n hn => ?_) _).trans ?_
  · obtain ⟨v, Z, w617143, w020316⟩ := hn
    obtain ⟨c, hc⟩ := (Z.finite_toSet.image ρ).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt c
    exact mem_iUnion.2 ⟨k, v, Z, w617143, fun x hx => ⟨⟨⟨w094317.ge (w020316 x hx).1, (hc ⟨x, hx, rfl⟩).trans_lt hk⟩, (w020316 x hx).1.2⟩,
      (w020316 x hx).2⟩⟩
  rw [mG.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have w276529 : IsOpen (G k) := hB.inter ((w774267 hd (w764425.continuousOn.isOpen_inter_preimage hL.1 isOpen_Iio)
    (hL.2.1.mono inter_subset_left)).preimage w321856)
  obtain ⟨R, r1, r2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (k : ℝ) (k + 1)) (by simp)
    (ae_restrict_of_ae ((Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun n R => n ∈ G k → R ∈ Ioo (k : ℝ) (k + 1) →
      update (Sum.elim ((insert a S).piecewise (g n) s) n) (.inl a) R ∈ w329431 (C.v807956 J).U
        (fun x => Sum.elim (update (H x) a (ρ x)) (l x)) N)
      ((w276529.preimage continuous_fst).measurableSet.imp ((isOpen_Ioo.preimage continuous_snd).measurableSet.imp
        ((w774267 hd hL.1 (w370067 (w653308 hN.smooth (w288885 w837062)) cl)).preimage
          ((w321856.comp continuous_fst).update _ continuous_snd)).measurableSet))).1
      (Eventually.of_forall fun n => eventually_imp_distrib_left.2 fun hn => by
        simpa only [Sum.update_elim_inl] using w225412 hL w764425 p2 (.inl a) hn.2)))
  refine le_trans (mul_le_mul_right (measure_mono_ae (r2.mono fun n u hn => ?_)) _)
    ((ih (b := fun M' => b (M' + finrank ℝ X * (M + M) + 3)) (fun _ _ u => w841755 (by omega)) hN (w010397 hC.smooth w630743 hb)
      ⟨cl, ⟨m, fun x hx => m1 x hx.1, fun e φ => (w119816 J (w066881 e φ)).mono le⟩, fun j => (w119816 J (h.w455305 j)).mono le,
        fun x hx => h.w236842 x hx.1⟩ (h2.trans le) (hM.trans le) w837062 (update s a R)).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (w841755 ?_))))
  · have := u hn r1
    refine ⟨hn.1, ?_⟩
    rwa [Sum.update_elim_inl, Finset.piecewise_insert, update_idem, Finset.update_piecewise_of_notMem _ _ _ ha] at this
  · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    have : 1 ≤ (4 * finrank ℝ X + 4) ^ S.card := Nat.one_le_pow _ _ (by omega)
    generalize (4 * finrank ℝ X + 4) ^ S.card = w at *
    calc _ ≤ w * (M + finrank ℝ X * (M + M) + 2) + w * (finrank ℝ X * (M + M) + 3) :=
          (add_assoc _ _ _).le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ this) _)
      _ ≤ _ := (mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ (by nlinarith))

end w299695.w933413
