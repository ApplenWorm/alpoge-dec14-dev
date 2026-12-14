import Mathlib
import P.M15750

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K.w852649

open Metric Set Module Filter Topology w273655

theorem w185978 {X Y : Type} {C : w151962 X} {D : w151962 Y} (φ : Y → X) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {d : ℕ} {f : X → ℝ} (h : w704041 C d f) :
    w704041 D d (fun y => f (φ y)) := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he _ (hU hx)) h1

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem w963108 {C : w151962 X} {D : w151962 Y} (hC : v374654 C) (hD : v374654 D) : v374654 (C.v227210 D) := by
  refine ⟨hC.1.prod hD.1, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (hD.2 g hg).comp contDiff_snd.contDiffOn fun p hp => hp.2

theorem w739872 {C : w151962 X} (hC : v374654 C) : v374654 (C.ext Y) := by
  refine ⟨hC.1.prod isOpen_univ, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (l.contDiff.comp contDiff_snd).contDiffOn

theorem w832112 {C : w151962 X} (hC : v374654 C) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g C.U) :
    v374654 (C.v807956 g) := by
  refine ⟨hg.continuousOn.isOpen_inter_preimage hC.1 (isOpen_compl_singleton (x := (0 : ℝ))), ?_⟩
  rintro h (rfl | hh)
  · exact (hg.mono fun x hx => hx.1).inv fun x hx => hx.2
  · exact (hC.2 h hh).mono fun x hx => hx.1

theorem w664030 {C : w151962 X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : w446365 C α ξ K c)
    (hα : α ≤ α') : w446365 C α' ξ K c := by
  obtain ⟨μ, A, k, g, h1, h2, h3, h4, h5, w911673⟩ := h.ex
  exact ⟨h.diff, μ, A, k, g, h1.trans hα, h2, h3, fun e => w251131 (h4 e) hα,
    fun i => ⟨.mono hα (h5 i).1, (h5 i).2⟩, w911673⟩

def w169351 (X W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((X × W) × (ℂ × ℂ)) ≃L[ℝ] (((X × ℂ) × W) × ℂ) where
  toFun p := (((p.1.1, p.2.1), p.1.2), p.2.2)
  invFun q := ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end w160848.K.w852649

namespace w160848.K

open Metric Set Module Filter Topology w273655 w852649

theorem w828233 (h1 : v575289) (w536068 : w849272) (h2b : w245845) (w957186 : w065889) (h7 : w261240) : w135023 := by
  classical
  intro X _ _ _ C D K b ξ η r g c hK hb hN hD hr hg w762611 hFI hc w562863 M W _ _ _ hM V _ _ _ F hF Z w512847
  set Dg : w151962 (ℂ × ℂ) := ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).v807956 g).G⟩ with w105040
  have hSP := w963108 hN.smooth hD
  have hS0 : v374654 ((C.v227210 D).ext W) := w739872 hSP
  have hS1 : v374654 (((C.v227210 D).ext W).ext ℂ) := w739872 hS0
  have hK0 : w763517 ((C.v227210 D).ext W) b := (w536068 _ W (C.v227210 D) ⟨univ, ∅⟩ b).2.1 hSP w562863
  have hK1 : w763517 (((C.v227210 D).ext W).ext ℂ) b := (w536068 _ ℂ _ D b).2.1 hS0 hK0
  have hg1 : w704041 (((C.v227210 D).ext W).ext ℂ) 2 (fun q => g (q.1.1.2, q.2)) := by
    refine w185978 (C := D.ext ℂ) (D := ((C.v227210 D).ext W).ext ℂ) (fun q : ((X × ℂ) × W) × ℂ => (q.1.1.2, q.2))
      (fun q hq => ⟨hq.1.1.2, mem_univ _⟩) ?_ hg
    rintro h (⟨f, hf, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  have hK2 := (h2b _ _ b 2 hS1).2.1 _ hg1 hK1
  have hS2 := w832112 hS1 ((h1 _ _).1 hS1 ℝ 2 _ (w993397 h1 hg1))
  have w493987 := (w957186 X W C 30 ξ (by norm_num) hN).2.1
  obtain ⟨hN', w167795⟩ := (w957186 _ _ (C.ext W) 30 _ (by norm_num) w493987).2.2 Dg η w762611
  have hK' : w763517 ((C.ext W).v227210 Dg) (fun m => b (1 * m + 2 + 3)) := by
    refine (w536068 _ _ _ ((C.ext W).v227210 Dg) _).1 (w169351 X W) 1 le_rfl hS2 hN'.smooth.1
      (fun p hp => ⟨⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩, hp.2.2.ne'⟩)
      (w169351 X W).injective.injOn (fun p _ => ⟨(w169351 X W).differentiableAt, by
        rw [(w169351 X W).fderiv]; exact (w169351 X W).bijective⟩) ?_ hK2
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨_, (rfl | ⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩)
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl rfl), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩
  have w203289 : w858669 (((C.v227210 D).ext W).v179057 fun x => r x.1.2) M F := by
    intro l
    refine w732845 (C := (C.v227210 (D.v179057 r)).ext W)
      (C' := ((C.v227210 D).ext W).v179057 fun x => r x.1.2) (fun x hx => hx) ?_ (hF l)
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨_, (rfl | rfl | hf), rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨_, hf, rfl⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  obtain ⟨F', hF', w653367⟩ := (h2b _ _ b M hS0).2.2 _ V F w203289
  have w779866 : w858669 ((C.ext W).v227210 Dg) (M + 30) (fun p => F' (w169351 X W p)) := by
    intro l
    refine .mono (by omega) (w185978 (C := ((C.v227210 D).ext W).ext ℂ) (D := (C.ext W).v227210 Dg) (w169351 X W)
      (fun p hp => ⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩) ?_ (hF' l))
    rintro h (⟨_, (⟨_, (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩), rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl ⟨f, hf, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr ⟨l, rfl⟩), rfl⟩
  set ι : (X × ℂ) × W → (X × W) × (ℂ × ℂ) := fun x => (w169351 X W).symm (x, r x.1.2) with hι
  have w337739 : Function.Injective ι := fun x y h =>
    congrArg Prod.fst ((w169351 X W).symm.injective h)
  have hfr : finrank ℝ ((X × W) × (ℂ × ℂ)) = finrank ℝ ((X × ℂ) × W) + 2 := by
    simp only [finrank_prod, Complex.finrank_real_complex]; omega
  have hres := h7 _ V ((C.ext W).v227210 Dg) (M + 30) K _ _ (fun p => c p.2) (fun p => F' (w169351 X W p))
    (Z.image ι) (by omega) hK (by rw [hfr, finrank_prod]; omega) (fun _ _ h => hb (by omega)) hK'
    (w744554 hN' (by omega)) (w664030 (w167795 K c hFI) (by omega)) w779866 ?_
  · rw [Finset.card_image_of_injective _ w337739] at hres
    refine hres.trans (Nat.mul_le_mul_left _ (hb ?_))
    have w754179 : 1 ≤ (M + 30) ^ 10 := Nat.one_le_pow _ _ (by omega)
    have : 30 * (M + 30) ^ 10 ≤ (M + 30) ^ 11 := by
      rw [pow_succ' (M + 30) 10]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hxU, hx0, hxb⟩ := w512847 x hx
  have w772404 : x ∈ ((C.v227210 D).ext W).U := hxU
  have hz : x.1.2 ∈ D.U := hxU.1.2
  have hpU : ι x ∈ ((C.ext W).v227210 Dg).U := ⟨⟨hxU.1.1, mem_univ _⟩, hz, (hc _ hz).1⟩
  refine ⟨hpU, Prod.ext ((w653367 x w772404).symm.trans hx0) (hc _ hz).2.1, ?_⟩
  have w506766 := (w372162 h1 hN'.smooth w779866 hpU).hasFDerivAt
  have w685942 : DifferentiableAt ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) :=
    ((w167795 K c hFI).diff.differentiableOn one_ne_zero).differentiableAt (hN'.smooth.1.mem_nhds hpU)
  have w726233 : DifferentiableAt ℝ (fun y : (X × ℂ) × W => r y.1.2) x :=
    ((hr.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hz)).comp x (by fun_prop)
  have w616084 : HasFDerivAt ι (((w169351 X W).symm : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod
      (fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x))) x :=
    (w169351 X W).symm.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk w726233.hasFDerivAt)
  have w240097 := hS0.1.mem_nhds w772404
  have e1 := ((w506766.comp x w616084).congr_of_eventuallyEq (f₁ := F)
    (mem_of_superset w240097 fun y hy => w653367 y hy)).fderiv
  have e2 := ((w685942.hasFDerivAt.comp x w616084).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset w240097 fun y hy => (hc _ hy.1.2).2.1.symm)).unique (hasFDerivAt_const 0 x)
  have w732350 : HasFDerivAt (fun y : ℂ => (w169351 X W).symm (x, y)) (((w169351 X W).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ ((X × ℂ) × W) ℂ)) (r x.1.2) :=
    (w169351 X W).symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x _)
  have w694113 : fderiv ℝ (fun y => c (x.1.2, y)) (r x.1.2) = _ :=
    (HasFDerivAt.comp (r x.1.2) (f := fun y : ℂ => (w169351 X W).symm (x, y)) w685942.hasFDerivAt w732350).fderiv
  have hinj : Function.Injective
      (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (w169351 X W p), c p.2)) (ι x)) := by
    rw [(w506766.prodMk w685942.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro ζ hζ
    obtain ⟨⟨z, y⟩, rfl⟩ := (w169351 X W).symm.surjective ζ
    set y' := fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x z with hy'
    have w554030 : (w169351 X W).symm (z, y) = (w169351 X W).symm (z, y') + (w169351 X W).symm (0, y - y') := by
      rw [← map_add]; simp
    have w456038 : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((w169351 X W).symm (z, y')) = 0 :=
      DFunLike.congr_fun e2 z
    have w475049 : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((w169351 X W).symm (z, y)) = 0 :=
      congrArg Prod.snd hζ
    rw [w554030, map_add, w456038, zero_add] at w475049
    have w303567 : y - y' = 0 := (hc _ hz).2.2.1 (by rw [w694113, map_zero]; exact w475049)
    have w824431 : y = y' := sub_eq_zero.1 w303567
    have w353047 : z = 0 := hxb.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [w824431] at this
      exact this)
    rw [w824431, hy', w353047, map_zero]
    exact map_zero _
  have hV : finrank ℝ ((X × ℂ) × W) = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hxb).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (w169351 X W p), c p.2)) (ι x)).toLinearMap)
    (by rw [hfr, hV, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

end w160848.K
