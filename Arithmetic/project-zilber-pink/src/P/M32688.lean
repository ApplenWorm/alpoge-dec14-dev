import P.M34855
import P.M78169
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w026501
open Matrix Complex w581521.H w581521.v783488 w581521.v783488.w216463 w581521.L Kronecker
open w810138.w468798 (w383021 w851666 w069117 w716633)

def pull {g g₀ : w207321} {p : Type} [Fintype p] [DecidableEq p] (R : w027251 g₀ p) (π : w467740 g →* w467740 g₀) (f : w541248 g → w541248 g₀)
    (a : AnalyticOnNhd ℂ f g.X) (m : ∀ v ∈ g.X, f v ∈ g₀.X ∧ ∀ γ, f (w177209 γ v) = w177209 (π γ) (f v)) : w027251 g p where
  ρ := R.ρ.comp π
  K v := R.K (f v)
  H v := R.H (f v)
  w464246 := ⟨fun i j v h => (R.w464246.1 i j _ (m v h).1).comp (a v h).restrictScalars,
    fun i j v h => (R.w464246.2 i j _ (m v h).1).comp (a v h).restrictScalars⟩
  pos v h := ⟨(R.pos _ (m v h).1).1, fun w => by
    have h3 := (a v h).differentiableAt
    rw [w716633 (fun i j => (R.w464246.2 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ),
      w716633 (fun i j => (R.w464246.1 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ (m v h).1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * w069117 ℝ R.K _ z) ((fderiv ℂ f v).map_smul I w).symm⟩
  inv γ v h := by rw [(m v h).2]; exact R.inv (π γ) _ (m v h).1
  w609506 β h h' := R.w609506 (f ∘ β) (a.comp h h') fun _ hu => (m _ (h' hu)).1

theorem w396272 (w589918 : w832119) (w088828 : w424230) {D : w063846} {g : w207321} (R : w682678 D g) (j : Bool) : ContinuousOn (R.pt j) g.X ∧
    ∃ H : w027251 g (Fin D.n), (∀ γ, H.ρ γ = (R.ρ j γ).1.1) ∧ ∀ v ∈ g.X, H.K v = (2 : ℝ) • ad D.L ℝ (R.pt j v) := by
  obtain ⟨c, hc⟩ := w589918 D
  obtain ⟨a, ρ, w418446, w193074, w281695, h₁, h₂⟩ := hc 3
  obtain ⟨H, r1, r2⟩ := w088828 D c 3 a ρ w418446 w193074 h₁ h₂ w281695
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have b := fun v h => c.bij.2 _ (R.mem j v h).1
  have w464246 : AnalyticOnNhd ℂ (fun v => c.cd (R.pt j v)) g.X := AnalyticOnNhd.congr g.op
    (fun v h => ((LinearMap.toContinuousLinearMap l).analyticAt _).comp (R.w464246 j v h)) fun v h =>
      (congrArg l (b v h).2.2.symm).trans (LinearMap.congr_fun hl _)
  exact ⟨(c.w464246.1.continuousOn.comp w464246.continuousOn fun v h => (b v h).1).congr fun v h => (b v h).2.1.symm,
    pull H (R.ρ j) _ w464246 fun v h => ⟨(b v h).1, fun γ => ((if_pos (b v h).1).trans ((w281695.1 _ _).1.trans (by
      rw [(b v h).2.1, (R.mem j v h).2]))).symm⟩, fun γ => r1 _, fun v h => (r2 _).trans (by rw [(b v h).2.1])⟩

variable {D : w063846}
theorem w006465 {φ : Module.End ℝ (w427199 D.n ℝ)} {Λ : Set (w427199 D.n ℤ)} (h : ∀ y ∈ Λ, φ (w678029 y) ∈ w869456 Λ) : Stab φ Λ :=
  fun _ m => (Submodule.span_le (p := (w869456 Λ).comap φ)).2 (Set.image_subset_iff.2 h) m
theorem w411693 (γ : w473129 D.n) (y : w295602 D.n ℝ) : w343542 (w430843 γ) *ᵥ y = v089970 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem w968583 (lv : F.w249175) (w924829 : F.w311857) (w485162 : F.w814132) (w599009 : F.w997614) (c2 : F.w171972) {B : Set (w295602 D.n ℝ)} {U : w508236 D.n}
    (n : B.Nonempty) (h : ∀ y ∈ B, D.w496948 U y ∧ B ⊆ D.v460018 U y) :
    ∃ Z, (∀ y ∈ B, y - Z ∈ w398963 U) ∧ ∀ γ ∈ D.w499190 3, v089970 γ '' B = B → v089970 γ Z = Z := by
  obtain ⟨y, m⟩ := n
  obtain ⟨W, w247127, w187560⟩ : ∃ W, IsLeast {V | ∀ y ∈ B, D.w496948 V y ∧ B ⊆ D.v460018 V y} W :=
    ⟨sInf _, fun z k => ⟨⟨(h z k).1.1, w771077 fun V a => (a z k).1.2.1, fun x b => w791294.2 fun V a =>
      (a z k).1.2.2 x (sInf_le a b)⟩, fun x b => ⟨(h x b).1.1, w791294.2 fun V a => ((a z k).2 b).2⟩⟩,
      fun _ => sInf_le⟩
  obtain ⟨V, v1, v2, v3⟩ := (w485162 D W y).1 (w247127 y m).1
  obtain ⟨a, a1, a2⟩ := (w924829 D V y v2.1).2.2.1
  refine ⟨y - a, fun z k => ?_, fun γ g e => ?_⟩
  · rw [← sub_add]
    exact add_mem ((h y m).2 k).2 (w156905.2 (v1.trans (w187560 h)) a1)
  have k := fun z b => w599009 D D _ W z ((lv D 3).2 γ (((lv D 3).1 γ).1 g).1) (w247127 z b).1
  simp only [show (w343542 (w430843 γ)).mulVec = v089970 γ from funext (w411693 γ)] at k
  have q := Submodule.eq_of_le_of_finrank_le (w187560 (a := W.map (w430843 γ).mulVecLin) fun z b => by
    obtain ⟨z', b', rfl⟩ := e.ge b
    exact ⟨(k z' b').1, e.ge.trans ((Set.image_mono (w247127 z' b').2).trans (k z' b').2.1.le)⟩) (Submodule.finrank_map_le _ _)
  have f := (c2 D V y γ g v2 (by
    rw [v3, (k y m).2.1, ← q]
    exact Set.ext fun x => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel x (v089970 γ y) y, (w398963 W).add_mem_iff_left ((w247127 y m).2 (e.le ⟨y, m, rfl⟩)).2])).2
  exact (w411693 γ _).symm.trans ((w934931 (W := LinearMap.eqLocus (w343542 (w430843 γ)).mulVecLin .id)).2
    (fun z b => (w506176 _ z).trans (congrArg w729349 (f z b))) a2)

theorem w002935 (u1 : w383021) (w780697 : w851666) (w088828 : w424230) : w049762 := by
  intro lv w924829 w485162 w599009 c2 w589918 _ key mon D g R d e _ _ h S Γ w511153 con four
  have w382937 : ∀ p ∈ S, p.2.1 ∈ g.X := fun p m => (w511153.mem p m).2 1 (one_mem Γ)
  choose w130284 H r1 r2 using w396272 w589918 w088828 R
  have w032096 : Continuous (ad D.L ℝ) := (w447472 D.L ℝ).continuous_of_finiteDimensional
  have mv : ∀ (γ : Γ), ∀ p ∈ S, ∀ j, R.pt j (p.1, w468274 γ.1 p.2).2.1 = v089970 (v153280 R Γ j γ).1 (R.pt j p.2.1) :=
    fun γ p m j => (R.mem j _ (w382937 p m)).2 γ
  refine ⟨fun τ m => ⟨m.2, fun γ => ⟨map_mem_closure (f := fun (τ : Bool → w295602 D.n ℝ) j => v089970 (v153280 R Γ j γ).1 (τ j))
    (continuous_pi fun j => continuous_const.matrix_mulVec (continuous_apply j)) m.1 ?_, fun j =>
      (((lv D 3).1 _).1 (v153280 R Γ j γ).2).1.2.le ⟨_, m.2 j, rfl⟩⟩⟩, (con.isPreconnected.image _ (continuousOn_pi.2 fun j =>
        (w130284 j).comp (continuous_fst.comp continuous_snd).continuousOn w382937)).subset_closure (Set.subset_inter subset_closure
        (Set.image_subset_iff.2 fun p m j => (R.mem j _ (w382937 p m)).1)) Set.inter_subset_left,
    fun j γ => four γ γ.2 j, fun i j Λ w136914 τ m τ' m' => w006465 fun y k => ?_, ?_⟩
  · rintro _ ⟨p, m, rfl⟩
    exact ⟨_, w511153.w050415 γ γ.2 p m, funext (mv γ p m)⟩
  · refine (w869456 Λ).closed_of_finiteDimensional.closure_subset (map_mem_closure₂ (f := fun τ τ' : Bool → w295602 D.n ℝ =>
      ad D.L ℝ (τ j - τ' j) * w678029 y - w678029 y * ad D.L ℝ (τ i - τ' i)) (by unfold Function.uncurry; fun_prop) m.1 m'.1 ?_)
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    obtain ⟨R', s1, s2⟩ : ∃ R' : w027251 g (Fin D.n × Fin D.n), (∀ γ, R'.ρ γ = (H j).ρ γ ⊗ₖ ((H i).ρ γ⁻¹)ᵀ) ∧
        ∀ v, R'.K v = (H j).K v ⊗ₖ (1 : w427199 D.n ℝ)ᵀ + (1 : w427199 D.n ℝ) ⊗ₖ (-(H i).K v)ᵀ :=
      ⟨w190780 (H j) (v757872 u1 w780697 (H i)), fun γ => rfl, fun v => by rw [transpose_one]; rfl⟩
    have w219224 := key g d e h S Γ w511153 con _ R' (Submodule.span ℤ
      ((fun (z : w427199 D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)) (fun γ c z t => (Submodule.span_le (p :=
        (Submodule.span ℤ ((fun (z : w427199 D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)).comap
          (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨z, t, rfl⟩
        refine Submodule.subset_span ⟨_, w136914 ⟨γ, c⟩ z t, funext fun x => ?_⟩
        rw [mulVecLin_apply, s1, r1, r1, map_inv]
        exact (w417381 _ _ z x).symm) t) p a q b _ (Submodule.subset_span ⟨y, k, rfl⟩)
    refine ((w869456 Λ).smul_mem_iff (two_ne_zero' ℝ)).1 (w394700 Λ (fun z => z) ?_)
    convert w219224 using 1
    refine funext fun x => Eq.symm ?_
    show ((R'.K p.2.1 - R'.K q.2.1) *ᵥ fun x : Fin D.n × Fin D.n => w678029 y x.1 x.2) x = _
    simp only [s2, sub_mulVec, add_mulVec, Pi.sub_apply, Pi.add_apply, w417381, fun j => r2 j _ (w382937 p a),
      fun j => r2 j _ (w382937 q b), w550753, mul_one, one_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  obtain ⟨U, t1, t2⟩ := mon D g R d e h S Γ false w511153 con
  obtain ⟨Z, w617143, w020316⟩ := w968583 lv w924829 w485162 w599009 c2 (con.nonempty.image _) fun y m => (t1 y m).imp_left And.left
  refine ⟨Z, fun γ => w020316 _ (v153280 R Γ false γ).2 (Set.Subset.antisymm ?_ ?_), fun Λ w136914 τ m => w006465 fun y k => ?_⟩
  · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
    exact ⟨_, w511153.w050415 γ γ.2 p m, mv γ p m false⟩
  · rintro _ ⟨p, m, rfl⟩
    refine ⟨_, ⟨_, w511153.w050415 _ γ⁻¹.2 p m, mv γ⁻¹ p m false⟩, ?_⟩
    rw [map_inv, v089970, v089970, mulVec_mulVec]
    exact (congrArg (· *ᵥ _) (w619373 _).1).trans (one_mulVec _)
  refine (w934931 (W := (w869456 Λ).comap ((LinearMap.mulRight ℝ (w678029 y) - LinearMap.mulLeft ℝ (w678029 y)) ∘ₗ w447472 D.L ℝ))).2
    (fun x a => ?_) ((w398963 U).closed_of_finiteDimensional.closure_subset (map_mem_closure
      (f := fun τ : Bool → w295602 D.n ℝ => τ false - Z) (by fun_prop) m.1 ?_))
  · obtain ⟨n, c, γ, g1, g2⟩ := t2 x a
    have q : ∀ M : w427199 D.n ℤ, (Rat.castHom ℝ).mapMatrix (M.map Int.cast) = (Int.castRingHom ℝ).mapMatrix M :=
      fun M => Matrix.ext fun _ _ => Rat.cast_intCast _
    have := congrArg (Rat.castHom ℝ).mapMatrix (g2 (y.map Int.cast))
    simp only [map_sub, map_mul, map_sum, map_rat_smul, q] at this
    show ad D.L ℝ (w729349 x) * w678029 y - w678029 y * ad D.L ℝ (w729349 x) ∈ w869456 Λ
    rw [w691207]
    refine (congrArg (· ∈ w869456 Λ) this).mpr (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _
      (sub_mem ?_ (Submodule.subset_span ⟨y, k, rfl⟩)))
    obtain ⟨δ, b, e⟩ := g1 i
    rw [← map_mul, ← map_mul, ← e]
    exact Submodule.subset_span ⟨_, w136914 ⟨δ, b⟩ y k, rfl⟩
  · rintro _ ⟨p, m, rfl⟩
    exact w617143 _ ⟨p, m, rfl⟩

end w581521.w399875.w026501
