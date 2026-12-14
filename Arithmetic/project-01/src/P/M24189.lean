import P.M57893
import P.M47911

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module
open Complex Filter Topology
variable {D : w063846} {U : w508236 D.n} {x y b : w295602 D.n ℝ}

variable (D y) in
def w849963 : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℂ where
  toFun := Lie.w596062 D.L y
  map_add' a b := funext fun i => by simp [Lie.w596062, Lie.w059037, v337716, mulVec_add]; ring
  map_smul' t a := funext fun i => by simp [Lie.w596062, Lie.w059037, v337716, mulVec_smul]; ring
theorem w727829 (b : w295602 D.n ℝ) (i) : (Lie.w596062 D.L y b i).re = b i := by
  simp [Lie.w596062, v337716]
theorem w782053 : Function.Injective (Lie.w596062 D.L y) :=
  fun a b e => funext fun i => by rw [← w727829 (y := y) a, e, w727829]
theorem w549513 (u v : w295602 D.n ℝ) : D.w046811 y *ᵥ (v337716 u + I • v337716 v) = v337716 (ad D.L ℝ y *ᵥ u) + I • v337716 (ad D.L ℝ y *ᵥ v) := by
  rw [mulVec_add, mulVec_smul, w063846.w046811, w108612, ← w801708, ← w801708]
theorem w154050 (h : y ∈ D.X) (a : b ∈ D.pp y) : D.pm y *ᵥ Lie.w596062 D.L y b = Lie.w596062 D.L y b := by
  rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Lie.w596062, Lie.w059037, w549513, w549513, w769347 h a,
    mulVec_neg]
  exact funext fun i => Complex.ext (by simp [v337716]; ring) (by simp [v337716]; ring)
theorem w487949 (hc : Lie.w725101) (co : Lie.w264051) (ch : N.w722121) (h : y ∈ D.X) {O} (hO : O ∈ 𝓝[D.X] y) (a : b ∈ D.pp y) :
    ∃ x ∈ O, x ∈ D.X ∧ ∀ W, Lie.Sub D.L W → (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨w456038, -, -, -, -, -, w475049⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  have e : D.co y y = (0 : ℝ) • w849963 D y b := by
    rw [w063846.co, show D.pm y *ᵥ v337716 y = 0 by rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
      w063846.w046811, w567354, mulVec_zero, smul_zero, sub_zero, smul_zero], mulVec_zero, smul_zero, zero_smul]
  have t : Tendsto (fun t : ℝ => t • w849963 D y b) (𝓝[≠] 0) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] D.co y y) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
      .of_forall fun t => map_smul (w849963 D y) t b ▸ w154050 h ((D.pp y).smul_mem t a)⟩
  obtain ⟨t, ⟨x, ⟨x1, w838305⟩, w862646⟩, t0⟩ := ((t.eventually_mem ((((ch D).1 y h).2 y h).2.2.2 _
    (inter_mem hO self_mem_nhdsWithin))).and self_mem_nhdsWithin).exists
  obtain ⟨c, c1, rfl⟩ := w456038.surjOn ((co D y h).1.ge w838305)
  obtain rfl := w782053 ((((co D y h).2.2 c c1).1.symm.trans w862646).trans (map_smul (w849963 D y) t b).symm)
  exact ⟨_, x1, w838305, fun W w w' => ((w475049 _ c1).2.2 W w w').trans (W.smul_mem_iff t0)⟩
theorem w429658 (h : y ∈ D.X) {w : w295602 D.n ℝ} (w579066 : w ≠ 0) :
    w ⬝ᵥ w825663 D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos w579066
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
theorem w098722 (h : D.w496948 U y) (a : x ∈ D.X) : D.w457948 U x ≤ D.w457948 U y := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ y).mulVecLin.restrict
    fun z c => ⟨w922871 h.2.2 z c.1, z, rfl⟩) ((injective_iff_map_eq_zero _).2 fun z e => Subtype.ext
      (by_contra fun z0 => ?_)))
  have h1 := w429658 h.1 z0
  have h2 := w429658 a z0
  rw [show ad D.L ℝ y *ᵥ z.1 = 0 from congrArg Subtype.val e, mulVec_zero, smul_zero, add_zero] at h1
  rw [w769347 a z.2.2, two_smul, add_neg_cancel_left, mulVec_neg, dotProduct_neg] at h2
  linarith
theorem w021238 (h : D.w496948 U y) (a : x ∈ D.v460018 U y) : D.w496948 U x := ⟨a.1, h.2.1, fun z c => by
  rw [← sub_add_cancel x y, w512220, add_mulVec]
  exact add_mem (w383338 h.2.1 _ a.2 _ (w663332 c)) (h.2.2 z c)⟩
theorem w555327 (hc : Lie.w725101) (co : Lie.w264051) {V : w508236 D.n} (h : D.w496948 U y) (h' : D.w496948 V y) (l : w398963 U ⊓ D.pp y ≤ w398963 V) :
    D.v460018 U y ⊆ D.v460018 V y := by
  intro x a
  obtain ⟨b, w747348, w583709⟩ := v724479 hc co h.1 a.1
  exact ⟨a.1, (w583709 _ (w383338 h'.2.1) (w922871 h'.2.2)).2 (l ⟨(w583709 _ (w383338 h.2.1) (w922871 h.2.2)).1 a.2, w747348⟩)⟩

theorem w819838 (hc : Lie.w725101) (co : Lie.w264051) (ch : N.w722121) : F.w973823 := by
  refine fun D U y h => ⟨fun x a => ⟨w021238 h a, (w098722 h a.1).antisymm (w098722 (w021238 h a) h.1)⟩, fun V h' s => ?_,
    fun O 𝒳 w802905 w538570 f k s => ?_⟩
  · have l : w398963 U ⊓ D.pp y ≤ w398963 V ⊓ D.pp y := fun b a => by
      obtain ⟨x, -, x1, w838305⟩ := w487949 hc co ch h.1 univ_mem a.2
      exact ⟨(w838305 _ (w383338 h'.2.1) (w922871 h'.2.2)).1 (s ⟨x1, (w838305 _ (w383338 h.2.1) (w922871 h.2.2)).2 a.1⟩).2, a.2⟩
    exact ⟨Nat.div_le_div_right (Submodule.finrank_mono l), fun c => s.antisymm (w555327 hc co h' h
      ((Submodule.eq_of_le_of_finrank_le l (by rw [w396689 h, w396689 h']; omega)).ge.trans inf_le_left))⟩
  classical
  choose! V z w456038 w475049 using k
  have n : ∀ S ∈ 𝒳, y ∈ S → D.w496948 (V S) y ∧ S = D.v460018 (V S) y := fun S a c =>
    have m := (w475049 S a).le c
    ⟨w021238 (w456038 S a) m, (w475049 S a).trans (Set.ext fun x => and_congr_right' (by
      rw [← sub_add_sub_cancel x y, Submodule.add_mem_iff_left _ m.2]))⟩
  have e : ∀ᶠ x in 𝓝 y, ∀ S ∈ 𝒳, x ∈ S → y ∈ S := (eventually_all_finite f).2 fun S a => by
    by_cases c : y ∈ S
    · exact .of_forall fun _ _ => c
    · exact (((w398963 (V S)).closed_of_finiteDimensional.preimage (continuous_sub_right (z S))).isOpen_compl.eventually_mem
        fun m => c ((w475049 S a).ge ⟨h.1, m⟩)).mono fun x m m' => (m ((w475049 S a).le m').2).elim
  obtain ⟨S, a, c⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ (s := (f.toFinset.filter (y ∈ ·)).image
    fun S => (w398963 (V S)).comap (w398963 U ⊓ D.pp y).subtype) (Set.eq_univ_of_forall fun b => by
      obtain ⟨x, ⟨x0, w862646⟩, x1, w838305⟩ := w487949 hc co ch h.1 (mem_nhdsWithin_of_mem_nhds (inter_mem (w802905.mem_nhds w538570) e)) b.2.2
      obtain ⟨S, a, c⟩ := s ⟨x0, x1, (w838305 _ (w383338 h.2.1) (w922871 h.2.2)).2 b.2.1⟩
      obtain ⟨n1, w570428⟩ := n S a (w862646 S a c)
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨f.mem_toFinset.2 a, w862646 S a c⟩),
        (w838305 _ (w383338 n1.2.1) (w922871 n1.2.2)).1 (w570428.le c).2⟩))
  rw [Finset.mem_filter, f.mem_toFinset] at a
  exact ⟨S, a.1, (w555327 hc co h (n S a.1 a.2).1 (Submodule.comap_subtype_eq_top.1 c)).trans (n S a.1 a.2).2.ge⟩

end w581521.L
