import P.M02621
import P.M94398

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Top.U
open Matrix Module w581521.L
variable {m : ℕ} {D G H : w063846} {y z : w295602 D.n ℝ} {E : w559729}

theorem w791781 : D.w107538 (D.v804134 z) = ⊥ ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ z) *ᵥ (ψ ∘ z) = 0 := by
  refine Submodule.span_eq_bot.trans ⟨fun h φ ψ => ?_, fun h => ?_⟩
  · have := w990276.1 (w791294.2 fun _ => And.right : z ∈ w398963 (D.v804134 z))
    exact h _ ⟨_, this φ, _, this ψ, rfl⟩
  · have a : ∀ x, (∀ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ x *ᵥ (ψ ∘ z) = 0) →
        ∀ v ∈ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z), ad D.L ℚ x *ᵥ v = 0 := fun x b v c =>
      Submodule.span_le (p := LinearMap.ker (ad D.L ℚ x).mulVecLin).2 (Set.range_subset_iff.2 b) c
    have b := fun x c => a x fun ψ => by rw [w605519, a _ (h ψ) x c, neg_zero]
    have c : D.v804134 z ≤ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z) :=
      sInf_le ⟨fun x u v w => (b x u v w).symm ▸ zero_mem _, w990276.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩⟩
    rintro _ ⟨x, u, v, w, rfl⟩
    exact b x (c u) v (c w)
theorem w139163 {n : ℕ} (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ (0 : w295602 n ℝ) = 0 := funext fun _ => φ.map_zero
theorem v407508 {κ : Type} {k : κ → ℕ} {β : ∀ i, Matrix (Fin (k i)) (Fin D.n) ℚ} (hy : y ∈ D.X)
    (h : ∀ x, (∀ i, β i *ᵥ x = 0) → ad D.L ℝ y *ᵥ w729349 x = 0) {v} (a : ∀ i, w343542 (β i) *ᵥ ad D.L ℝ y *ᵥ v = 0) : ad D.L ℝ y *ᵥ v = 0 := by
  have : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = 0 := w922871 (W := ⊥) (U := ⨅ i, LinearMap.ker (β i).mulVecLin)
    (fun x b => h x ((Submodule.mem_iInf _).1 b)) _ (w990276.2 fun φ => (Submodule.mem_iInf _).2 fun i =>
      (w717446 φ _ _).symm.trans (by rw [a, w139163]))
  have b := w769347 hy (x := ad D.L ℝ y *ᵥ v) ⟨v, rfl⟩
  rw [this, mulVec_zero] at b
  exact neg_eq_zero.1 b.symm
theorem w656706 {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {α} (h : w949582 L L' α) : w949582 L L' (w343542 α) := h.v508012 ℝ
theorem w882122 {α z β z'} (a : w925012 D G α z) (b : w925012 G H β z') : w925012 D H (β * α) (w343542 β *ᵥ z + z') := by
  refine ⟨w949582.mul a.lie b.lie, ⟨?_, w791781.2 fun φ ψ => ?_⟩, fun y h => ?_, fun x e y h =>
    v407508 (κ := Unit) (β := fun _ => α) h (fun x c => a.ker x (c ()) y h) fun _ => ?_⟩
  · rw [w932100, ← Matrix.mul_assoc, w512220, Matrix.add_mul, b.w481399.1, add_zero, ← w656706 b.lie, Matrix.mul_assoc, a.w481399.1,
      Matrix.mul_zero]
  · have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad H.L ℚ (ψ ∘ z') *ᵥ β *ᵥ x = 0 := fun ψ x => by
      rw [← w194913, ← w506176, mulVec_mulVec, b.w481399.1, zero_mulVec, w139163]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (w343542 β *ᵥ z + z') = β *ᵥ (ψ ∘ z) + ψ ∘ z' := fun ψ => by
      rw [← w717446]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, w512220, add_mulVec, mulVec_add, mulVec_add, c, ← w949582.w059037 b.lie, w791781.1 a.w481399.2, w791781.1 b.w481399.2, w605519, c]
    simp
  · rw [w932100, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]
    exact b.mem _ (a.mem y h)
  · have := b.ker (α *ᵥ x) (by rwa [mulVec_mulVec]) _ (a.mem y h)
    rwa [← w506176, w512220, add_mulVec, mulVec_mulVec (w729349 x) (ad G.L ℝ z), a.w481399.1, zero_mulVec, add_zero, ← (w656706 a.lie).w059037] at this
theorem w894284 (hc : Lie.w725101) {α J} (h : w949582 D.L G.L α) (i : Function.Injective α.mulVec) (a : J ∈ D.X) (b : w343542 α *ᵥ J ∈ w715738 G.L)
    (c : G.y₀ ∈ v202846 G.L (w343542 α *ᵥ J)) : w925012 D G α 0 := by
  refine ⟨h, ⟨by rw [w611040, Matrix.zero_mul], w791781.2 fun φ ψ => by rw [w139163 ψ, mulVec_zero]⟩, fun y u => ?_, fun x e y _ => ?_⟩
  · rw [add_zero]
    exact (connectedComponentIn_eq c).le ((w656706 h).w293545 hc b ((connectedComponentIn_eq a).le u))
  · rw [i (e.trans (mulVec_zero α).symm), show w729349 (0 : w295602 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
theorem w231498 {α} (h : w949582 G.L D.L α) : D.Sub (LinearMap.range α.mulVecLin) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, h.w059037 x y⟩

namespace w878712
variable {F : Fin m → w063846} {ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ} {π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ} (d : w878712 D F ι π)
include d
theorem v331752 : ∑ j, w343542 (ι j) * w343542 (π j) = 1 := by
  simp only [← w932100]
  exact (w442127 _).symm.trans (by rw [d.sum, w568596])
theorem v780494 (u : ∀ j, w295602 (F j).n ℝ) (i) : w343542 (π i) *ᵥ ∑ j, w343542 (ι j) *ᵥ u j = u i :=
  w383890 (fun j => ((d.w942729 j).v508012 ℝ).one) (fun i j e => by rw [← w675402, d.w358304 i j e, w757076]) u i
theorem v509008 : y ∈ D.X ↔ ∀ j, w343542 (π j) *ᵥ y ∈ (F j).X := ⟨fun h j => ((d.w942729 j).hom (d.w253539 j)).2 y h, fun h =>
  ((isPreconnected_univ_pi (s := fun j => (F j).X) fun _ => isPreconnected_connectedComponentIn).image
    (fun u => ∑ j, w343542 (ι j) *ᵥ u j) (continuous_finsetSum _ fun j _ =>
      continuous_const.matrix_mulVec (continuous_apply j)).continuousOn).subset_connectedComponentIn
    ⟨_, fun j _ => (d.w253539 j).symm ▸ mem_connectedComponentIn (F j).mem, w424715 d.v331752 D.y₀⟩ (by
      rintro _ ⟨u, a, rfl⟩
      exact w112785 (fun j => (d.w942729 j).v508012 ℝ) d.v331752 fun j =>
        (congrArg (· ∈ w715738 (F j).L) (d.v780494 u j)).mpr (connectedComponentIn_subset _ _ (a j trivial)))
    ⟨_, fun j _ => h j, w424715 d.v331752 y⟩⟩
theorem v569708 {B : Fin m → w063846} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} {α : ∀ j, Matrix (Fin (F j).n) (Fin (B j).n) ℚ}
    {z : ∀ j, w295602 (F j).n ℝ} (h : ∀ j, G.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ w729349 x = 0)
    (a : ∀ j, w925012 (B j) (F j) (α j) (z j)) : ∃ γ, (∀ j, π j * γ = α j * ρ j) ∧ w925012 G D γ (∑ j, w343542 (ι j) *ᵥ z j) := by
  have g : ∀ i, π i * ∑ j, ι j * (α j * ρ j) = α i * ρ i := fun i => ext_of_mulVec_single fun l => by
    rw [← mulVec_mulVec, sum_mulVec]
    simp only [← mulVec_mulVec _ (ι _)]
    exact w383890 (fun j => (d.w942729 j).one) d.w358304 _ i
  refine ⟨_, g, ?_⟩
  have e := d.v780494 z
  generalize ∑ j, w343542 (ι j) *ᵥ z j = ζ at e
  generalize ∑ j, ι j * (α j * ρ j) = γ at g
  refine ⟨fun x => w585885 d.sum fun j => ?_, ⟨w585885 d.v331752 fun j => ?_, w791781.2 fun φ ψ => w668922 d.sum fun j => ?_⟩,
    fun y u => d.v509008.2 fun j => ?_, fun x u y v => v407508 v (fun x c => k x c y v) fun j => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.w942729 j).w314679, mulVec_mulVec, Matrix.mul_assoc _ (π j), g]
    exact w949582.mul (h j).1 (a j).lie x
  · rw [← Matrix.mul_assoc, w656706 (d.w942729 j).w314679, e, Matrix.mul_assoc, ← w932100, g, w932100, ← Matrix.mul_assoc, (a j).w481399.1,
      Matrix.zero_mul, Matrix.mul_zero]
  · rw [(d.w942729 j).w314679.w059037, ← w717446, ← w717446, e, w791781.1 (a j).w481399.2, mulVec_zero]
  · rw [mulVec_add, e, mulVec_mulVec, ← w932100, g, w932100, ← mulVec_mulVec]
    exact (a j).mem _ ((h j).2 y u)
  · rw [(w656706 (h j).1).w059037, w506176]
    exact (a j).ker _ (by rw [mulVec_mulVec, ← g, ← mulVec_mulVec, u, mulVec_zero]) _ ((h j).2 y v)
theorem v489398 {U₀} {V : ∀ j, w508236 (F j).n} (s : D.Sub U₀) (f : ∀ j, w042895 (F j) (V j)) (h : ∀ j, ∀ x ∈ V j, ∃ u ∈ U₀, π j *ᵥ u = x) :
    w042895 D U₀ := ⟨s, fun x _ => by
  rw [← w424715 d.sum x]
  refine sum_mem fun j _ => (Submodule.mem_comap (f := (ι j).mulVecLin) (x := π j *ᵥ x)).1
    (Submodule.span_le.2 ?_ ((f j).2 trivial))
  rintro _ ⟨ω, a, v, b, rfl⟩
  obtain ⟨u, c, rfl⟩ := h j v b
  refine Submodule.subset_span ⟨ι j * ω * π j, fun z => ?_, u, c, by simp [Matrix.mul_assoc]⟩
  rw [Matrix.mul_assoc, (d.w942729 j).w314679, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.w942729 j).w465623,
    Matrix.mul_assoc (ι j), a, ← Matrix.mul_assoc (ι j)]⟩
theorem pre (cm : Lie.w296332 E) (h : ∀ j, ∃ p : v930451 (F j) E, p.v783589) : ∃ p : v930451 D E, p.v783589 := by
  choose p hp using h
  choose Q w087246 w105579 using fun a : Σ j, Fin (p j).m => v653279 (J' := D.y₀) ((p a.1).P a.2) (d.w942729 a.1).w168457
    (by rw [← d.w253539]; exact (((d.w942729 a.1).v508012 ℝ).w465623 _).symm)
    (fun i e => (((p a.1).P a.2).mem i).1 (by rw [← ((d.w942729 a.1).v508012 ℂ).v361912 (((p a.1).P a.2).e i), e, mulVec_zero])) rfl
  let s := (finSigmaFinEquiv (n := fun j => (p j).m)).symm
  have c : ∀ a b : Σ j, Fin (p j).m, a ≠ b →
      ((p a.1).U a.2).map (ι a.1).mulVecLin ≤ D.w481399 (((p b.1).U b.2).map (ι b.1).mulVecLin) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e _ ⟨u, hu, rfl⟩
    refine w860166.2 ?_
    rintro _ ⟨v, w573381, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, (d.w942729 j).inc, ← mulVec_mulVec, ← mulVec_mulVec]
    by_cases t : i = j
    · subst t
      rw [(d.w942729 i).v361912, w860166.1 ((p i).sum.2 a b (fun t => e (t ▸ rfl)) hu) v w573381, mulVec_zero]
    · rw [mulVec_mulVec u, d.w358304 j i t, zero_mulVec, mulVec_zero, mulVec_zero]
  refine ⟨⟨_, _, _, _, fun k => Q (s k), cm, ⟨?_, fun i j e => c _ _ (s.injective.ne e)⟩, fun k => ?_⟩, fun k => ?_⟩
  · rw [s.iSup_comp (g := fun a => ((p a.1).U a.2).map (ι a.1).mulVecLin), iSup_sigma, eq_top_iff]
    intro x _
    rw [← w424715 d.sum x]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact (Submodule.map_iSup (ι j).mulVecLin (p j).U).le ⟨_, (p j).sum.1.ge trivial, rfl⟩
  · rw [w087246]
    exact ((p _).w698839 _).imp_left (w105579 _)
  · simp only [w087246]
    exact hp _ _
end w878712

theorem w938532 : w956105 := fun m F => by
  obtain ⟨D, ι, π, d⟩ := w611927 F
  have p := w383890 (fun j => (d.w942729 j).one) d.w358304
  refine ⟨D, ι, fun j x => ⟨(d.w942729 j).w168457 x, fun i e => ?_⟩, ⟨fun x y e => funext fun i => ?_, fun x => ⟨_, w424715 d.sum x⟩⟩,
    fun y => d.v509008.trans (by simp only [d.v780494]), fun E => d.pre⟩
  · rw [(d.w942729 j).inc, Matrix.mul_assoc, d.w358304 j i e, Matrix.mul_zero]
  · exact (p x i).symm.trans ((congrArg _ e).trans (p y i))
theorem w718892 {B : Fin m → w063846} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} (cm : Lie.w296332 E) (h : ∀ j, G.Hom (B j) (ρ j))
    (s : ∀ j, Function.Surjective (ρ j).mulVec) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ w729349 x = 0)
    (a : ∀ j, ∃ F α, w925012 (B j) F α 0 ∧ w042895 F (LinearMap.range α.mulVecLin) ∧ ∃ p : v930451 F E, p.v783589) :
    ∃ D α, w925012 G D α 0 ∧ w042895 D (LinearMap.range α.mulVecLin) ∧ ∃ p : v930451 D E, p.v783589 := by
  choose F α a b c using a
  obtain ⟨D, ι, π, d⟩ := w611927 F
  obtain ⟨γ, g, l⟩ := d.v569708 h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at l
  refine ⟨D, γ, l, d.v489398 (w231498 l.lie) b ?_, d.pre cm c⟩
  rintro j _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := s j x
  exact ⟨_, ⟨u, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, g, mulVec_mulVec]⟩
end w581521.Top.U
