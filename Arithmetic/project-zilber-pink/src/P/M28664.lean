import P.M02029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w837530.w472589
open Matrix w581521 w581521.L w581521.Lie w581521.LT w581521.LT.A
open NormedSpace (exp)
variable {m : ℕ} {D : w063846} {L' : w148367 m} {U : w508236 D.n} {y : w295602 D.n ℝ} {J' : w295602 m ℝ}

theorem w759318 {Φ : Matrix (Fin D.n) (Fin m) ℝ} (h : y ∈ D.X) (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad D.L ℝ (Φ *ᵥ x) * Φ) (z : ad D.L ℝ (y - Φ *ᵥ J') * Φ = 0) (cn : ∀ x, ad L' ℝ x = 0 → x = 0)
    {V W : Submodule ℝ (w295602 D.n ℝ)} (w484899 : ∀ x, x ∈ V ↔ ∃ u, Φ *ᵥ u = x) (l : V ≤ W) (m : y ∈ W) (b : ∀ x ∈ W, ∀ x' ∈ W, ad D.L ℝ x *ᵥ x' ∈ V) :
    J' ∈ w715738 L' ∧ (fun x => Φ *ᵥ x + (y - Φ *ᵥ J')) '' v202846 L' J' = {x ∈ D.X | x - y ∈ W} := by
  have p : ∀ u, Φ *ᵥ u + (y - Φ *ᵥ J') ∈ w715738 D.L → u ∈ w715738 L' := fun u i => pull {()} (R := fun _ => Φ) i (fun _ => hr)
    (fun _ => by rw [w512220, Matrix.add_mul, z, add_zero, hr]) (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans
      (mulVec_zero _).symm)) cn
  have h₀ : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h
  have h' := p J' (by rwa [add_sub_cancel])
  have w417174 : D.X = w353116 D.L y '' w283160 D.L y := (connectedComponentIn_eq h).trans (w062206 h₀).1
  refine ⟨h', Set.Subset.antisymm ?_ fun x ⟨a, c⟩ => ?_⟩
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (w062206 h').1.le a
    obtain ⟨Y, -, d, -⟩ := w858976 h' c
    refine ⟨?_, l ((w484899 _).2 ⟨w353116 L' J' b - J', by rw [mulVec_sub]; beta_reduce; abel⟩)⟩
    have := w790402 (show ad D.L ℝ (Φ *ᵥ Y) *ᵥ (y - Φ *ᵥ J') = (0 : ℝ) • _ by
      rw [w605519, mulVec_mulVec, z, zero_mulVec, neg_zero, zero_smul])
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← w812465 (hr Y), ← mulVec_mulVec, ← d] at this
    convert w421469 (Φ *ᵥ Y) h using 1
    exact (add_comm _ _).trans (eq_add_of_sub_eq this).symm
  obtain ⟨ψ, e⟩ := Φ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have k : ∀ c ∈ w283160 D.L y ∩ V, Φ *ᵥ (ψ (w353116 D.L y c - y) + J') + (y - Φ *ᵥ J') = w353116 D.L y c := fun c i => by
    obtain ⟨u, t⟩ := (w484899 _).1 ((w841616 h₀ i.1 (fun u s v t => b u (l s) v (l t)) fun u s => b y m u (l s)).2 i.2)
    rw [mulVec_add, ← t, show ψ (Φ *ᵥ u) = u from LinearMap.congr_fun e u, t]
    abel
  obtain ⟨c', d, rfl⟩ := w417174.le a
  have i := b y m _ (l (b y m _ ((w841616 h₀ d (fun u s v t => l (b u s v t)) fun u s => l (b y m u s)).1 c)))
  replace i : c' ∈ V := by
    have t : w178655 D.L y *ᵥ c' = -c' := d.1
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec] at t
    rw [show c' = -(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ c') by linear_combination (norm := module) (2 : ℝ)⁻¹ • t]
    exact neg_mem i
  refine ⟨_, ((w498614.inter V.convex).isPreconnected.image (fun c => ψ (w353116 D.L y c - y) + J') fun c i =>
    ((ψ.continuous_of_finiteDimensional.continuousAt.comp ((w762531 i.1).sub continuousAt_const)).add
      continuousAt_const).continuousWithinAt).subset_connectedComponentIn ⟨0, ⟨(w328778 h₀).1, V.zero_mem⟩, ?_⟩
    (Set.image_subset_iff.2 fun c i => p _ ((k c i).symm ▸ connectedComponentIn_subset _ _ (w417174.ge ⟨c, i.1, rfl⟩))) ⟨c', ⟨d, i⟩, rfl⟩, k c' ⟨d, i⟩⟩
  simp [← (w328778 h₀).2]
theorem w341699 : ∀ x ∈ w398963 U, ∀ x' ∈ w398963 U, ad D.L ℝ x *ᵥ x' ∈ w398963 (D.w107538 U) :=
  w359305 fun x a x' b => w663332 (Submodule.subset_span ⟨x, a, x', b, rfl⟩)
theorem w181186 (h : D.Sub U) : Lie.Sub D.L (v015092 U) := fun x a w b => (Submodule.span_le (p := (v015092 U).comap ((B D.L).flip w))).2
  (Set.forall_mem_image.2 fun u c => (Submodule.span_le (p := (v015092 U).comap (B D.L (v337716 (w729349 u))))).2 (Set.forall_mem_image.2 fun v d =>
    show B D.L (v337716 (w729349 u)) (v337716 (w729349 v)) ∈ v015092 U by rw [← w442634, w412362]; exact Submodule.subset_span ⟨_, h u c v d, rfl⟩) b) a
variable (h : D.w668408 U y)
include h
theorem w910817 : D.w107538 U ≤ U := Submodule.span_le.2 fun _ ⟨x, a, x', b, e⟩ => e ▸ h.2.1 x a x' b
theorem w880243 : D.w496948 (D.w107538 U) y := ⟨h.1, fun x a x' b => Submodule.subset_span ⟨x, w910817 h a, x', w910817 h b, rfl⟩,
  fun _ a => w341699 y h.2.2 _ (w663332 (w910817 h a))⟩
theorem w869062 {u} (m : u ∈ w398963 U) : ∃ b ∈ w398963 (D.w107538 U), u - b ∈ w398963 (U ⊓ D.w481399 U) := by
  obtain ⟨b, i, j⟩ := w582146 _ (w585499 (w880243 h)) u
  have k := sub_mem m (w156905.2 (w910817 h) i)
  exact ⟨b, i, w442435.ge ⟨k, w796401.2 fun x a => w585499 (w115923 h) _ (w383338 h.2.1 x a _ k) fun x' a' => by
    rw [w519622, j _ (w341699 x a x' a'), neg_zero]⟩⟩
theorem w179104 {w} (m : w ∈ w398963 (D.w107538 U)) (c : ∀ x ∈ w398963 (D.w107538 U), ad D.L ℝ w *ᵥ x = 0) : w = 0 := by
  have k : ∀ u ∈ w398963 U, ad D.L ℝ u *ᵥ w = 0 := fun u a => by
    obtain ⟨b, i, j⟩ := w869062 h a
    rw [w605519, ← sub_add_cancel u b, mulVec_add, c b i, w796401.1 (w442435.le j).2 w (w156905.2 (w910817 h) m), add_zero, neg_zero]
  refine w585499 (w880243 h) w m fun x a => (toBilin'_apply' _ _ _).symm.trans
    ((w934931 (W := LinearMap.ker (toBilin' (w825663 D.L ℝ) w))).2 (fun v i => ?_) a)
  induction i using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨x, a, x', -, rfl⟩ := e
    rw [LinearMap.mem_ker, toBilin'_apply', ← w412362, ← neg_eq_zero, ← w519622, k _ (w663332 a), zero_dotProduct]
  | zero => exact (show w729349 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
  | add _ _ _ _ a b => exact w969224 _ _ ▸ add_mem a b
  | smul t v _ a => exact (show w729349 (t • v) = (t : ℝ) • w729349 v from funext fun _ => Rat.cast_mul _ _) ▸ Submodule.smul_mem _ _ a
end w837530.w472589
