import P.M02963
import P.M04322

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w230523 (v407895 w142498 w011396 w704041 Std w707904)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w259203 (𝔩 : Lie g) {a b} (ha : a ∈ 𝔩) (hb : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem ha hb
theorem w344644 (𝔩 : Lie g) (a) : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 := 𝔩.mem_normalizer_iff a

theorem w294847 (m1 : w819929) (w743280 : w008834) (A : v460876 (g + r) ℚ) : A ∈ LieSubalgebra.lieSpan ℚ _ {A : v460876 (g + r) ℚ | w155687 A} ↔
    ∃ c a v S, w238469 a ∧ S.IsSymm ∧ A = v602622 c a v S := by
  obtain ⟨𝔭, h, -⟩ := (w743280 g r).2.1
  rw [show {A : v460876 (g + r) ℚ | w155687 A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]
  exact ⟨fun ⟨a, c, h⟩ => ⟨-c, ((m1 g r).2.1 ℚ A _).1 ⟨a, by simpa using h⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩

theorem w768367 (f : Frame) {τ : w300491 g} (hτ : τ ∈ w499241 g) (a : v460876 g ℚ) : a ∈ w707904 (-w040329 τ) ↔ ∀ m ∈ w810138.v804134 τ, m * a = a * m := by
  obtain ⟨am, le⟩ := (f.w229907 g).2.2.2.2 τ hτ
  obtain ⟨𝔷, w617143, w020316⟩ := (f.w229907 g).2.2.2.1 {a}
  simp only [Set.mem_singleton_iff, forall_eq] at w617143 w020316
  simp only [w707904, Set.mem_setOf, neg_mul, mul_neg, neg_inj, ← w617143]
  exact ⟨fun h => le 𝔷 ((w020316 _).2 h), fun h => (w020316 _).1 (Submodule.span_mono (Set.image_mono h) am.2.2)⟩

theorem w173502 (f : Frame) {τ : w300491 g} {𝔩} (h : v212767 𝔩 τ) (a : v460876 g ℚ) :
    (∀ m ∈ w810138.v804134 τ, a * m - m * a ∈ w810138.v804134 τ) ↔ ∃ b ∈ 𝔩, a - b ∈ w707904 (-w040329 τ) := by
  have hτ := h.1.1.1
  obtain ⟨am, le⟩ := (f.w229907 g).2.2.2.2 τ hτ
  have en := w768367 f hτ
  refine ⟨fun H => ?_, fun ⟨b, hb, e⟩ m hm => ?_⟩
  · have no := ((f.w624923 g τ).2.1 _ am).1
    obtain ⟨N, w314287, D⟩ := (f.w327293 g _ τ no).2.2.1
    obtain ⟨e, z, e0, hz⟩ := w230523.w542386 a
    obtain ⟨B, hB, o⟩ := D z
    have hc := (w810138.v804134 τ).smul_mem ((N : ℚ) * e)⁻¹ hB
    replace o : ∀ Y ∈ w810138.v804134 τ, ((a - ((N : ℚ) * e)⁻¹ • v886128 B) * Y).trace = 0 := fun Y hY => by
      have := congrArg (((N : ℚ) * e)⁻¹ • ·) (o Y hY)
      rwa [show v886128 z = _ from hz.symm, smul_smul, smul_zero, ← trace_smul, ← Matrix.smul_mul, smul_sub,
        inv_smul_smul₀ (by positivity)] at this
    generalize ((N : ℚ) * e)⁻¹ • v886128 B = c at hc o
    obtain ⟨b, hb, e⟩ := (T.w002667 f.w831488 f.w643367 f.w229907 f.w327293 f.w847376 f.w590891 f.w624923 g τ hτ).2.2.2.1 𝔩 h c hc
    refine ⟨b, hb, (en _).2 fun m hm => ?_⟩
    have e1 := (en (c - b)).1 ((neg_mul _ _).trans ((congrArg _ e).trans (mul_neg _ _).symm)) m hm
    have e2 := w458269 f.w327293 no ((a - c) * m - m * (a - c)) (by
      rw [show (a - c) * m - m * (a - c) = a * m - m * a - (c * m - m * c) by noncomm_ring]
      exact sub_mem (H m hm) (w259203 _ hc hm)) fun y hy => (T.w395971 _ _ _).trans (o _ (w259203 _ hm hy))
    clear * - e1 e2
    linear_combination (norm := noncomm_ring) e1 - e2
  · convert w259203 _ (h.2.1 hb) hm using 1
    linear_combination (norm := noncomm_ring) -(en _).1 e m hm

theorem w060591 (x : Ext) : w505289 := by
  obtain ⟨f, -, -, ⟨m1, -, -, -, w743280, -⟩, -⟩ := x
  intro g r τ 𝔩 U L hl w881442 A
  have mem := ((m1 g r).2.2.2 true _ _ _ w881442).1
  have w059037 := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  rw [LieSubalgebra.mem_inf, w294847 m1 w743280, w344644]
  refine ⟨fun ⟨H, c, a, v, S, sp, _, e⟩ => ?_, fun ⟨c, a, v, w573381, S, hS, e, sp, no, st⟩ =>
    ⟨fun B hB => ?_, c, a, v, S, sp, w881442.2.1 S hS, e⟩⟩
  · replace H : ∀ c' : ℚ, ∀ m ∈ w810138.v804134 τ, ∀ w ∈ U, a * m - m * a ∈ w810138.v804134 τ ∧ a * w - m * v + c' • v - c • w ∈ U ∧
        w601501 v w + (2 * c') • S - (2 * c) • 0 ∈ L := fun c' m hm w hw => by
      have := H _ ((mem _).2 ⟨c', by simp, m, hm, w, hw, 0, zero_mem _, rfl⟩)
      rw [e, w059037 _ _ _ _ _ _ _ _ sp (w881442.1 m hm)] at this
      obtain ⟨_, -, _, h1, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨h1, h2, h3⟩
    obtain ⟨-, h1, h2⟩ := H 1 0 (zero_mem _) 0 (zero_mem _)
    refine ⟨c, a, v, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [w601501] using h2), e, sp,
      (w173502 f hl a).1 fun m hm => (H 0 m hm 0 (zero_mem _)).1, fun w hw => ?_⟩
    simpa using add_mem (H 0 0 (zero_mem _) w hw).2.1 (U.smul_mem c hw)
  · obtain ⟨c', -, m, hm, w, hw, S', hS', rfl⟩ := (mem B).1 hB
    rw [e, w059037 _ _ _ _ _ _ _ _ sp (w881442.1 m hm)]
    exact (mem _).2 ⟨0, by simp, _, (w173502 f hl a).2 no m hm, _, sub_mem (add_mem (sub_mem (st w hw)
      (w881442.2.2.1 m hm v w573381)) (U.smul_mem _ w573381)) (U.smul_mem _ hw), _, sub_mem (add_mem (w881442.2.2.2 v w573381 w hw)
        (L.smul_mem _ hS)) (L.smul_mem _ hS'), rfl⟩

end w228282.w205746
