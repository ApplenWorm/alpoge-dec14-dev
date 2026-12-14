import P.M07759
import P.M96084
import P.M89277
import P.M31985
import P.M82994
import P.M79344
import P.M51670
import P.M25734
set_option autoImplicit false
noncomputable section

section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w930643 (l1 : v804937) (w811750 : w128378) (g : ℕ) (R₀ : ℕ) (hB₀ : w299695.w524132 R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ w299695.E 7 R₀ ∧
    ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : v460876 g ℚ), w810138.w668408 𝔥 τ →
    w591806 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : v460876 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : v460876 g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      w488775 ((N + 2) ^ c : ℕ) e ∧ v886128 e = (q : ℚ) • ε := by
  obtain ⟨c₁, w681761, w811750⟩ := w811750 (w613553 g × w613553 g) _ (hB₀.E 1) (w056784.R.w888683 hB₀ hg₀)
  rw [w299695.w579519] at w681761
  have w565678 := w056784.R.w246701 hB₀ hg₀
  set n := Fintype.card (w613553 g)
  obtain ⟨c₂, w907182, h2⟩ := w056784.R.w876484 (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, (by refine w299695.up (w299695.v791119 (k := 6) hB₀ ?_) (by norm_num); rw [w907182]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun 𝔥 τ N ε ad sp e1 e2 w694113 w033666 => ?_⟩
  let ι := {A : v460876 g ℤ // w488775 N A ∧ v886128 A ∈ 𝔥} × (w613553 g × w613553 g)
  have cm : ∀ X : v460876 g ℚ, (∀ i : ι, (v886128 i.1.1 * X - X * v886128 i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, w507898.2 b, a⟩, (i, j))) (sp hA))
  have w175595 : ∀ X : v460876 g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → w292559 ℝ X * w040329 τ = w040329 τ * w292559 ℝ X := fun X h =>
    sub_eq_zero.1 (w480038 (U := ⊥) (fun A hA => by
      change w292559 ℝ X * w292559 ℝ A - w292559 ℝ A * w292559 ℝ X = 0
      rw [← w838420, ← w838420, h A hA, sub_self]) _ ad.2.2)
  have w747348 : ∀ (i : ι) k, |w411305 i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    w507898.1 (by push_cast; exact w874914 i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have w042049 : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have w182631 : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have w682313 : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : v460876 g ℤ // w488775 P φ ∧ ∀ A ∈ 𝔥, A * v886128 φ = v886128 φ * A}
  have w926895 : w292559 ℝ ε * w292559 ℝ ε = w292559 ℝ ε := by rw [← w838420, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * w292559 ℝ ε).trace := fun φ =>
    w107632.w936535 φ.1 (w292559 ℝ ε) (v886128 φ.1 * ε).trace (by
      rw [← w351777]; change _ * (w292559 ℝ _ * _) = w292559 ℝ _ * _
      rw [← w838420, ← w838420, ← mul_assoc, ← w033666 _ φ.2.2, mul_assoc, e1]) (by rw [← w062407, w838420, ← w351777]; rfl)
  choose y hy using ex
  obtain ⟨q, z, w087246, w105579, w358612, w862949⟩ := (w811750 (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => w411305 i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (w747348 i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (w507898.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := w305373 l1 ad.1 w926895 (by rw [← w796599, ← w838420, ← e2, w838420]; rfl) (w175595 ε w694113)
          (w351777 φ.1 ▸ w175595 _ φ.2.2) (w001993.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨w427383 (w292559 ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← w351777]; change (w292559 ℝ (v886128 i.1.1) * w292559 ℝ ε - w292559 ℝ ε * w292559 ℝ (v886128 i.1.1)) _ _ = _
        rw [← w838420, ← w838420, w694113 _ i.1.2.2]; simp
      · exact (w170027 φ.1 _).trans (hy φ).symm⟩
  have w684624 : ∀ z : w613553 g × w613553 g → ℤ, (∀ i : ι, ∑ k, w411305 i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * v886128 (w527224.G.v482476 z) = v886128 (w527224.G.v482476 z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left w182631 _
  refine ⟨q, w527224.G.v482476 z, w087246, w105579.trans le, w507898.2 fun i j => (w358612 (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (v886128 (w527224.G.v482476 z) - (q : ℚ) • ε) = (v886128 (w527224.G.v482476 z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, w694113 A hA, w684624 z (fun i => by simpa using w862949 (.inl i)) A hA]
  have d2 : ∀ φ : ι', (v886128 φ.1 * (v886128 (w527224.G.v482476 z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have w456038 : (v886128 φ.1 * v886128 (w527224.G.v482476 z)).trace = q * y φ :=
      (w170027 φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast w862949 (.inr φ))
    have w475049 : (v886128 φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← w062407, w838420, Rat.cast_intCast, hy, ← w351777]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, w456038, w475049, smul_eq_mul, sub_self]
  generalize v886128 (w527224.G.v482476 z) - (q : ℚ) • ε = δ at *
  let f : (w613553 g × w613553 g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨w527224.G.v482476, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, w247127, w187560, rfl⟩
        exact d2 ⟨w527224.G.v482476 w, w507898.2 fun i j => (w247127 (i, j)).trans (by exact_mod_cast p2), w684624 w w187560⟩)
    ((w811750 ι (2 * N) (fun i => w411305 i.1.1 i.2) 0 fun i => ⟨by simp, w747348 i⟩).1 (w427383 (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have w513829 := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold w238469 at s
      change (v886128 i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * v886128 i.1.1) _ _ = 0
      generalize v886128 i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + w513829 * A * j * δᵀ * j
          + j * Aᵀ * w513829 * δᵀ * j]
      rfl)
  refine w337954 (K := ℝ) (((w246079 l1 ad.1 (w175595 δ d1)).2 ?_).trans w884746.symm)
  have := w062407 (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, w838420, w838420, w838420, w796599, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this
end w228282.w642562.G
end
section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w196953.w714008 (F : w196953) (w245487 : w357124) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : w299695.w524132 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ w299695.E 1 R₀) : ∃ e : ℕ, e ≤ w299695.E 11 R₀ ∧ ∀ (a : Bool → w300491 (g + r)) (N : ℕ), (∀ j, w869835 c (a j)) →
    w117227 (w902915 ⊥ (v381367 a)) N → ∃ 𝔮, w117227 𝔮 ((N + 2) ^ e) ∧ w228282.v804134 (a true) ≤ 𝔮 ∧ 𝔮 ≤ w902915 ⊥ (a true) ∧
      ∀ T : Bool → w300491 (g + r), (∀ j, T j ∈ w982834 g r) → w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 T) → w779923 (T true) ∈ w228282.v015092 (w228282.v804134 (a true)) := by
  obtain ⟨e, w920093, w245487⟩ := w245487 (g + g) (r + r) c hc _ (hB₀.E 1) (w056784.R.w502888 hB₀ hg₀ hg₀) (w056784.R.w502888 hB₀ hr₀ hr₀) hc₀
  rw [w299695.w579519] at w920093
  refine ⟨e, w920093, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.w750750 fun j => (ha j).1
  have ad := F.w532563 m w643279
  obtain ⟨h, _, h1, h2, -⟩ := w245487 _ _ N (((F.w021248 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have w747348 : w779923 (v381367 a) ∈ w228282.v015092 (w622898 (w228282.v804134 (a true))) := w971400.2 fun l => by
    rw [gb, w212386 _ (map_zero l)]
    exact ⟨w071019 _ _ _, w071019 _ _ _, by rw [w071019, if_pos rfl]; exact w971400.1 (F.w958473 (ha true).1).2.2 l⟩
  have w583709 : w240665 ⊥ (v381367 a) ≤ w622898 (w228282.v804134 (a true)) := sup_le (F.w731507 m w747348) (w163321 _)
  let 𝔮 : Lie (g + r) := w249103 (fun A => ∃ Y ∈ w902915 ⊥ (v381367 a) ⊓ w622898 ⊤, w582664 true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, w922871 h k, by rw [w403713, w759329, w759329, h.2.1, k.2.1]; simp⟩)
  have w087246 : ∀ Y ∈ w902915 ⊥ (v381367 a), w582664 true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨w223984, y2⟩ := w765809.1 hY
    obtain ⟨d, y2⟩ := w294847.1 y2
    refine ⟨v388347 fun j => w582664 j j Y, ⟨w765809.2 ⟨fun b hb => ?_, w294847.2 ⟨d, w414830 y2.w582664⟩⟩, w071019 _ _ _, w071019 _ _ _,
      trivial⟩, w071019 _ _ _⟩
    obtain ⟨w456038, w475049, -⟩ := w583709 hb
    obtain ⟨w303567, w824431, -⟩ := w583709 (w223984 b hb)
    refine (congrArg (· ∈ w240665 ⊥ (v381367 a)) (w585479 fun s t => ?_)).mpr (w223984 b hb)
    rw [w403713, w796968, w670100]
    cases s <;> cases t
    · rw [w403713, w759329, w759329, w456038, w475049]; simp
    · rw [w456038, w303567]; simp
    · rw [w475049, w824431]; simp
    · rw [w403713, w759329, w759329, w456038, w475049]; simp
  refine ⟨𝔮, ⟨1, w893815, ?_⟩, F.w731507 (ha true).1 (w971400.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have w223984 : Y ∈ Submodule.span ℚ (Set.range fun k => v886128 (h k)) := w230034 (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact w756336 (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (w382815 hY.1)))
    refine (Submodule.mem_comap (f := w264941 true true)).1 (Submodule.span_le.2 ?_ w223984)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨w087246 _ (w230034 (K := ℂ) (U := (w902915 ⊥ (v381367 a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), w582664 true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (w903492 _).symm⟩
  · have := w087246 _ (w971400.1 ad.2.2 l)
    rwa [gb, w212386 _ (map_zero l), w071019, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := w565087 (w121806 w583709 (F.w860246 m w643279 (w382815 hY.1)))
    rw [gb, w403713, w796968, w670100] at this
    exact F.w668955 (ha true).1 w643279 (w294847.2 ((w294847.1 (w765809.1 hY.1).2).imp fun _ h => h.w582664 true))
      (w121806 (le_sup_left.trans (F.w625678 (ha true).1 w643279)) this)
  · have := w565087 (F.v202846 m k w747348)
    rwa [(F.w750750 hT).2, w071019, if_pos rfl] at this
end w228282.w642562.G
end
section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w196953.w618085 (F : w196953) (w605206 : w537219) (ms : w030776) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : w299695.w524132 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ w299695.E 1 R₀) : ∃ e : ℕ, e ≤ w299695.E 11 R₀ ∧ ∀ (𝔮 : Lie (g + r)) a N,
    w869835 c a → w228282.w668408 𝔮 a → w117227 𝔮 N → ∃ (q : ℕ) (v₀ : w228282.w772616 g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ w488775 ((N + 2) ^ e : ℕ) v₀ ∧ w591806 𝔥.toSubmodule ((N + 2) ^ e) ∧ w591806 B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, w769232 A' = A) ∧ (∀ b ∈ B, ∃ S, v602622 0 0 b S ∈ 𝔮) ∧
      ∀ T, w228282.w668408 𝔮 T → w810138.w668408 𝔥 (v918804 T) ∧ w340883 T - w292559 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ w821985 ℝ B := by
  obtain ⟨e, w920093, ms⟩ := ms g r c hc _ (hB₀.E 1) (w299695.w718892 1 hg₀) (w299695.w718892 1 hr₀) hc₀
  rw [w299695.w579519] at w920093
  refine ⟨e, w920093, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, w087246, w105579, s1, v1, -, w391106, w247127, w187560, w888094, p1', -⟩ := ms 𝔮 a N red (F.w831843 ad) sz
  obtain ⟨p, d, w160042, w744651⟩ := F.w586492 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : w228282.w668408 𝔮 T) => (((F.w399601 g r _ (F.w399601 g r _ p).1).2.2.2 _ _ (w976639 d w391106)).2.2 T h.1).2.1 h
  obtain ⟨w881442, le, eq, -⟩ := (w605206 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 w247127
  have mem : ∀ A ∈ v918797 𝔩, ∀ v ∈ v527400 𝔩, _ ∈ 𝔮 := fun A hA v w573381 => w160042 A v 0 (w881442.1 A hA) ▸
    (w391106 _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ w881442).1 _).2 ⟨0, fun _ => rfl, A, hA, v, w573381, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, w087246, w105579, w507898.2 (by exact_mod_cast v1), w888094, p1', w881442.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.w913491 _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, w823203, w748634⟩ := w744651 T h.1
    have := ((w605206 g r _ t1).2.1 _ _ _ w881442).1.1 ((congrArg (w228282.w668408 · _) (eq (w187560 ad))).mp (tr T h))
    rw [w823203, w748634] at this
    exact ⟨this.1, this.2.1⟩
theorem w582391 (F : w196953) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (w605206 : w537219) (ms : w030776) (w245487 : w357124) (w811750 : w128378) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) (R₀ : ℕ) (hB₀ : w299695.w524132 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hc₀ : c₀⁻¹ ≤ w299695.E 1 R₀) : ∃ c : ℕ, c ≤ w299695.E 20 R₀ ∧
    ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (R : G) (N : ℕ), w029817 ρ π 𝒯 →
    (w154094 ℚ (ρ true R) - 1) * (w154094 ℚ (ρ true R) - 1) = 0 → w238469 (w154094 ℚ (ρ true R) - 1) → w769232 (w154094 ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, w869835 c₀ (a j)) → w117227 (w902915 ⊥ (v381367 a)) N → (∀ T ∈ 𝒯, w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 T)) → ∀ s ∈ 𝒯,
    (∀ γ, w154094 ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ w902915 (w941953 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, v468098 N' (s true) := by
  obtain ⟨c₁, w681761, w314679⟩ := F.w714008 w245487 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₂, w167458, w454723⟩ := F.w618085 w605206 ms g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₃, w249824, w720176⟩ := w930643 F.l1 w811750 g R₀ hB₀ hg₀
  have w565678 := w056784.R.w246701 hB₀ hg₀
  obtain ⟨c₄, w158270, w951349⟩ := w056784.R.w876484 (Fintype.card (w613553 g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, (by refine w299695.up (w299695.v791119 (k := 11) hB₀ ?_) (by norm_num); rw [w158270]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun G _ ρ π 𝒯 R N D r1 r2 w080042 a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, w617143, w020316, w209388, w574720⟩ := w314679 a N red sz
  have w564880 : ∀ T ∈ 𝒯, w228282.w668408 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (w765809.1 (w209388 hA)).2, w121806 w020316 (w574720 T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, w087246, bv, s1, s2, hb, h1, h2, h3⟩ := w454723 𝔮 _ _ (red true) (w564880 a ha) w617143
  have w464246 : ∀ γ δ, w919917 ℚ (ρ true γ) (w154094 ℚ (ρ true δ) - 1) = w154094 ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [w362404, map_mul, map_mul, map_inv]
  have w153357 : ∀ δ, w769232 (w154094 ℚ (ρ true δ) - 1) = w154094 ℚ (π true δ) - 1 := fun δ => by
    rw [w392626, w594174, w154094, w154094, (D.w462907 true δ).2]; rfl
  have w794211 : ∀ γ, w642604 0 (w154094 ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => w464246 γ R ▸ w642604.w691908
    ⟨r2, by rw [sub_mul, w862482 (D.w462907 true R).1]; simp⟩ (D.w462907 true γ).1
  have w838305 : ∀ γ, (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) * (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← w153357, ← w987482 (w794211 γ) (w794211 γ), ← w464246, ← w501556, r1, w999405]; rfl
  have w066151 : ∀ γ, (w154094 ℝ (π true (γ * R * γ⁻¹)) - 1) * (w154094 ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← w568881, ← w838420, w838305, w884746]
  have xs : ∀ γ, w238469 (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.w082227 (w794211 γ)
    rwa [w153357] at h
  obtain ⟨𝒰, u1, w780697⟩ := w318008 D.pure R w838305 xs
  have w874362 : ∀ T ∈ 𝒯, w040329 (v918804 (T true)) ∈ w398963 (w810138.v804134 (v918804 (a true))) := fun T h =>
    w966932 (w121806 (le_sup_left.trans (F.w455082 w285968 (m a ha _) w643279)) (w574720 T (m T h) (ad T h))) (F.w719554 (m T h _))
  have ja : ∀ δ, w919917 ℝ (π true δ) (w040329 (v918804 (a true))) ∈ w398963 (w810138.v804134 (v918804 (a true))) := fun δ => by
    have := w874362 _ (D.w006465 δ a ha)
    rwa [F.w628050 (m a ha _) (D.w462907 true δ).1 (D.w462907 true δ).2, (w982188 F.w079641 _ (τ := v918804 _) (m a ha _).2).2] at this
  have w173738 : w810138.w496948 𝒰 (v918804 (a true)) := w780697 _ ⟨a, ha, rfl⟩
  have w131407 : w810138.w496948 𝒰 (v918804 (s true)) := w780697 _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, w456038, w475049, w694113, w033666, hk, sk, w648164, w247127⟩ := w130066 F.l1 w285968 w924829 w497427 u1 (by rintro _ ⟨γ, rfl⟩; exact w838305 γ) w173738 w131407
    (by rintro _ ⟨γ, rfl⟩
        refine w225675 w285968 w173738.1 (w446195 ?_)
        rw [w568881, (w755921 (w066151 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.w797543 w285968 (m s hs _) w318180 (nu γ); rwa [w153357] at this) (w874362 s hs) (h3 _ (w564880 a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.w797543 w285968 (m a ha _) w643279 (w209388 x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := w720176 𝔥 _ _ ε (h3 _ (w564880 a ha)).1 (w677431 s1 (w596892 N c₁ c₂)) E.idem E.adj w694113 w033666
  have K1 := w596892 N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have w513889 := (w596892 N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have w961996 := w951349 N
  rw [pow_mul] at w961996
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 w513889 w961996 K0
  refine ⟨_, le_trans ?_ w961996, w425964 q0 p0 K0 (w006661 be (Nat.cast_le.2 K2)) (w006661 bv (Nat.cast_le.2 w513889)) he
    (w677431 s1 w513889) (w677431 s2 w513889) E.idem E.adj w694113 hb hk sk (fun b h => ?_) w648164 (h3 _ (w564880 s hs)).2 w247127 ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (w087246.trans w513889))).trans_eq (by ring)
  · obtain ⟨b₁, w223984, y2⟩ := v989340 F.l1 w173738 (fun x hx => hb x (w456038 hx))
      (fun w hw => w305865 (U := 𝔥.toSubmodule) hb _ (h3 _ (w564880 a ha)).1.2.2 _ (w756336 hw)) b h
    have w501625 := E.kill _ (w292559 ℝ (b - b₁)) fun x hx => by rw [← w838420, y2 x hx, w884746]
    have w822701 : w292559 ℝ ε * w292559 ℝ b₁ - w292559 ℝ b₁ = 0 := w476797 (w250711 (w292559 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change w292559 ℝ ε * w292559 ℝ (x * w) - w292559 ℝ (x * w) = 0
      rw [w838420, ← Matrix.mul_assoc, E.unit (w292559 ℝ x) (w646576 hx), sub_self]) b₁ w223984
    rw [w230349, Matrix.mul_sub, sub_eq_zero.1 w822701, ← w838420, sub_eq_zero] at w501625
    rw [w337954 w501625]
    have z0 : v602622 0 0 (0 : w228282.w772616 g r ℚ) 0 = 0 := by simpa using (F.w244611 (-1) 0 0 (0 : w228282.w772616 g r ℚ) 0 0 0).symm
    let f : w228282.w772616 g r ℚ →ₗ[ℚ] v460876 (g + r) ℚ := ⟨⟨fun v => v602622 0 0 v 0, fun v v' => by
      simpa using (F.w244611 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.w244611 t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (w240665 (w941953 r) (s true)).toSubmodule.comap f)).2 ?_ w223984
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (w240665 (w941953 r) (s true)).toSubmodule.comap (f ∘ₗ w566685 w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.w557232 (m a ha _) (w209388 t1)
    have w597550 := w672810 F D w318180 hs a ha
    have w823203 := neg_mem (w960584.1 (sup_le ((F.w842896 w597550.1 w597550.2.1).1 w597550) (w163321 _) t2) _ fun δ => by
      rw [w464246 δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, w748634⟩ := F.w082227 (w794211 γ)
    rw [map_one, w903492, neg_sub, w748634, w153357, F.w474558 _ _ _ _ _ _ (xs γ) w770359] at w823203
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at w823203
    obtain ⟨_, w874698⟩ := F.w557232 (m s hs _) w823203
    exact F.w566400 (m s hs _) w874698
  · obtain ⟨w223984, y2⟩ := w982188 F.w079641 (π true (1 * R * 1⁻¹)) w131407.1
    have w501625 : w154094 ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ w398963 𝒰 := w568881 (K := ℝ) _ ▸ w646576 (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have w822701 := neg_mem (w480038 w131407.2.2 _ w501625)
    rw [neg_sub] at w822701
    refine ⟨_, ⟨w223984, w627527 w475049 (w446195 ?_)⟩, fun h => w080042 ?_⟩
    · rw [y2, (w755921 (w066151 1) _).2]
      exact add_mem (nsmul_mem w822701 2) (w001658 (fun _ a _ b => w922871 a b) _ w501625 _ w822701)
    · rw [h, w919917] at y2
      have w372155 := (w246079 F.l1 w131407.1 (z := w154094 ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := w428556 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize w154094 ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize w154094 ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * w040329 (v918804 (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (w275349 w285968 w131407.2.1 w501625), neg_mul, mul_assoc (J (Fin g) ℝ), w066151]; simp)
      rw [← w568881, ← w884746] at w372155
      rw [w153357]; simpa using w337954 w372155
theorem w315027 (F : w196953) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (red : N.w679189) (w605206 : w537219) (ms : w030776) (w245487 : w357124) (w811750 : w128378) : w063459 :=
  fun g r R₀ hB₀ hg₀ hr₀ => by
  obtain ⟨c₀, hc, hc₀, red⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀⁻¹ ≤ w299695.E 1 R₀ ∧ ∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c₀ (v089970 γ.1 τ) :=
    ⟨1 / N.v040221 g, by unfold N.v040221; positivity, by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 (by refine w299695.up (w299695.v791119 (k := 0) hB₀ ?_) (by norm_num); unfold N.v040221; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
      fun τ h => ((red g).1 τ h).imp fun _ => (red g).2 _⟩
  obtain ⟨c, w232015, e0⟩ := w582391 F w285968 w924829 w497427 w605206 ms w245487 w811750 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  refine ⟨c, w232015, fun G _ ρ π 𝒯 R N D r1 r2 w080042 a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.w894543 g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.w267680 D hα
  obtain ⟨δ, d1, -, -, w485701⟩ := F.w263080 hα
  have c := F.w980762 (𝔲 := ⊥) (F.w750750 (D.mem a ha)).1 d1
  rw [w485701 a (D.mem a ha)] at c
  have e : ∀ x : w467740 (g + r), v886128 (x.1 - 1) = w154094 ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have w794211 : w642604 0 (w154094 ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, w862482 (D.w462907 true R).1]; simp⟩
  obtain ⟨N', n1, w570428⟩ := e0 G _ π' _ R N D' (by
      rw [w478986, ← w362404, ← w501556, ← e, ← w527224.G.w231131, r1, show v886128 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        w999405]) (by rw [w478986, ← w362404]; exact w929157 _ _ w794211.1) (fun h => w080042 (by
      obtain ⟨α₀, e0⟩ := F.w618179 (hα true)
      rw [w478986, ← w362404, w165835 w794211 (hα true) e0] at h
      have := congrArg (w919917 ℚ α₀⁻¹) h
      rw [w195912, w999405, ← e] at this
      rw [← sub_eq_zero, ← w594174 (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.v159054 d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (w228282.w668408 _) (w485701 P (D.mem P hP))).mp (((F.v159054 d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [w478986, ← w362404]
      refine (w998303 (F.w980762 (D.mem s hs true) (hα true)) _).1 (F.w831031 (D.mem s hs true) w318180
        (w294847.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← w362404]; exact w794211.w691908 (D.w462907 true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, w570428⟩
end w228282.w642562.G
end
section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w225714 (F : w196953) (w285968 : w129794) (w605206 : w537219) : w096828 := fun g r R₀ hB₀ hg₀ _ => by
  have w565678 := w056784.R.w246701 hB₀ hg₀
  obtain ⟨c, w461579, hc⟩ := w056784.R.w876484 ((Fintype.card (w613553 g) + 2) ^ 10) (2 * 10)
  refine ⟨c, (by refine w299695.up (w299695.v791119 (k := 1) hB₀ ?_) (by norm_num); rw [w461579]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, w314287, e1, e2, _, bv, sk, s1, s2, w456038, w475049, w648164, w573381, w247127, w187560⟩ => ?_⟩
  have m := (F.w280848 h hγ).1
  have ii := F.w226997 h hγ
  generalize v089970 γ.1 T = T₁ at w475049 w648164 w573381 w247127 w187560 m ii
  have w881442 : w279396 𝔨 B (w887573 B) := ⟨sk, fun S hS => w318180 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (w456038 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, w160042, w744651⟩ := F.w586492 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, w823203, w748634⟩ := w744651 T₁ m
  obtain ⟨𝔫, c1⟩ := w652222 d (w228282.mk false 𝔨 B (w887573 B))
  obtain ⟨w557982, c2⟩ := w648601 γ⁻¹ 𝔫
  have w966260 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have un : ∀ {κ : Type} (b : Matrix (w613553 g) κ ℚ), v886128 e * b = N • b → ((N : ℝ)⁻¹ • w292559 ℝ (v886128 e)) * w292559 ℝ b - w292559 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← w838420, k, ← Nat.cast_smul_eq_nsmul ℚ, w416185, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ w966260, one_smul, sub_self]
  have w780697 : ∀ b ∈ w821985 ℝ B, ((N : ℝ)⁻¹ • w292559 ℝ (v886128 e)) * b = b := fun b hb =>
    sub_eq_zero.1 (w983115 (w250711 _ - LinearMap.id) ⊥ (fun b hb => un b (w475049 b hb).1) b hb)
  have i0 := F.w620992 w285968 w605206 t1 u w881442 (ε := (N : ℝ)⁻¹ • w292559 ℝ (v886128 e)) (by
      have := congrArg (fun M => w292559 ℝ (v886128 M)) e2
      simp only [w527224.G.w231131, w838420, show v886128 (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [v886128, J, one_apply], w796599] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (w134771 (w250711 _ - LinearMap.id) ⊥ (fun b hb => un b (w456038 b hb).1) Y hY)) w780697
    (fun b hb => by
      rw [(F.w399601 g r _ p).2.2.1 _ _ t1, t2, w160042 _ _ _ w770359]
      have := add_mem (w475049 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : w228282.v482476 g _ ≤ w240665 (w941953 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.w244611] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show w601501 b₀ 0 = 0 by simp [w601501]] using this)
    (by rw [w823203, smul_mul_assoc]; exact Submodule.smul_mem _ _ w648164) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ w573381
      have k' := sub_eq_zero.1 (un (v886128 e) (by
        rw [← w527224.G.w231131, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← w780697 _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (v886128 e) = w292559 ℝ (v886128 e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [w748634]
      convert k using 3
      ext; simp [w343542]) (w823203 ▸ w247127) (w823203 ▸ w187560)
  have w674330 := F.w927897 (F.w837989 (w208700 hγ)) c2 (F.w927897 p c1 i0)
  rw [t2, ← F.w411693, ii] at w674330
  have sp := F.w951664 w881442 (P := (Fintype.card (w613553 g) + 2) * (N + 2) ^ 2) w314287 (by nlinarith [Nat.zero_le (Fintype.card (w613553 g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (w613553 g) * (N + 2) ^ 2)])
    (w378386.up (a := N ^ 2) ⟨v₀, w507898.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (w613553 g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨w557982, w674330.1, w674330.2.1, w674330.2.2, (F.v159054 (w208700 hγ) c2).1 _ (w813017 ⟨1, w893815, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, w617143, w020316⟩ => ⟨a, Z, w617143, w020316.trans (w903492 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c
end w228282.w642562.G
end
section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w192912 (w395834 : w527224.w254092) (gp : w941161) (G R₀ : ℕ) (hB₀ : w299695.w524132 R₀) (hg₀ : G ≤ R₀) : ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧
    ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* w467740 G) (α α' : w467740 G) (A : Set Γ)
    (y : w662671 G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, w217070 4 (σ γ).1 1) → (∀ γ, w217070 4 (σ' γ).1 1) → 2 ≤ B →
    w488775 B (w416691 α * y * w416691 α'⁻¹) → w527224.w681938 (w419497 α σ) A B → w527224.w681938 (w419497 α' σ') A B → ∃ w219439 : ℕ, 0 < w219439 ∧
      (w219439 : ℝ) ≤ B ^ (K + 2) ^ c ∧ w133511 K c w219439 fun γ => w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ := by
  obtain ⟨c₃, w249824, w395834⟩ := w395834 G R₀ hB₀ hg₀
  obtain ⟨c₄, w828077, gp⟩ := gp ((w613553 G × w613553 G) × (w613553 G × w613553 G)) _ (hB₀.E 1) (w056784.R.w324704 hB₀ hg₀)
  rw [w299695.w579519] at w828077
  refine ⟨c₃ + 1 + c₄, (by refine w299695.up (w299695.v791119 (k := 4) hB₀ ?_) (by norm_num); repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := w395834 Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : w662671 G ℤ →+ ((w613553 G × w613553 G) × (w613553 G × w613553 G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((w613553 G × w613553 G) × (w613553 G × w613553 G) → ℤ) →+ w662671 G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, w416691 (w419497 α σ γ) * (w416691 α * y * w416691 α'⁻¹) * w416691 (w419497 α' σ' γ)⁻¹ =
      w416691 α * (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹) * w416691 α'⁻¹ := fun γ => by
    rw [w478986, w478986, _root_.conj_inv, w027128, w027128, w027128, w027128]
    linear_combination (norm := noncomm_ring) w416691 α * w416691 (σ γ) * w107333 α * y * w416691 α'⁻¹ * w416691 α' * w416691 (σ' γ)⁻¹ * w416691 α'⁻¹
      + w416691 α * w416691 (σ γ) * y * w107333 α' * w416691 (σ' γ)⁻¹ * w416691 α'⁻¹
  obtain ⟨w219439, n1, w570428, w074350⟩ := gp Γ (fun γ => e (w416691 (w419497 α σ γ) * (w416691 α * y * w416691 α'⁻¹) * w416691 (w419497 α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := w326220 (w419497 α σ) (w419497 α' σ') (fun γ => w212980 α (f γ)) (fun γ => w212980 α' (f' γ))
        (w416691 α * y * w416691 α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (w962675 hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have w399631 : ∀ x, w416691 α⁻¹ * (w416691 α * x * w416691 α'⁻¹) * w416691 α' = x := fun x => by
    linear_combination (norm := noncomm_ring) w107333 α * x * w416691 α'⁻¹ * w416691 α' + x * w107333 α'
  refine ⟨w219439, n1, w570428.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at w074350
    have := w074350 l hl hd (φ.comp (((AddMonoidHom.mulRight (w416691 α')).comp (AddMonoidHom.mulLeft (w416691 α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (w399631 _)).symm.trans (k γ))
    refine ⟨j, w785669 (fun γ ⟨γ', s, w456038, w475049⟩ => ⟨γ', s, fun i => ?_, w475049.trans (congrArg φ (w399631 _)).symm.dvd⟩) (by omega) k⟩
    have := w307545 (w899084 (w416691 α) w456038) (w416691 α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem w997139 (F : w196953) (w166225 : w556393) (w395834 : w527224.w254092) (gp : w941161) (e1 : w137806) (e2 : w063459) (w504903 : w299911) : w347178 :=
  fun g r M c₀ d _ R₀ hB₀ hg₀ hr₀ w140021 hc₀ hd₀ => by
  obtain ⟨c₁, w681761, w504903⟩ := w504903 g r c₀ d R₀ hB₀ hg₀ hr₀ hc₀ hd₀
  obtain ⟨c₂, w167458, w312980⟩ := w192912 w395834 gp (g + r) _ (hB₀.E 1) (w056784.R.w502888 hB₀ hg₀ hr₀)
  rw [w299695.w579519] at w167458
  obtain ⟨c₃, w249824, e2⟩ := e2 g r R₀ hB₀ hg₀ hr₀
  obtain ⟨c₄, w158270, pb⟩ := w299695.w021302 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, (by refine w299695.up (w299695.v791119 (k := 40) hB₀ ?_) (by norm_num); rw [w158270, Nat.ceil_ofNat]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun X hX => ?_⟩
  obtain ⟨B, w355865, e1⟩ := e1 g r M (2 ^ X ^ c₁) (R₀ + 2 ^ X ^ c₁) (hB₀.mono (Nat.le_add_right _ _)) (le_add_right hg₀)
    (le_add_right hr₀) (le_add_right w140021) (Nat.le_add_left _ _)
  refine ⟨B, w056784.R.shift (hB₀.E 42) (w299695.w633640 _ _) (w299695.up w681761) le_rfl w355865, fun e _ h S Γ ρ hd w321856 => ?_⟩
  clear w355865 w681761 w167458 w249824 w158270
  obtain ⟨s, y, n, β, w443008, T, π, A, α, w153357, D, gen, w747348, w583709, a, ha, s1, s2, ad⟩ := w504903 X e h S Γ ρ hX hd w321856
  refine ⟨s, y, n, β, w443008, T, w153357, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have w303042 : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := w962675 hE 2
  have w816711 : ∀ j γ, w217070 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (w321856.grp γ).2.1 (w070244 j p) (w070244 j q)
    rw [(w321856.grp γ).1, ← w493842] at this
    change _ ∣ (w582664 j j (v388347 fun j => (ρ j γ).1) - w582664 j j (v388347 fun _ => 1) : v460876 (g + r) ℤ) p q at this
    rwa [w071019, w071019, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, w527224.w681938 (w419497 (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨w006661 ((w747348 j).2 γ (.inl k)).1 w303042, w006661 (w974903 ((w747348 j).2 γ (.inl k)).1) w303042⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have w375114 : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := w153357.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (w747348 j).1
  rcases t with t | t
  · obtain ⟨w219439, n1, w570428, w074350⟩ := w003850 hW (fun i => w931005 ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : w642718 g r M)) _
      fun i ⟨st, b, l1, w079641⟩ => w312980 Γ (ρ true) (ρ false) (α true) (α false) A (w416691 (κ i)) K _ gen (w816711 _) (w816711 _)
        (hE.trans w303042) (by
          have := w583709 i _ b (w406090 st.1) l1 w079641
          rw [← w027128, ← w027128]
          exact w006661 (w677139 this (w292773 (w974903 this))) (w778835 hE).1) (sh _) (sh _)
    refine ⟨w219439, n1, w570428.trans w375114, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (w074350 (fun L z => ∀ A, v886128 A ∈ w902915 𝔲 (w210497 false p.2.1) → ∃ B, v886128 B ∈ w902915 𝔲 (w210497 true p.2.1) ∧ w217070 L (v987712 z A) B)
      (fun i ⟨st, b, l1, w079641⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i w059037 => w785669
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i w059037)⟩
    · by_contra ne
      have w391106 : ∀ γ, w810138.w773707 (v886128 (ρ true γ * κ i * (ρ false γ)⁻¹).1) (w902915 𝔲 (w210497 false p.2.1)) (w902915 𝔲 (w210497 true p.2.1)) :=
        fun γ => w350154 (fun A hA => by_contra fun k => ne ((w962049 w166225 hA (by rwa [w174126])).imp fun φ k =>
          ⟨⟨γ, by rw [← w027128, ← w027128]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.w267680 D hα
      obtain ⟨δ, d1, -, -, w485701⟩ := F.w263080 hα
      have hκ := w406090 st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.w980762 (𝔲 := ⊥) (F.w750750 (D.mem a ha)).1 d1
      rw [w485701 a (D.mem a ha)] at c
      have cl : (fun j => cond j (v089970 (κ i).1 b) b) ∈ closure (w844389 S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => w210497 j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, w079641.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (w153357.w059037 i).2 _ (by simpa [w468798.v017302] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (v089970 (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (w698765 (w698765 (hα _) hκ) (w208700 (hα _))) (by exact_mod_cast w583709 i _ b hκ l1 w079641) (F.w280848 l1.1 (hα _)).1
        (by
          convert F.w017993 hα D.mem (by rintro (_ | _); exacts [l1.1, w079641.1]) cl using 1
          funext j; cases j
          · rfl
          · change v089970 _ (v089970 _ _) = v089970 _ (v089970 _ _)
            rw [← F.w402439 l1.1 (w698765 (w698765 (hα _) hκ) (w208700 (hα _))) (hα _), inv_mul_cancel_right,
              F.w402439 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.v159054 d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (w228282.w668408 _) (w485701 P (D.mem P hP))).mp (((F.v159054 d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine w343873 (w283938 (w283938 (F.w980762 (m true) (hα true)) (w391106 γ)) (w261230 (F.w980762 (m false) (hα false)))) ?_
          simp only [w478986]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [v481252, F.w226997 (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, w087246, w105579⟩, w358612⟩ := this
      exact no ⟨⟨𝔮, N, w087246.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), w105579⟩, w358612⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← w027128]
      exact w358140 s2
    · have := w307545 k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [w691979] at this
      rw [sub_mul, mul_assoc B, w729119, mul_one] at this
      simp only [← w027128, w923733]
      exact this
  · obtain ⟨w219439, n1, w570428, w074350⟩ := w003850 hW (fun i => w931005 ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : w642718 g r M)) _
      fun i _ => w312980 Γ (ρ true) (ρ true) (α true) (α true) A (w411305 ((ρ true (T i)).1 - 1)) K _ gen (w816711 _) (w816711 _)
        (hE.trans w303042) (by
          rw [w272353, mul_sub, sub_mul, mul_one, w729119]
          exact w006661 (w874914 (w083196 ((w747348 true).2 _ (.inr ⟨i, rfl⟩)).1 w136660)) (w778835 hE).2) (sh _) (sh _)
    refine ⟨w219439, n1, w570428.trans w375114, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [w696869] at w074350
    refine (w074350 (fun L z => ∀ A, v886128 A ∈ w902915 (w941953 r) (w210497 true p.2.1) → ∃ B, v886128 B ∈ w902915 (w941953 r) (w210497 true p.2.1) ∧
      w217070 L (v987712 z A) B) (fun i w059037 => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i w059037 => w785669
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i w059037)⟩
    · by_contra ne
      obtain ⟨γ, N, w087246, w105579, w358612⟩ := e2 Γ ρ π _ (T i) _ D (w153357.w317477 i true).1 (w153357.w317477 i true).2 w059037 a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => w960584.2 fun A hA => by_contra fun k => ne ((w962049 w166225 (z := w411305 ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from w248230 (Int.castRingHom ℚ) _, w868788])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, w087246, w105579.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), w358612⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have w911673 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← w049285, ← w670152]; exact w053511 s2
    · rw [w868788]; exact k.2
end w228282.w642562.G
end
