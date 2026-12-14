import P.M40031
import P.M49136
import P.M17883
import P.M39530
import P.M79402

set_option autoImplicit false
noncomputable section
namespace w228282.w753698
open Matrix Complex w810138 w228282.LT.w605654
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

section
variable {R : Type} [CommRing R]
theorem w231635 {M N : v460876 ((g₁ + g) + (r₁ + r)) R}
    (h : ∀ u v, M (w950498 g₁ r₁ g r u) (w950498 g₁ r₁ g r v) = N (w950498 g₁ r₁ g r u) (w950498 g₁ r₁ g r v)) : M = N := by
  ext x y
  obtain ⟨u, rfl⟩ := (w950498 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (w950498 g₁ r₁ g r).surjective y
  exact h u v
variable (A A' : v460876 (g₁ + r₁) R) (B B' : v460876 (g + r) R)
theorem w682522 : w496204 A B + w496204 A' B' = w496204 (A + A') (B + B') := w231635 fun u v => by
  simp only [Matrix.add_apply, w580255]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem w097241 : w496204 A B - w496204 A' B' = w496204 (A - A') (B - B') := w231635 fun u v => by
  simp only [Matrix.sub_apply, w580255]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem w410701 (c : R) : c • w496204 A B = w496204 (c • A) (c • B) := w231635 fun u v => by
  simp only [Matrix.smul_apply, w580255]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem w649876 : w496204 (0 : v460876 (g₁ + r₁) R) (0 : v460876 (g + r) R) = 0 := by
  rw [w780822, fromBlocks_zero]; rfl
theorem w544837 : w496204 (1 : v460876 (g₁ + r₁) R) (1 : v460876 (g + r) R) = 1 := by
  rw [w780822, fromBlocks_one, reindex_apply, submatrix_one_equiv]
variable {A A' B B'}
theorem w592851 (h : w496204 A B = w496204 A' B') : A = A' ∧ B = B' :=
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  ⟨this.1, this.2.2.2⟩
theorem w177391 : w238469 (w496204 A B) ↔ w238469 A ∧ w238469 B := by
  have w513829 : (J (Fin ((g₁ + g) + (r₁ + r))) R) = w496204 (J (Fin (g₁ + r₁)) R) (J (Fin (g + r)) R) := w231635 fun u v => by
    rw [w580255]
    rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
      simp [w011139, w781089, w202190, w180451, Matrix.J, one_apply, (w573246 g₁ r₁ g r).injective.eq_iff]
  rw [w238469, w513829, w603542, w600590, w600590, w682522, ← w649876]
  exact ⟨w592851, fun h => congrArg₂ w496204 h.1 h.2⟩
theorem w329511 (B : v460876 (g + r) R) (c : R) (j : Fin r) : B *ᵥ low R g j = c • low R g j ↔
    ∀ y, B y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then c else 0 := by
  simp [funext_iff, mulVec, dotProduct, low, Pi.single_apply]
theorem w015647 (c : R) : (∀ j, w496204 A B *ᵥ low R (g₁ + g) j = c • low R (g₁ + g) j) ↔
    (∀ j, A *ᵥ low R g₁ j = c • low R g₁ j) ∧ ∀ j, B *ᵥ low R g j = c • low R g j := by
  simp only [w329511]
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [← w713734, ← w011139, (w950498 g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, w580255]
  · rw [← w489493, ← w202190, (w950498 g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, w580255]
end

theorem w101330 {𝔩 : Lie G} {X : v460876 G ℂ} : X ∈ v015092 𝔩 ↔ ∀ f : ℂ →ₗ[ℚ] ℚ, X.map f ∈ 𝔩 :=
  w129794.w094216 (U := 𝔩.toSubmodule)
theorem w320275 (A : v460876 (g₁ + r₁) ℚ) (B : v460876 (g + r) ℚ) : toC (w496204 A B) = w496204 (toC A) (toC B) :=
  w360105 _ Rat.cast_zero A B

def ev (T : w300491 G) : v460876 G ℂ →ₗ[ℂ] w300491 G where
  toFun M := w805591 T * M * w073643 T
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem w333653 (𝔩 : Lie G) (T : w300491 G) : w481299 𝔩 T = (v015092 𝔩).map (ev T) := by
  rw [w481299, v015092, Submodule.map_span, ← Set.image_comp]; rfl
theorem w362701 (T : w300491 G) (M : v460876 G ℂ) :
    ev T M = M.toBlocks₁₁ * T + M.toBlocks₁₂ + -T * (M.toBlocks₂₁ * T + M.toBlocks₂₂) := by
  show w805591 T * M * w073643 T = _
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [Matrix.mul_assoc, w073643, w805591, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.one_mul]
theorem w782331 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) (B : v460876 (g + r) ℂ) :
    ev (w228578 s T) (w496204 0 B) = w228578 0 (ev T B) := by
  have h : -w228578 s T = w228578 (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [w544487, add_neg_cancel, add_neg_cancel, w286410, fromBlocks_zero]; rfl)
  conv_rhs => rw [← (ev s).map_zero]
  simp only [w362701, h, w034272, w522822, w544487]

theorem proj {T : w300491 G} {K : v460876 G ℂ} (h1 : K * w073643 T = I • w073643 T) (h2 : w805591 T * K = -I • w805591 T) (Z : v460876 G ℂ) :
    ev T ((1 + I • K) * Z * (1 - I • K)) = (4 : ℂ) • ev T Z ∧ (ev T Z = 0 → (1 + I • K) * Z * (1 - I • K) = 0) := by
  constructor
  · have a1 : w805591 T * (1 + I • K) = (2 : ℂ) • w805591 T := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, two_smul]
    have a2 : (1 - I • K) * w073643 T = (2 : ℂ) • w073643 T := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    show w805591 T * ((1 + I • K) * Z * (1 - I • K)) * w073643 T = (4 : ℂ) • (w805591 T * Z * w073643 T)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a1, Matrix.mul_assoc, a2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    norm_num
  · intro (h : w805591 T * Z * w073643 T = 0)
    have a1 : (1 + I • K) * w073643 T = 0 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
    have a2 : w805591 T * (1 - I • K) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self]
    generalize 1 + I • K = M at a1
    generalize 1 - I • K = N at a2
    have w747348 : M = M.toCols₁ * w805591 T := by
      rw [← fromCols_toCols M, w073643, fromCols_mul_fromRows, Matrix.mul_one] at a1
      rw [w805591, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right a1, fromCols_toCols]
    have w583709 : N = w073643 T * N.toRows₂ := by
      rw [← fromRows_toRows N, w805591, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at a2
      rw [w073643, fromRows_mul, Matrix.one_mul, ← a2, fromRows_toRows]
    rw [w747348, w583709, ← Matrix.mul_assoc, Matrix.mul_assoc M.toCols₁, Matrix.mul_assoc M.toCols₁, h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem w865689 (h4 : w781981) (𝔥 : Lie ((g₁ + g) + (r₁ + r))) (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) (h : w668408 𝔥 (w228578 s T)) :
    ∃ 𝔨, w496948 𝔨 T ∧ v460018 𝔨 T = {T' | w668408 𝔥 (w228578 s T')} ∧ ∀ Δ, Δ ∈ w481299 𝔨 T ↔ w228578 0 Δ ∈ w481299 𝔥 (w228578 s T) := by
  let 𝔨 : Lie (g + r) :=
    { carrier := {B | w496204 (0 : v460876 (g₁ + r₁) ℚ) B ∈ 𝔥}
      zero_mem' := show w496204 0 0 ∈ 𝔥 by rw [w649876]; exact zero_mem 𝔥
      add_mem' := fun {A B} hA hB => by
        have := 𝔥.add_mem hA hB
        rwa [w682522, add_zero] at this
      smul_mem' := fun c A hA => by
        have := 𝔥.smul_mem c hA
        rwa [w410701, smul_zero] at this
      lie_mem' := fun {A B} hA hB => by
        have := 𝔥.lie_mem hA hB
        rwa [Ring.lie_def, w600590, w600590, w097241, sub_self] at this }
  have hk : ∀ B, B ∈ v015092 𝔨 ↔ w496204 0 B ∈ v015092 𝔥 := fun B => by
    rw [w101330, w101330]
    refine forall_congr' fun f => ?_
    rw [w360105 _ f.map_zero, Matrix.map_zero _ f.map_zero]; rfl
  obtain ⟨hs, hT⟩ := (w505129 s T).1 h.1
  have hg := w787954 h4 s T h.1
  have w059037 : ∀ Z ∈ v015092 𝔥, w779923 (w228578 s T) * Z - Z * w779923 (w228578 s T) ∈ v015092 𝔥 := fun Z w512847 => by
    have := w240050.w267521 𝔥 _ h.2.2 Z w512847
    rwa [w240050.v620455] at this
  refine ⟨𝔨, ⟨hT, fun B hB => ?_, fun B hB => (hk _).2 ?_⟩, Set.ext fun T' => ?_, fun Δ => ?_⟩
  · obtain ⟨a1, c, a2⟩ := h.2.1 _ hB
    exact ⟨(w177391.1 a1).2, c, ((w015647 c).1 a2).2⟩
  · have := w059037 _ ((hk (toC B)).1 (Submodule.subset_span ⟨B, hB, rfl⟩))
    rwa [hg, w600590, w600590, w097241, mul_zero, zero_mul, sub_self] at this
  · have e : w228578 s T' ∈ w982834 _ _ → (w779923 T' - w779923 T ∈ v015092 𝔨 ↔ w779923 (w228578 s T') ∈ v015092 𝔥) := fun h' => by
      rw [hk, ← sub_self (w779923 s), ← w097241, ← hg, ← w787954 h4 s T' h', (v015092 𝔥).sub_mem_iff_left h.2.2]
    exact ⟨fun h' => have := (w505129 s T').2 ⟨hs, h'.1⟩; ⟨this, h.2.1, (e this).1 h'.2⟩,
      fun h' => ⟨((w505129 s T').1 h'.1).2, (e h'.1).2 h'.2.2⟩⟩
  · rw [w333653, w333653]
    refine ⟨?_, fun ⟨Z, w512847, e⟩ => ?_⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, (hk B).1 hB, w782331 s T B⟩
    obtain ⟨B, rfl⟩ : ∃ B, ev T B = Δ := ⟨fromBlocks 0 Δ 0 0, by simp [w362701]⟩
    obtain ⟨a1, a2, a3⟩ := w240050.w494303 h4 h.1
    obtain ⟨w747348, w583709, -⟩ := w240050.w494303 h4 hT
    have c1 := (proj a1 a2 (Z - w496204 0 B)).2 (by rw [map_sub, e, w782331, sub_self])
    have c2 : (1 + I • w779923 (w228578 s T)) * Z * (1 - I • w779923 (w228578 s T)) ∈ v015092 𝔥 := by
      have := sub_mem ((v015092 𝔥).smul_mem I (w059037 Z w512847)) ((v015092 𝔥).smul_mem (2 : ℂ)⁻¹ (w059037 _ (w059037 Z w512847)))
      generalize w779923 (w228578 s T) = K at a3 this
      have w560602 : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
      convert this using 1
      simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        I_mul_I, mul_assoc, a3, w560602, mul_neg]
      module
    rw [mul_sub _ Z, sub_mul, sub_eq_zero] at c1
    rw [c1, hg, ← w544837, w410701, w682522, w097241, w600590, w600590, mul_zero, zero_mul, ← hk] at c2
    refine ⟨_, (v015092 𝔨).smul_mem (4 : ℂ)⁻¹ c2, ?_⟩
    rw [map_smul, (proj w747348 w583709 B).1, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]

theorem w683382 (h4 : w781981) {X : w300491 ((g₁ + g) + (r₁ + r))} (hX : X ∈ w982834 (g₁ + g) (r₁ + r)) {Y : v460876 (g₁ + r₁) ℂ}
    {Y' : v460876 (g + r) ℂ} (h : w779923 X = w496204 Y Y') : ∃ s T, X = w228578 s T := by
  obtain ⟨Z, w512847⟩ := w939296.T.w392229 (h4 _ _ X hX).1 (h4 _ _ X hX).1 (a := w496204 (fromBlocks 1 0 0 1) (fromBlocks 0 0 0 0))
    (by rw [h, w600590, w600590]; simp)
  have h0 : w228578 (0 : w300491 (g₁ + r₁)) (0 : w300491 (g + r)) = 0 := by rw [w286410, fromBlocks_zero]; rfl
  rw [← fromBlocks_toBlocks (w496204 _ _), w073643, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at w512847
  simp only [w034272, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, h0,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at w512847
  obtain ⟨h1, rfl⟩ := w512847
  obtain ⟨W, rfl⟩ := (reindex (w573246 g₁ r₁ g r) (w573246 g₁ r₁ g r)).surjective X
  rw [w286410, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, ← reindex_apply,
    ← reindex_apply] at h1
  have h2 := (reindex (w573246 g₁ r₁ g r) (w573246 g₁ r₁ g r)).injective h1
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h2
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero] at h2
  refine ⟨W.toBlocks₁₁, W.toBlocks₂₂, congrArg _ ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks W, h2.2.1, ← h2.2.2.1]

theorem w368277 (h4 : w781981) (𝔮 𝔟 w271382 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, w155687 A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : w271382 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)), ∀ X, w668408 𝔥 X ↔ ∃ T T', X = w228578 T T' ∧ w668408 𝔮 T ∧ w668408 w271382 T' ∧ T' ∈ v460018 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ w271382, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = w496204 A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, w649876.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, w560602, rfl⟩ ⟨B, w747348, B', w583709, w462446, w810668, rfl⟩
        exact ⟨_, add_mem a1 w747348, _, add_mem a2 w583709, add_sub_add_comm A' B' A B ▸ add_mem a3 w462446,
          fun j => by rw [add_mulVec, add_mulVec, w560602, w810668], w682522 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, w560602, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, w271382.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, w560602], w410701 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, w560602, rfl⟩ ⟨B, w747348, B', w583709, w462446, w810668, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 w747348, _, w271382.lie_mem a2 w583709, ?_,
          fun j => (z _ (hq a2) _ (hq w583709) j).trans (z _ a1 _ w747348 j).symm, by
            rw [Ring.lie_def, w600590, w600590, w097241]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ w462446) ((𝔟.mem_normalizer_iff _).1 (hn (hq w583709)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, w560602⟩ : ∃ Y ∈ v015092 𝔮, ∃ Y' ∈ v015092 w271382, Y' - Y ∈ v015092 𝔟 ∧ w779923 X = w496204 Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ v015092 𝔮, ∃ Y' ∈ v015092 w271382, Y' - Y ∈ v015092 𝔟 ∧ M = w496204 Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, w649876.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, w320275 A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, w747348, B', w583709, w462446, rfl⟩
        exact ⟨_, add_mem a1 w747348, _, add_mem a2 w583709, add_sub_add_comm A' B' A B ▸ add_mem a3 w462446, w682522 ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (v015092 𝔮).smul_mem c a1, _, (v015092 w271382).smul_mem c a2, smul_sub c A' A ▸ (v015092 𝔟).smul_mem c a3, w410701 ..⟩
    obtain ⟨T, T', rfl⟩ := w683382 h4 h.1 w560602
    obtain ⟨rfl, rfl⟩ := w592851 ((w787954 h4 T T' h.1).symm.trans w560602)
    obtain ⟨w747348, w583709⟩ := (w505129 T T').1 h.1
    exact ⟨T, T', rfl, ⟨w747348, hP, a1⟩, ⟨w583709, fun A hA => hP A (hq hA), a2⟩, w583709, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (w505129 T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, w101330.2 fun f => ⟨_, w101330.1 a1.2.2 f, _, w101330.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (w779923 T') (w779923 T) ▸ w101330.1 a3.2 f, fun j => ?_, by
        rw [w787954 h4 T T' hm, w360105 _ f.map_zero]⟩⟩
    · rintro _ ⟨A, w747348, A', w583709, -, w810668, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A w747348
      exact ⟨w177391.2 ⟨c1, (hP A' (hq w583709)).1⟩, c, (w015647 c).2 ⟨c2, fun j => (w810668 j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ w982834 g r, (w779923 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (w329511 _ _ j).2 fun y => by
          rw [Matrix.map_apply, (w329511 _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem w253635 (hL2 : w810138.v972529) (h2 : w867821) (h3 : w907858) (h4 : w781981) : w363719 := fun _ _ _ _ =>
  ⟨fun s T => ⟨w505129 s T, fun c => w021868 c s T, w787954 h4 s T⟩, w895781 hL2 h2 h3, w865689 h4,
    fun 𝔮 𝔟 w271382 hP _ => w368277 h4 𝔮 𝔟 w271382 hP⟩

end w228282.w753698
