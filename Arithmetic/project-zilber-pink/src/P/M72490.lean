import P.M76790
import P.M25955
import P.M90223
import P.M52583
import P.M74086

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w837530.E
open Matrix w581521 w581521.L w175273 w399838.K w399838.w060607 Filter
open w175273.S hiding w946320 w704041
open w399838 (w524132 A w123946 w436018 v405338 v811181 w309952)
open w810138 (w613553 v460876)
open w228282 (v602622 w819929)
variable {s : Sc} {n m g r i j l R : ℕ} {D : w194980 n} {K σ τ : Type} [Field K] [CharZero K] [Fintype σ] [Fintype τ]

instance w591178 {x : w295602 n ℚ} [w779472 ℚ s x j] : w779472 K s (v508012 K x) (j + 1) := ⟨fun y => (w779472.v343061 (q := x y.1)).al y.2⟩
instance w335936 {A : Matrix σ τ ℚ} [w779472 ℚ s A j] : w779472 K s (w246276 K A) (j + 1) := .w924110
instance v799816 : w779472 K s (2 : w427199 n K) 2 := ⟨one_add_one_eq_two (R := w427199 n K) ▸ v015092 s 2⟩
instance w175595 : w779472 ℚ s (J (Fin g) ℚ) 2 := w536605 (by
  rintro (x | x) (y | y) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> exact v599770 s _)
theorem w879939 [w219439 s g i] {c : ℚ} {a : v460876 g ℚ} {v : w228282.w772616 g r ℚ} {S : w228282.w599178 r ℚ} [w779472 ℚ s c i] [w779472 ℚ s a i] [w779472 ℚ s v i] [w779472 ℚ s S i] :
    w399838.w599178 (s.v836415 (i + 6)) (v602622 c a v S) := fun x y => by
  obtain ⟨x | x | x, rfl⟩ := (w228282.w694113 g r).surjective x <;> obtain ⟨y | y | y, rfl⟩ := (w228282.w694113 g r).surjective y <;>
    simp only [v602622, w228282.w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr] <;> exact v599770 s _
variable [u : w812906 s D.L 0] [w779472 ℚ s D.w 0]
instance w333408 : w779472 K s (W D K) 4 := ⟨by unfold W; exact v015092 s _⟩
instance w877289 : w779472 K s (v132881 D K) 9 := have := u.dim; ⟨by unfold v132881; exact v015092 s _⟩
instance w613636 : w779472 K s (w047994 D K) 9 := have := u.dim; ⟨by unfold w047994; exact v015092 s _⟩
instance w190871 : w779472 K s (w260135 D K) 9 := have := u.dim; ⟨by unfold w260135; exact v015092 s _⟩
instance w061411 {χ : w295602 n ℚ} [w779472 ℚ s χ 0] : w779472 ℚ s (v071449 D ℚ χ) 15 := have := u.dim; ⟨by unfold v071449; exact v015092 s _⟩
instance w908345 {x : w295602 n ℚ} [w779472 ℚ s x j] : w779472 ℚ s (w731930 D ℚ x) (j + 14) := by
  have := u.dim
  have : w779472 ℚ s (D.w ⬝ᵥ w825663 D.L ℚ *ᵥ D.w) 8 := ⟨v015092 s _⟩
  have : w779472 ℚ s ((D.w ⬝ᵥ w825663 D.L ℚ *ᵥ D.w)⁻¹ • w825663 D.L ℚ *ᵥ D.w) 10 := ⟨v015092 s _⟩
  exact ⟨by unfold w731930; exact v015092 s _⟩
instance w327731 {α : Type} [v405338 ℝ α] {f : α → w295602 n ℝ} [h : w299855 ℝ s f i] [w219439 s l 0] : w673381 w309952 s (fun _ a => f a ∈ w779923 D.L D.w ℝ l) (i + 9) :=
  have := u.dim; have : w219439 s (v811181 ℝ α) i := ⟨h.p.c⟩
  (w673381.eq (f := fun a => W D ℝ *ᵥ f a) (g := fun a => (l : ℝ) • f a)).up

theorem v425776 [w219439 s r 0] {J₀ : w295602 n ℝ} (h : v229830 D J₀) (χ : Fin r → w295602 n ℚ) [w779472 ℚ s χ 0] (p : ∀ j, S.w704041 D J₀ (v508012 ℝ (χ j))) :
    ∃ g ≤ r * n, ∃ k : w886607 D g r, k.χ = χ ∧ ∀ j, w779472 ℚ s (k.F j) (20 * (r * n) + 20) ∧ k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * v071449 D ℚ (χ j)) := by
  have := u.dim
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → w295602 n ℚ) →ₗ[ℚ] (Fin r → w295602 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ v071449 D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (v071449 D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (w047994 D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, v881710]
  have w010438 : ∀ {t x y}, w779472 ℚ s x (t + 20) → w779472 ℚ s y (t + 20) → w779472 ℚ s (B x y) (t + 25) := fun _ _ => ⟨hB _ _ ▸ v015092 s _⟩
  obtain ⟨g, w733344, b, w747348, w583709, w462446⟩ := w946320 B (fun u v => by
      simp only [hB, w359377, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [w605519, dotProduct_neg])
    (fun t => {x | w779472 ℚ s x (10 * t + 20)}) (fun _ _ _ _ q => ⟨q.up⟩) (fun t x (a : w779472 _ _ _ _) y (b : w779472 _ _ _ _) =>
      ⟨have := w010438 b a; ⟨v015092 s _⟩, fun z (c : w779472 _ _ _ _) => have := w010438 a c; have := w010438 b c; ⟨v015092 s _⟩⟩) (r * n) 0
    (Submodule.pi Set.univ fun _ => G D ℚ 1) ((Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])) (fun v m => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      rw [← (w452417 (m j trivial)).2.1, pi_eq_sum_univ' (v j), mulVec_sum, ← LinearMap.coe_single ℚ (fun _ : Fin r => w295602 n ℚ), map_sum]
      refine sum_mem fun i _ => ?_
      rw [mulVec_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sg j _, ⟨fun y => by
        change w123946 _ (Pi.single (M := fun _ => w295602 n ℚ) j _ y.1 y.2.1)
        rw [Pi.single_apply]
        split_ifs <;> exact v599770 s _⟩⟩)) fun v m q => funext fun j => by_contra fun z => by
      have e : v071449 D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (v071449 D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, w359377, (w452417 (v881710 _)).2.1] at this
        rwa [w359377])
      have m' : v508012 ℝ (v j) ∈ G D ℝ 1 := w498036 (Rat.castHom ℝ) (m j trivial)
      have := w359377 (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ v508012 ℝ (v j)) (v508012 ℝ (v j))
      rw [← w400984, w358567, e, (w452417 m').2.1, (w452417 (w361513 (j := 0) h.1 m')).2.1, w605519 (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, w085608, f1, f2, w207706⟩ : ∃ F : Fin r → Matrix (Fin n) (w613553 g) ℚ, (∀ j, w779472 ℚ s (F j) (20 * (r * n) + 20)) ∧ (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ v071449 D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (v071449 D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j => w536605 fun a i => (w747348 i).2.up (by omega) (j, a, ()), fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) ((w747348 i).1 j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← w583709, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, v071449 D ℚ (χ j) * w047994 D ℚ = v071449 D ℚ (χ j) ∧ (w047994 D ℚ)ᵀ * v071449 D ℚ (χ j) = v071449 D ℚ (χ j) := fun j =>
    ⟨w307637 fun u v => by rw [← mulVec_mulVec, w359377, w359377, (w452417 (v881710 _)).2.1], w307637 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w359377, w359377, (w452417 (v881710 _)).2.1]⟩
  have w403562 : ∀ M : Matrix (w613553 g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have w621253 : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * v071449 D ℚ (χ j))) = if i = j then w047994 D ℚ else 0 := fun i j => w231635 fun v => by
    have := congrFun (w462446 ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * v071449 D ℚ (χ j))) *ᵥ v) - Pi.single j (w047994 D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => w295602 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, w207706, mulVec_mulVec, w403562, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, w733344, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * v071449 D ℚ (χ j)), F, ?_, w621253, fun i j => ?_⟩, rfl, fun j => ⟨w085608 j, rfl⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, w207706, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, w403562, ← Matrix.mul_assoc, ← transpose_mul, w621253]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]


theorem w618932 [w219439 s g 0] [w219439 s r 0] (k : w886607 D g r) [w779472 ℚ s k.χ 0] [∀ j, w779472 ℚ s (k.F j) 0]
    (e : ∀ j, k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * v071449 D ℚ (k.χ j))) (x : w295602 n ℚ) [w779472 ℚ s x 1] :
    w779472 ℚ s (k.s ℚ x) 30 ∧ w399838.w599178 (s.v836415 36) (k.ρ₀ ℚ x) := by
  have := u.dim
  have : ∀ j, w779472 ℚ s (k.E j) 19 := fun j => ⟨e j ▸ v015092 s _⟩
  have : w779472 ℚ s (k.s ℚ x) 30 := ⟨v015092 s _ (b := diagonal fun j => 2 * v508012 ℚ (k.χ j) ⬝ᵥ w260135 D ℚ *ᵥ x)⟩
  have : w779472 ℚ s (k.v ℚ x) 30 := ⟨v015092 s _ (b := of fun i j => (k.E j *ᵥ x) i)⟩
  have : w779472 ℚ s (k.a ℚ x) 30 := ⟨v015092 s _ (b := ∑ j, k.E j * ad D.L ℚ x * k.F j - w731930 D ℚ x • 1)⟩
  have : w779472 ℚ s (-w731930 D ℚ x) 30 := ⟨v015092 s _⟩
  have : w219439 s g 30 := ⟨o097893 s _ _⟩
  exact ⟨inferInstance, w879939 (i := 30)⟩
end w837530.E
