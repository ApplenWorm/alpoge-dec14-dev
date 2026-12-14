import P.M92134
import P.M32708
import P.M15673
import P.M93542

set_option autoImplicit false
noncomputable section
namespace w175273.T
open Matrix Complex w581521 w581521.L w581521.w234091 w581521.w234091.w544874 w228282.LT.w605654 w892357
open w810138 (v460876 w300491)
open w228282 (w228578 w982834 v482476 w821985 v394629)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : w228282.Sub r}

def w780697 (𝔲 : w228282.Sub r) : w228282.Sub (r + r) := (𝔲.prod 𝔲).map (w601501 ℚ finSumFinEquiv).toLinearMap
theorem w139071 (w419095 : ∀ S ∈ 𝔲, S.IsSymm) : ∀ S ∈ w780697 𝔲, S.IsSymm := by
  rintro _ ⟨S, ⟨u, v⟩, rfl⟩
  exact (IsSymm.fromBlocks (w419095 _ u) transpose_zero (w419095 _ v)).submatrix _
theorem w829774 {S : w300491 (r + r)} : S ∈ w821985 ℂ (w780697 𝔲) ↔ ∃ P ∈ w821985 ℂ 𝔲, ∃ Q ∈ w821985 ℂ 𝔲, S = w601501 ℂ finSumFinEquiv (P, Q) := ⟨fun h => by
  obtain ⟨P, u, rfl⟩ := (Submodule.span_le (p := ((w821985 ℂ 𝔲).prod (w821985 ℂ 𝔲)).map (w601501 ℂ finSumFinEquiv).toLinearMap)).2 (by
    rintro _ ⟨_, ⟨S, ⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨(_, _), ⟨Submodule.subset_span ⟨_, u, rfl⟩, Submodule.subset_span ⟨_, v, rfl⟩⟩, (w448506 S _ Rat.cast_zero).symm⟩) h
  exact ⟨_, u.1, _, u.2, rfl⟩, by
  rintro ⟨P, u, Q, v, rfl⟩
  exact w228282.w129794.w094216.2 fun f => ⟨(_, _), ⟨w228282.w129794.w094216.1 u f, w228282.w129794.w094216.1 v f⟩, (w448506 (P, Q) _ f.map_zero).symm⟩⟩
theorem w070269 (P Q : w300491 r) : v394629 (g + g) (w601501 ℂ finSumFinEquiv (P, Q)) = w228578 (v394629 g P) (v394629 g Q) := by
  ext a b
  obtain ⟨a, rfl⟩ := (w228282.w573246 g r g r).surjective a
  obtain ⟨b, rfl⟩ := (w228282.w573246 g r g r).surjective b
  rw [w228578, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, w350908, w713734, w983547, w489493, v394629, w968964, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]
section
variable (l : w228282.w326116) (w419095 : ∀ S ∈ 𝔲, S.IsSymm) {T T' : w300491 (g + r)} (h : T ∈ w982834 g r)
include l w419095 h
theorem w584336 (h' : T' ∈ w982834 g r) {Y} : Y ∈ w228282.v460018 (v482476 (g + g) (w780697 𝔲)) (w228578 T T') ↔
    ∃ Z ∈ w228282.v460018 (v482476 g 𝔲) T, ∃ Z' ∈ w228282.v460018 (v482476 g 𝔲) T', Y = w228578 Z Z' := by
  rw [w228282.C.w251867 l (w139071 w419095) ((w505129 _ _).2 ⟨h, h'⟩), w228282.C.w251867 l w419095 h, w228282.C.w251867 l w419095 h']
  constructor
  · rintro ⟨S, s, rfl⟩
    obtain ⟨P, u, Q, v, rfl⟩ := w829774.1 s
    exact ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, by rw [w070269, w544487]⟩
  · rintro ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, rfl⟩
    exact ⟨_, w829774.2 ⟨P, u, Q, v, rfl⟩, by rw [w070269, w544487]⟩
theorem w018338 {𝔨 : w810138.Lie (g + r)} (s : w228282.v460018 (v482476 g 𝔲) T ⊆ w228282.v460018 𝔨 T) : v482476 g 𝔲 ≤ 𝔨 := fun A a => by
  obtain ⟨S, u, rfl⟩ := ((l.w057649 g r).2.2.1 𝔲 A).1 a
  obtain ⟨m, w⟩ := s ((w228282.C.w251867 l w419095 h).ge ⟨_, Submodule.subset_span ⟨S, u, rfl⟩, rfl⟩)
  obtain ⟨-, b, -, c⟩ := (l.w176739 g r).1 T h
  obtain ⟨-, c1, c2, w915672, -⟩ := (l.w176739 g r).2.1 (w228282.v918804 T) h.2 (w228282.w340883 T) _ (b.add ((w419095 S u).map (Rat.cast : ℚ → ℂ)))
  rw [← c] at c1 c2 w915672
  have e : w228282.w779923 (T + v394629 g (S.map Rat.cast)) = w228282.w779923 T + (2 * I) • w228282.toC (w228282.v602622 0 0 0 S) := by
    rw [(l.w751528 g r _ m).2.2.1, (l.w751528 g r _ h).2.2.1, c1, c2, w915672, show w228282.toC _ = _ from w228282.w240050.w728194 (Rat.castHom ℂ) _ _ _ _,
      ((l.w057649 g r).1 ℂ _ _ _ _ _ _ _ _ _).1, map_zero, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), mul_zero, smul_zero,
      smul_zero, add_zero, add_zero, add_zero, smul_add, add_sub_right_comm]
    rfl
  rw [e, add_sub_cancel_left, Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)] at w
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  convert w228282.w753698.w101330.1 w f using 1
  exact Matrix.ext fun i j => (LinearMap.congr_fun hf _).symm
end

variable {B : w892357 g} {B₂ : w892357 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
abbrev w403562 (p z : B.P r) : B₂.P (r + r) := (w228578 p.1 z.1, v780494 e p.2 z.2)
variable {e} (a : w481439) (y : w281848) (w855738 : w028215 e) {p z : B.P r} {l : B₂.L (r + r)}
include w855738
theorem w645524 : w403562 e p z ∈ B₂.X (r + r) ↔ p ∈ B.X r ∧ z ∈ B.X r := (and_congr (w505129 _ _) (w855738.2.1 _ _)).trans and_and_and_comm
theorem w442121 (h : w668408 l (w403562 e p z)) : p ∈ B.X r ∧ z ∈ B.X r := (w645524 w855738).1 ⟨h.1.1, (w105584 B₂ h.1.1).1 h.2.1⟩
include a
theorem w352388 {E₂ : w063846} {e₂} (p₂ : w028215 (E := E₂) e₂) (s : B₂.E.Sub l.2) : ∃ G, ∀ p z, w668408 l (w403562 e p z) ↔ v033979 B B e₂ l.1 G p z := by
  obtain ⟨b, -, m⟩ := w236753.w326895 B.w979631
  obtain ⟨b₂, -, m₂⟩ := w236753.w326895 B₂.w979631
  obtain ⟨Λ, h⟩ := w688832 w855738 p₂ m m m₂
  refine ⟨l.2.comap (Λ.map Int.cast).mulVecLin, fun p z => and_congr_right fun u => ?_⟩
  obtain ⟨m1, w066881⟩ := (w505129 _ _).1 u.1
  refine and_congr ((w105584 B₂ u.1).trans ((w855738.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (w105584 B m1) (w105584 B w066881))).symm))
    (and_congr (iff_of_true s fun v c w d => Submodule.mem_comap.2 (by rw [mulVecLin_apply, h.w059037]; exact s _ c _ d)) ?_)
  rw [h.v687841 a.l m1 w066881, ← w439373]
  exact w034229.symm
theorem w482160 (lv : F.w249175) (m : p ∈ B.X r) {γ} (u : w228282.w419489 γ) {δ} (v : δ ∈ B.D.w499190 3) :
    ∃ γ', w228282.w419489 γ' ∧ ∃ δ' ∈ B₂.D.w499190 3, ∀ w ∈ B.X r, w403562 e p (v481252 γ δ w) = v481252 γ' δ' (w403562 e p w) := by
  obtain ⟨γ', i, -, j⟩ := (a.l.w055765 g r g r).2.1 1 γ (fun _ => one_mulVec _) u
  refine ⟨γ', i, _, (w005403 w855738 lv dvd_rfl _).2 ⟨1, one_mem _, δ, v, rfl⟩, fun w k => Prod.ext ?_ ?_⟩
  · exact ((j _ m.1 _ k.1).trans (congrArg (w228578 · _) (w228282.v834731 _))).symm
  · exact ((w055416 1 δ p.2 w.2).trans (congrArg (w426023 e · (v089970 δ w.2)) (v286093.v834731 p.2))).symm
variable (w419095 : ∀ S ∈ 𝔲, S.IsSymm)
include y w419095
omit w855738 y in
theorem w391356 {𝔥} (u : v482476 (g + g) (w780697 𝔲) ≤ 𝔥) (T T' : w300491 (g + r)) (h : w228282.w668408 𝔥 (w228578 T T')) :
    ∀ Z ∈ w228282.v460018 (v482476 g 𝔲) T, ∀ Z' ∈ w228282.v460018 (v482476 g 𝔲) T', w228282.w668408 𝔥 (w228578 Z Z') := fun Z c Z' d => h.w784722.1 (w228282.w208748 u _
  ((w584336 a.l w419095 ((w505129 _ _).1 h.1).1 ((w505129 _ _).1 h.1).2).2 ⟨Z, c, Z', d, rfl⟩))
theorem v892529 (h : w668408 l (w403562 e p z)) (u : v482476 (g + g) (w780697 𝔲) ≤ l.1) : ∃ k, w496948 k z ∧ v482476 g 𝔲 ≤ k.1 ∧ v460018 k z = {w | w668408 l (w403562 e p w)} := by
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  obtain ⟨G, q⟩ := w352388 a w855738 p₂ h.2.2.1
  obtain ⟨𝔨, w456038, w475049, -⟩ := (a.l.w055765 g r g r).2.2.1 _ _ _ h.1
  obtain ⟨t1, t2, w823203⟩ := ((q p z).1 h).2
  obtain ⟨m1, w066881⟩ := (p₂.2.1 _ _).1 t1
  have c : ∀ w, w ∈ w398963 (G.comap (w900012 ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)) ↔ w426023 e₂ 0 w ∈ w398963 G := fun w =>
    w990276.trans (Iff.trans (forall_congr' fun φ => by
      rw [show φ ∘ w426023 e₂ 0 w = w426023 e₂ 0 (φ ∘ w) from (w626122 0 w φ).trans (congrArg (w426023 e₂ · _) (funext fun _ => φ.map_zero))]; rfl) w990276.symm)
  refine ⟨(𝔨, G.comap (w900012 ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)), ⟨w456038, w066881, fun v i w j => ?_, fun w j => (c _).2 ?_⟩,
    w018338 a.l w419095 w456038.1 fun T t => w475049.ge (w391356 a w419095 u _ _ h.1 _ (w228282.w529582 _ (w442121 w855738 h).1.1) T t), Set.ext fun w => Iff.trans
      (and_congr (w475049 ▸ Iff.rfl) (and_congr ((p₂.2.1 _ _).trans (and_iff_right m1)).symm (((c _).trans ?_).trans (and_iff_right t2).symm)))
      (q p w).symm⟩
  · have := t2 (w426023 e₂ 0 v) i (w426023 e₂ 0 w) j
    rwa [w936440 p₂, mulVec_zero] at this
  · have : ad E₂.L ℝ (w426023 e₂ _ _) *ᵥ w426023 e₂ 0 _ ∈ w398963 G := w383338 t2 (w426023 e₂ _ _) w823203 _ ((c _).1 (w663332 j))
    rwa [w936440 p₂, mulVec_zero] at this
  · rw [show w426023 e₂ 0 (B.v687841 w - B.v687841 z) = w426023 e₂ (B.v687841 p) (B.v687841 w) - w426023 e₂ (B.v687841 p) (B.v687841 z) by rw [w155990, sub_self]]
    exact (w398963 G).sub_mem_iff_left w823203
theorem w859119 (w731930 : w616915) {S} : w879484 M 𝔲 p S ↔ ∃ l z, w668408 l (w403562 e p z) ∧ v482476 (g + g) (w780697 𝔲) ≤ l.1 ∧ S = w059429 M {w | w668408 l (w403562 e p w)} := by
  constructor
  · rintro ⟨E₂, e₂, 𝔥, G, p₂, n, s, rfl⟩
    obtain ⟨_, _, -, _, -, z, t, -⟩ := n
    obtain ⟨-, _, w731930⟩ := w731930 g r B B B₂ e E₂ e₂ w855738 p₂
    obtain ⟨U, -, w731930⟩ := w731930 G
    refine ⟨(𝔥, U), z, (w731930 _ _ _).2 t, w018338 a.l (w139071 w419095) t.1.1 fun Y c => ?_, congrArg _ (Set.ext fun w => (w731930 _ _ _).symm)⟩
    obtain ⟨Z, b, Z', d, rfl⟩ := (w584336 a.l w419095 ((w505129 _ _).1 t.1.1).1 ((w505129 _ _).1 t.1.1).2).1 c
    exact t.1.w784722.2 (s _ _ t.1 Z b Z' d)
  · rintro ⟨l, z, h, u, rfl⟩
    obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
    obtain ⟨G, q⟩ := w352388 a w855738 p₂ h.2.2.1
    exact ⟨E₂, e₂, l.1, G, p₂, ⟨z, w884074 h⟩, w391356 a w419095 u, congrArg _ (Set.ext (q p))⟩
end w175273.T
