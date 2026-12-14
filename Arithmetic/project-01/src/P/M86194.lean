import P.M20993
import P.M52370

set_option autoImplicit false
noncomputable section
open Complex Polynomial
open w341306 w341306.w776185

namespace w675311.w776185
namespace w971503

def w697814 (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S :=
  AlgHom.mk' ContinuousLinearMap.toLinearMapRingHom fun _ _ => rfl

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem w784465 (n : ℕ) (T : S →L[ℂ] S) : v458770 n (v676901 T) = v676901 (v458770 n T) := by
  show v458770 n (w697814 S T) = w697814 S (v458770 n T)
  simp only [v458770, v780494, map_sum, map_smul, aeval_algHom_apply]
theorem w012871 {n : ℕ} {T : S →L[ℂ] S} (h : w409929 n T) : w409929 n (v676901 T) :=
  (aeval_algHom_apply (w697814 S) T _).trans ((congrArg (w697814 S) h).trans (map_zero _))
theorem w014658 {T X : S →L[ℂ] S} {c : ℂ} (h : w654877 T X c) : w654877 (v676901 T) (v676901 X) c := by
  have a : w697814 S (T * X - X * T) = w697814 S (c • X) := congrArg (w697814 S) h
  rw [map_sub, map_mul, map_mul, map_smul] at a
  exact a
theorem w439255 {L Λ h : S →L[ℂ] S} (s : w880977 L Λ h) : w880977 (v676901 L) (v676901 Λ) (v676901 h) := by
  have a := congrArg (w697814 S) s.w921594
  rw [map_sub, map_mul, map_mul] at a
  exact ⟨a, w014658 s.hL, w014658 s.hΛ, s.nil.map (w697814 S)⟩
theorem w894750 (P : w189363 S) : v676901 P.T = v676901 P.N + I • (v676901 P.L - v676901 P.Λ) := by
  show w697814 S (P.N + I • (P.L - P.Λ)) = w697814 S P.N + I • (w697814 S P.L - w697814 S P.Λ)
  rw [map_add, map_smul, map_sub]
theorem w301728 {x x' y y' : S →L[ℂ] S} (a : v393366 (v676901 x) (v676901 x')) (b : v393366 (v676901 y) (v676901 y')) :
    v393366 (v676901 (x + y)) (v676901 (x' + y')) := fun u v => w085152 a b u v
theorem w064262 {x x' y y' : S →L[ℂ] S} (a : v393366 (v676901 x) (v676901 x')) (b : v393366 (v676901 y) (v676901 y')) :
    v393366 (v676901 (x * y)) (v676901 (y' * x')) := fun u v => w487337 a b u v

end w971503

open w971503 in
theorem w515605 : w580170 → w805717 → w085210 := by
  intro A1 A2 S _ _ P h
  have w098071 : P.N ∈ P.v784864 := Algebra.subset_adjoin (by simp)
  have w250711 : P.L ∈ P.v784864 := Algebra.subset_adjoin (by simp)
  have w416511 : P.Λ ∈ P.v784864 := Algebra.subset_adjoin (by simp)
  have w377402 : P.T ∈ P.v784864 := add_mem w098071 (P.v784864.smul_mem (sub_mem w250711 w416511) I)
  have w005041 : P.h ∈ P.v784864 := h.sl.w921594 ▸ sub_mem (mul_mem w250711 w416511) (mul_mem w416511 w250711)
  have w592850 : v393366 (v676901 P.T) (v676901 P.T) := by
    rw [w894750]; exact w474475 h.w194572 h.w075459
  obtain ⟨w499361, -, w834037⟩ := ((A1 (S →L[ℂ] S) P.n P.T).2.1 (fun x x' => x ∈ P.v784864 ∧ x' ∈ P.v784864 ∧ v393366 (v676901 x) (v676901 x')) P.T
    ⟨one_mem _, one_mem _, fun _ _ => rfl⟩ ⟨w377402, w377402, w592850⟩
    (fun x x' y y' a b => ⟨⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, w301728 a.2.2 b.2.2⟩,
      ⟨mul_mem a.1 b.1, mul_mem b.2.1 a.2.1, w064262 a.2.2 b.2.2⟩⟩)
    fun c x x' a => ⟨P.v784864.smul_mem a.1 _, P.v784864.smul_mem a.2.1 _, fun u v => w152333 c a.2.2 u v⟩).2
  have w833695 : P.σ * P.σ = 1 := ((A1 (S →L[ℂ] S) P.n P.T).2.2.1 h.w779923).2.2.2.2.1
  obtain ⟨w926895, -, E2, -⟩ := A1 (Module.End ℂ S) P.n (v676901 P.T)
  obtain ⟨-, -, -, -, s, -, s2, s1, -⟩ := E2 (w012871 h.w779923)
  have s0 := fun X c => (w926895 (v676901 P.T) X c).2
  have w105730 : v458770 P.n (v676901 P.T) = v676901 P.σ := w784465 _ _
  rw [w105730] at s s2 s1 s0
  have sl := w439255 h.sl
  obtain ⟨⟨r1, r2, w080042⟩, ⟨w247127, w187560, w850106, w392929, w705478, w231367⟩, w773159, w126696, w884570⟩ := v044035 (c := P.w685942) (p := P.v809484) (q := P.w199037) (d' := P.d')
    (p' := P.w610938) (q' := P.w277698) sl.w921594 sl.hΛ (h.w098477.map (w697814 S)) (h.w559121.map (w697814 S)) h.sq h.w449706 h.hd rfl h.w982008 rfl rfl (w894750 P)
    rfl rfl rfl (fun Z c w => A2 _ _ _ _ Z 2 sl c (w.trans (congrArg (fun t : ℂ => t • Z) (by norm_num)))) s s0
    (fun X w => (s1 X w).2.2) (fun X w => (s2 X w).2.2) h.w194572 h.w821576
  refine ⟨r1, r2, w080042, w834037, w833695, w499361, w005041, w247127, w187560, w850106, w392929, w705478, w231367, w773159, w126696, fun y hy => ?_, w884570⟩
  refine Algebra.adjoin_induction (p := fun y _ => ∃ y' ∈ P.v784864, v393366 (v676901 y) (v676901 y')) (fun x hx => ?_) (fun r => ?_)
    (fun x y _ _ a b => ?_) (fun x y _ _ a b => ?_) hy
  · rcases hx with rfl | rfl | rfl
    exacts [⟨_, w098071, h.w194572⟩, ⟨_, w416511, h.w075459⟩, ⟨_, w250711, h.w075459.symm⟩]
  · rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(starRingEnd ℂ r) • 1, P.v784864.smul_mem (one_mem _) _, fun u v => w393367 r w309198 u v⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨x' + y', add_mem m m', w301728 a b⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨y' * x', mul_mem m' m, w064262 a b⟩

end w675311.w776185
