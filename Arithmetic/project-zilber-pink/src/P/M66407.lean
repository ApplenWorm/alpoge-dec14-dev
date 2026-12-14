import P.M77963
import P.M93026
import P.M43568
import P.M39948
import P.M64728

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988.w450164
open w581521 w581521.L Matrix K
variable {F : ℕ → ℕ}

theorem w667611 {R : ℕ} (b : w524132 R) (i j : ℕ) : A i ((w975141 b).v836415 j) ≤ (w975141 b).v836415 (i + j) := (Function.iterate_add_apply _ _ _ _).ge
theorem w346272 (D : w063846) {R : ℕ} (b : w524132 R) (l : v721114 D.L R) : ∃ z ∈ D.X, w436018 ℝ (A 65 R) z := by
  have := v783589.w175094.w975141 b
  have : w812906 (w975141 b) D.L 0 := ⟨l⟩
  obtain ⟨⟨y, k, a⟩, -⟩ := w577477 (β := w295602 D.n ℝ) ((w975141 b).w774495 30) (o097893 (w975141 b) _ 30) (S := fun y => y ∈ w715738 D.L) (w402775 (w975141 b) 30) D.mem
  have : K.w779472 ℝ (w975141 b) y 35 := ⟨w763140 a (w667611 b 5 30)⟩
  obtain ⟨Y, -, z, k', t, e⟩ := w133764 k D.mem
  have m : D.y₀ ∈ v202846 D.L z := (congrArg (· ∈ v202846 D.L z) e).mpr ((w445618 ⟨D.n, D.L, z, k'⟩ Y).2 z (mem_connectedComponentIn k'))
  exact ⟨z, (connectedComponentIn_eq m).le (mem_connectedComponentIn k'), w763140 ((w577477 (β := w295602 D.n ℝ) ((w975141 b).w774495 60) (o097893 (w975141 b) _ 60)
    (S := fun z => z ∈ w715738 D.L ∧ N.w456816 D z = N.w456816 D y) (w402775 (w975141 b) 60) ⟨k', t⟩).2 (w581521.R.w039743 k).countable).1 (w667611 b 5 60)⟩
theorem w253539 (g : w265480 F) : w279962 (w733626 F) := fun n L R b l J m =>
  (w346272 ⟨n, L, J, m⟩ b l).imp fun _ h => ⟨h.1, w763140 h.2 (w349825 g (n := 99) (by omega) R)⟩

theorem w738687 {D : w063846} {R b : ℕ} (s : w224615 D R) (l : A 86 R ≤ b) : w000629 D b := by
  have := v783589.w175094.w975141 s.1
  have : w387423 (w975141 s.1) D 0 := ⟨s⟩
  obtain ⟨c, -, Z⟩ := w817237.w095070 D.n
  have o : {v | c * w926680.v974390 D D.y₀ v < 1} ∈ nhds D.y₀ :=
    (isOpen_lt (by unfold w926680.v974390 w926680.w770535; fun_prop) continuous_const).mem_nhds (by simp [w926680.v974390, w926680.w770535])
  obtain ⟨q, a, h⟩ := v783589.w955998 (Fin D.n) _ (fun v => ∃ x ∈ D.X, ad D.L ℝ v *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0)
    ((w975141 s.1).w774495 60) (o097893 (w975141 s.1) _ 60) (w402775 (w975141 s.1) 60) ⟨D.y₀, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset o fun v o =>
      (Z D le_rfl _ (mem_connectedComponentIn D.mem) v (le_of_lt o)).imp fun x k => ⟨k.1, (k.2.2.1 x k.1).2 rfl, k.2.2.2⟩)⟩
  have : K.w779472 ℚ (w975141 s.1) q 65 := ⟨fun y => w060607.w758391 (a y.1) (w667611 s.1 5 60)⟩
  obtain ⟨x, hx⟩ := h (w729349 q) ((dist_self _).trans_le (by positivity))
  obtain ⟨⟨z, ⟨m, e, u⟩, a'⟩, -⟩ := w577477 (β := w295602 D.n ℝ) ((w975141 s.1).w774495 80) (o097893 (w975141 s.1) _ 80) (S := fun x => x ∈ D.X ∧
    ad D.L ℝ (w729349 q) *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ (w729349 q) *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0) (w402775 (w975141 s.1) 80) hx
  replace a' := w763140 a' (w667611 s.1 5 80)
  replace l := (o097893 (w975141 s.1) ((w975141 s.1).v836415 (5 + 80) + 1) 86).trans l
  refine ⟨z, ⟨m, (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => (Complex.norm_real _).ge.trans
    ((v783589.w085240 _ _ (P.w174985 Complex.ofRealHom (a' (i, ())))).1.trans (by exact_mod_cast l))⟩, w763140 a' (Nat.le_of_succ_le l),
    Top.U.w791781.2 fun φ ψ => ?_⟩
  have k : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, ad D.L ℝ (w729349 x) *ᵥ z = 0 → ad D.L ℚ x *ᵥ (φ ∘ z) = 0 := fun φ x h => by
    rw [← w717446, ← w691207, h, Top.U.w139163]
  refine k ψ _ ?_
  rw [w605519, u _ ((w412362 _ _).trans ((congrArg w729349 (k φ q e)).trans (funext fun _ => Rat.cast_zero))), neg_zero]
theorem v888293 (g : w265480 F) : w296332 (w733626 F) := fun _ R _ s l => w738687 s ((w349825 g (n := 99) (by omega) R).trans l)

end w399838.w276988.w450164
