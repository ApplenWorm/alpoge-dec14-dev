module

public import P.M33961
public import P.M66984
import P.M40034
import P.M38698
import P.M01694
import P.M59765

@[expose] public section

noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}

omit [Infinite K] in
theorem w968921.w178421 (S : w968921 M) : ∃ S' : w366606 M, S'.tow968921 = S := by
  obtain ⟨ρ, hu, w573381, hd⟩ := S.v153612
  exact ⟨⟨S, ρ, fun α => congrArg Units.val (hu α), fun β => congrArg Units.val (w573381 β),
    fun t => congrArg Units.val (hd t)⟩, rfl⟩

theorem w968921.w199600 (S : w968921 M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ),
    S.v240138 O ∧ w322504.w553964 O ≤ ε ∧ S.tow067741.v494659 n ≤ O ∧ S.tow067741.v269580 (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.w124604 hε
  exact ⟨S.v440542 N, N, S.w745442 N, hN, S.w110941 N, S.w356843 N⟩

namespace w366606
variable (S : w366606 M)
omit [Infinite K]

private theorem w754961 (α : K) : S.ρ (w059592 α) = S.w916375 α := Units.ext (S.w800359 α)
private theorem w390358 (β : K) : S.ρ (w427728 β) = S.w340883 β := Units.ext (S.w565457 β)
private theorem w682095 {u : M.tov747052.w775052ˣ} (h : u • S.tow067741.w₀ = S.tow067741.w₀) :
    w610807 u S.tow067741.v204373 = S.tow067741.v204373 := w551076 fun a => (congrFun h ⌈a - 1 / 2⌉).le

theorem w789875 {T : M.Sub Unit} (h : S.v240138 T) (g : SpecialLinearGroup (Fin 2) K) :
    Stab (S.ρ g).1 T := by
  refine (Subgroup.closure_induction (p := fun x _ => Stab (S.ρ x).1 T ∧ Stab (S.ρ x⁻¹).1 T)
    ?_ (by simp [Stab.v122109]) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
    (w271858 (A := K) ▸ Subgroup.mem_top g)).1
  · rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;>
      simp only [map_inv, w754961, w390358, w968921.w916375, w968921.w340883, ← w507429.w449052]
    exacts [⟨h.w508958 α, h.w508958 (-α)⟩, ⟨h.w189732 α, h.w189732 (-α)⟩]
  · simpa only [_root_.mul_inv_rev, map_mul] using ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
  · simpa only [inv_inv] using hx.symm

theorem w209998 : S.w132972 (0 : K) = S.tow067741.v204373 :=
  (congrArg (w610807 · _) (S.w754961 0)).trans (S.w682095 (S.w749983 _))

theorem w610117 : S.w132972 OnePoint.infty = S.tow067741.w' := w560912.ext (funext fun a => by
  rw [w132972, w440119, w004024]
  simp only [w345583, map_mul, w754961, w390358]
  exact congrFun (S.w779050 one_ne_zero) _)

theorem w903118 (a : ℝ) : (S.w132972 (1 : K)).step a = (S.tow067741.v494659 ⌈a - 1 / 2⌉).v945542 (S.u 1) := by
  rw [w132972, w440119]; exact congrArg (v747052.Sub.v945542 · _) (S.w800359 1)

theorem w302361 (g : SpecialLinearGroup (Fin 2) K) :
    w610807 (S.ρ g) S.tow067741.v204373 = S.w132972 (v455516 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := w680326 _ (w186847 g)
  have hd : S.ρ (w812066 t) = S.tow067741.tor (fun i => -2 * i - 1) t := Units.ext (S.w177433 t)
  conv_lhs => rw [← mul_inv_cancel_left (w543479 (v455516 (g 0 0) (g 1 0))) g, map_mul, w543881]
  rw [S.w682095 (by rw [hb, map_mul, mul_smul, w390358, S.w959041, hd, w067741.w909533]), w132972]

private theorem w149267 {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.w132972 s = w610807 (S.ρ g) S.tow067741.v204373 ∧ S.w132972 s' = w610807 (S.ρ g) S.tow067741.w' := by
  obtain ⟨g, hs, hs'⟩ := w463395 h
  refine ⟨g, by rw [w302361, hs], ?_⟩
  let g' : SpecialLinearGroup (Fin 2) K := g * w543479 OnePoint.infty
  have e : v455516 (g' 0 0) (g' 1 0) = s' := by
    rw [← hs']; congr 1 <;> simp [g', w359919, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← e, ← w302361, map_mul, w543881]; exact congrArg _ S.w610117

theorem w851543 {s s' : OnePoint K} (h : s ≠ s') : w560912.w880964 (S.w132972 s) (S.w132972 s') := by
  obtain ⟨g, hs, hs'⟩ := S.w149267 h
  rw [hs, hs']; exact w647146 _ S.tow067741.w431398

theorem w392548 {T : M.Sub Unit} (hT : S.v240138 T) {s s' : OnePoint K} (h : s ≠ s') :
    w560912.w911999 (S.w132972 s) (S.w132972 s') T := by
  obtain ⟨g, hs, hs'⟩ := S.w149267 h
  rw [hs, hs']; exact w690641 (S.w789875 hT g) ((S.tow067741.w023243 T).2 hT.1)

theorem w306334 {O : M.Sub Unit} (hO : S.v240138 O) {n : ℕ} (h₁ : S.tow067741.v494659 n ≤ O)
    (h₂ : S.tow067741.v269580 (-n) ≤ O) :
    ∃ S' : w366606 (v728589 ⊤ O le_top), S'.tow067741.w083006 n ∧ (∀ s, S'.w132972 s = w346158 ⊤ O le_top (S.w132972 s)) ∧
      ∀ T, S.v240138 T → S'.v240138 (v163401 ⊤ O le_top Unit T) :=
  ⟨S.v687809 hO (S.w789875 hO), S.tow067741.w245596 hO.1 h₁ h₂, S.w274278 hO (S.w789875 hO),
    fun _ hT => w968921.v240138.v687809 hO hT⟩

end w366606
end w357961.w080701
