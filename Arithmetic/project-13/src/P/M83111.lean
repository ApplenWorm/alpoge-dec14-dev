module

public import P.M87624
public import P.M77634
public import P.M83922
import P.M77897
import P.M65838

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace w357961.w080701.w755553
open w904492 w903466
variable {K : Type} [Field K] {M : w322504.{0} K} {m : ℕ}

theorem w307129 {f : M.tov747052.w775052} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ v602622 T, f.1 x ∈ v602622 T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem w872898 {f : M.tov747052.w775052} {T : M.Sub Unit} {y : M.W} :
    y ∈ v602622 (T.v945542 f) ↔ ∃ x ∈ v602622 T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : w067741 M}
theorem w802457 (hG : G.w083006 m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem w021492 (hG : G.w083006 m) (f : ℤ → K) : G.v688623 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.w061948 fun j => ?_
  rw [G.w984951, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.w775305 i j hi, _root_.smul_zero]
  · intro hj
    rw [w802457 hG hj, mul_zero]
theorem w934782 (hG : G.w083006 m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.tov747052.w775052 => f.1 x) ((w021492 hG 1).symm.trans G.w181547)
  simpa [LinearMap.sum_apply] using h
theorem w796817 (i : ℤ) (x : M.W) : (G.π i).1 x ∈ v602622 (G.v494659 i) :=
  w319274 (le_iSup₂ (f := fun l (_ : l ≥ i) => v825352 (G.π l)) i le_rfl) (w872898.2 ⟨x, trivial, rfl⟩)
theorem w635802 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ v602622 (G.v494659 j)) : (G.π i).1 x = 0 := by
  have : (G.v494659 j).v945542 (G.π i) ≤ ⊥ := by
    rw [G.w388229]
    refine iSup₂_le fun l hl => w876561 fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := w872898.1 hy
    rw [G.w775305 i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from w319274 this (w872898.2 ⟨x, hx, rfl⟩)) ()
theorem w251448 {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.v204373).step a = G.v494659 ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [w560912.w927538 (by positivity)]
  push_cast
  rfl
theorem w674594 (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ v602622 ((((2 * n : ℕ) : ℝ≥0) • G.v204373).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [w560912.w767154, w963079]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [w251448 hn, this, Int.ceil_intCast]
    exact w796817 i x
theorem w071772 {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ v602622 ((((2 * n : ℕ) : ℝ≥0) • G.v204373).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, w903466.v720974] at ha hx
    rw [w560912.w767154, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [w251448 hn] at hx
    refine hi (w635802 (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : w968921 M} (hS : S.tow067741.w083006 m)
include hS
theorem v102015 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.tow067741.w061948 fun j => S.tow067741.w068013 fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.w575865, mul_assoc, S.w775305 _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.w764601 α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.w357999, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.w575865, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem w719894 (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.tow067741.w061948 fun j => S.tow067741.w068013 fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.w405853, ← mul_assoc, S.w775305 _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.w317336 β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.w728165, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.w405853,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : w366606 M)
def w538840 (hS : S.tow067741.w083006 m) : w769929 K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.tov747052.w775052.val.toRingHom.toMonoidHom).comp S.ρ
  w800359 α := (congrArg Subtype.val ((S.w800359 α).trans (v102015 hS α))).trans (by simp)
  w565457 β := (congrArg Subtype.val ((S.w565457 β).trans (w719894 hS β))).trans (by simp)
  w177433 t := (congrArg Subtype.val ((S.w177433 t).trans (w021492 hS _))).trans (by simp)

theorem v153612 [Infinite K] (hS : S.tow067741.w083006 m) : ∃ R : v208099 K M.W m, R.tow769929 = w538840 S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (w538840 S hS).w599980
  exact ⟨⟨w538840 S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.w775305 i j h),
    fun i hi => congrArg Subtype.val (w802457 hS hi), fun i l => congrArg Subtype.val (S.w405853 i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem w510621 (hS : S.tow067741.w083006 m) {T : M.Sub Unit} (hT : S.v240138 T) : (w538840 S hS).v240138 (v602622 T) :=
  fun l => ⟨w307129.1 (hT.2 l).1, w307129.1 (hT.2 l).2⟩

theorem w372106 (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.v240138 (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ v602622 (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      v602622 ((((2 * n : ℕ) : ℝ≥0) • w610807 (S.ρ g) S.tow067741.v204373 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine w319274 (w560912.w570824 _ _ _ _) ⟨?_, w307129.1 (S.w789875 hy g) _ (w307129.1 (hy.1 i) x hx)⟩
  rw [← w777593, w440119]
  exact w872898.2 ⟨_, w674594 n i x, rfl⟩

theorem w736408 (u : M.tov747052.w775052ˣ) (x : M.F) : (w610807 u x).v463997 = x.v463997 := by
  rw [w610807, w322504.w842033, w560912.w274516]
theorem w451259 (s : OnePoint K) : (S.w132972 s).v463997 = 0 := by
  have h : S.tow067741.v204373.v463997 + S.tow067741.w'.v463997 = 0 := by rw [← w560912.w115079, S.tow067741.w431398, w560912.w745794]
  rw [← S.w610117, w366606.w132972, w736408] at h
  rw [w366606.w132972, w736408]
  linarith

end w357961.w080701.w755553
