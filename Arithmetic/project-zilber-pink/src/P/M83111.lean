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

theorem w307129 {f : M.tov747052.w775052} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ v602622 T, f.1 x ∈ v602622 T := by
  simp only [Stab, v747052.Sub.w457725, w963079]
  exact ⟨fun h x hx => h _ hx, fun h x hx => h (x ()) hx⟩
theorem w872898 {f : M.tov747052.w775052} {T : M.Sub Unit} {y : M.W} :
    y ∈ v602622 (T.v945542 f) ↔ ∃ x ∈ v602622 T, f.1 x = y := by
  rw [w963079]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x (), w963079.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨_, w963079.1 hx, funext fun _ => e⟩⟩

private theorem w699787 (f : M.tov747052.w775052) (x : M.W) : f.1 x ∈ v602622 (v825352 f) :=
  w963079.2 ⟨fun _ => x, Submodule.mem_top, rfl⟩

section Cells
variable {G : w067741 M}
theorem w802457 (hG : G.w083006 m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem w021492 (hG : G.w083006 m) (f : ℤ → K) : G.v688623 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i :=
  G.w061948 fun j => by
    simp only [w067741.w984951, Finset.sum_mul, smul_mul_assoc, w067741.w425475, smul_ite, _root_.smul_zero,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [w802457 hG h, _root_.smul_zero]
theorem w934782 (hG : G.w083006 m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f : M.tov747052.w775052 => f.1 x) ((w021492 hG 1).symm.trans G.w181547)
theorem w796817 (i : ℤ) (x : M.W) : (G.π i).1 x ∈ v602622 (G.v494659 i) := w319274 (G.w773080 le_rfl) (w699787 _ x)
theorem w635802 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ v602622 (G.v494659 j)) : (G.π i).1 x = 0 := by
  rw [w067741.w390620, w963079] at hx
  obtain ⟨y, -, hy⟩ := hx
  have e : G.π i * G.v780494 (Set.Ici j) = 0 := by
    rw [w067741.v780494, w067741.w459284, Set.indicator_of_notMem (fun h' => absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
  rw [← congrFun hy ()]
  simpa using congrArg (fun z : M.tov747052.w775052 => z.1 (y ())) e
theorem w251448 {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.v204373).step a = G.v494659 ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [w560912.w927538 (by exact_mod_cast Nat.mul_ne_zero two_ne_zero hn), w067741.w453511]
  simp
private theorem w088731 : (((2 * 0 : ℕ) : ℝ≥0) • G.v204373) = 0 := by simp
theorem w674594 (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ v602622 ((((2 * n : ℕ) : ℝ≥0) • G.v204373).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [w088731, w560912.w767154]
    split_ifs with h
    · exact w963079.2 Submodule.mem_top
    · simp at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [w251448 hn, e, Int.ceil_intCast]
    exact w796817 i x
theorem w071772 {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ v602622 ((((2 * n : ℕ) : ℝ≥0) • G.v204373).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [w088731, w560912.w767154] at hx
    split_ifs at hx with h
    · simpa using h
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (w963079.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [w251448 hn] at hx
    have hc : ⌈a / (2 * n) - 1 / 2⌉ ≤ i := not_lt.1 fun h => hi (w635802 h hx)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at hc
    linarith
end Cells

section Pre
variable {S : w968921 M} (hS : S.tow067741.w083006 m)
include hS
theorem v102015 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.tow067741.w061948 fun j => S.tow067741.w068013 fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge j i with h | h
  · rw [S.w764601 α i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, S.w575865, mul_assoc, S.w775305 _ _ (by omega), mul_zero, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.w357999, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, S.w575865, mul_assoc, S.w775305 _ _ (by omega), mul_zero, _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, S.w575865, mul_assoc, S.idem]
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul, zero_mul]
    · rw [hS (i + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), mul_zero]
theorem w719894 (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.tow067741.w061948 fun j => S.tow067741.w068013 fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge i j with h | h
  · rw [S.w317336 β i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.w405853, ← mul_assoc, S.w775305 _ _ (by omega), zero_mul, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.w728165, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.w405853, ← mul_assoc, S.w775305 _ _ (by omega), zero_mul,
          _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.w405853, ← mul_assoc, S.idem, S.w405853]
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero]
    · rw [hS (j + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), zero_mul, zero_mul]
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
  obtain ⟨ϱ, hc, w573381, hd, hl, w107972⟩ := (w538840 S hS).w599980
  exact ⟨{ w538840 S hS with
    idem := fun i => congrArg Subtype.val (S.idem i)
    w775305 := fun i j h => congrArg Subtype.val (S.w775305 i j h)
    out := fun i hi => congrArg Subtype.val (w802457 hS hi)
    w405853 := fun i l => congrArg Subtype.val (S.w405853 i l)
    ϱ := ϱ, w415742 := hc, w695117 := w573381, w684371 := hd
    w448738 := fun s g hg => hl s g fun i j => w228450.1 (hg i j)
    w401306 := w107972 }, rfl⟩

theorem w510621 (hS : S.tow067741.w083006 m) {T : M.Sub Unit} (hT : S.v240138 T) : (w538840 S hS).v240138 (v602622 T) :=
  fun l => ⟨w307129.1 (hT.2 l).1, w307129.1 (hT.2 l).2⟩

theorem w372106 (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.v240138 (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ v602622 (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      v602622 ((((2 * n : ℕ) : ℝ≥0) • w610807 (S.ρ g) S.tow067741.v204373 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  have h₁ : (S.ρ g).1.1 ((S.π i).1 x) ∈ v602622 ((((2 * n : ℕ) : ℝ≥0) • w610807 (S.ρ g) S.tow067741.v204373).step (n * (2 * i + 1))) := by
    rw [← w777593, w440119]
    exact w872898.2 ⟨_, w674594 n i x, rfl⟩
  have h₂ : (S.ρ g).1.1 ((S.π i).1 x) ∈ v602622 (y.step a) := w307129.1 (S.w789875 hy g) _ (w307129.1 (hy.1 i) x hx)
  exact w319274 (w560912.w570824 _ _ _ _) (w963079.2 ⟨w963079.1 h₁, w963079.1 h₂⟩)

theorem w736408 (u : M.tov747052.w775052ˣ) (x : M.F) : (w610807 u x).v463997 = x.v463997 := by
  unfold w610807 w322504.w842033
  exact w560912.w274516 _ _ _ x
theorem w451259 (s : OnePoint K) : (S.w132972 s).v463997 = 0 := by
  have h := S.tow067741.w431398.v463997
  rw [← S.w610117, w366606.w132972, w736408] at h
  rw [w366606.w132972, w736408]
  linarith

end w357961.w080701.w755553
