import P.M66530
import P.M95536
import P.M13423

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521 w581521.w063846 Matrix w581521.L w581521.w926680 w581521.w569026.w725121 w693945
open W (w467740 v699051 v426578 w039537)

variable {D : w063846}

theorem w755447 (y : w295602 D.n ℝ) : v089970 (1 : w473129 D.n) y = y := by
  simp [v089970, Matrix.map_one]
theorem w465339 (a b : w473129 D.n) (y : w295602 D.n ℝ) : v089970 (a * b) y = v089970 a (v089970 b y) := by
  rw [← w590317, w418333, w528135, w590317, w590317]
theorem w634359 {γ : w473129 D.n} (h : γ ∈ D.w499190 3) {y : w295602 D.n ℝ} (m : y ∈ D.X) : v089970 γ y ∈ D.X :=
  w590317 γ y ▸ (w174531 h).2.2.2 y m
theorem w206299 {α : w427199 D.n ℚ} (a : D.v463352 D α) {U : w508236 D.n} (h : D.w107538 U = ⊥) :
    D.w107538 (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : w508236 D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem w382585 {γ : w473129 D.n} (h : γ ∈ D.w499190 3) {x : w295602 D.n ℝ} (c : D.w296332 x) : D.w296332 (v089970 γ x) := by
  have a := w174531 h
  obtain ⟨-, -, -, m, -⟩ := w748808 D D (w277309 γ) _ x a (w115923 (w958473 c.1))
  refine ⟨w634359 h c.1, ?_⟩
  rw [← w590317]
  change D.w107538 (D.v804134 (w343542 (w277309 γ) *ᵥ x)) = ⊥
  rw [m]
  exact w206299 a c.2
theorem w782603 {B : ℕ} (w774495 : w524132 B) (z : w693945.w117227 D B) : (w825663 D.L ℤ).det.natAbs + 1 ≤ A 6 B := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => (w050323 z i j))
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (w825663 D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n := by
    have : ((w825663 D.L ℤ).det.natAbs : ℤ) ≤ ((D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast at h ⊢; exact h
    exact_mod_cast this
  have n1 : D.n ≤ A 0 B := z.1
  have w277002 : B ≤ A 0 B := le_rfl
  have m1 : B * B ≤ A 1 B := v665522 w774495 w277002 w277002
  have w066881 : D.n * (B * B) ≤ A 2 B := v665522 w774495 (up n1) m1
  have w894543 : D.n * (D.n * (B * B)) ≤ A 3 B := v665522 w774495 (up n1) w066881
  have w182631 : (D.n * (D.n * (B * B))) ^ D.n ≤ A 4 B := w857491 w774495 w894543 (up n1)
  have w816711 : D.n.factorial ≤ A 4 B := up (w249014 w774495 n1)
  have w343697 := v665522 w774495 w816711 w182631
  exact (Nat.add_le_add_right h' 1).trans (ad w774495 w343697 (w220534 w774495 (by decide)))
theorem w997269 : W.w748115 D D 1 ((w825663 D.L ℤ).det.natAbs + 1) ((w825663 D.L ℤ).det.natAbs + 1) := by
  refine ⟨⟨1, one_pos, by omega, fun i j => ?_⟩, by simp, fun x => by simp, fun y m => by simpa [w039537] using m, ?_,
    fun v _ => Submodule.subset_span ⟨1, v, fun z => by simp, by simp⟩⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · push_cast; rw [Int.abs_eq_natAbs]; omega
theorem w497734 {F : ℕ → ℕ} (g : w265480 F) {B k c : ℕ} (w774495 : w524132 B) (hn : D.n ≤ B) (hk : k ≤ B) (hc : c ≤ F B)
    (hX : (w825663 D.L ℤ).det.natAbs + 1 ≤ A 6 B) {t : w473129 D.n} {w : w295602 D.n ℝ}
    (st : w421579 ((D.n * F B + 1) ^ B) t)
    (al : w436018 ℝ (F (((w825663 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B)) w) : w436018 ℝ (w733626 F B) (v089970 t w) := by
  have w528889 : w524132 (F B) := w774495.trans (w963061 g B)
  have a1 : (w825663 D.L ℤ).det.natAbs + 1 + B ≤ A 7 B := ad w774495 hX (v381367 le_rfl)
  have a2 : (w825663 D.L ℤ).det.natAbs + 1 + B + k ≤ A 8 B := ad w774495 a1 (v381367 hk)
  have a3 : (w825663 D.L ℤ).det.natAbs + 1 + B + k + 2 ≤ A 0 (F B) := (up (ad w774495 a2 (w220534 w774495 (by decide))) (by decide : 9 ≤ 9)).trans (g.le B)
  have w560602 : ((w825663 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B ≤ A 2 (F B) := ad w528889 (w857491 w528889 a3 hc) (v381367 (w963061 g B))
  have w531508 : F (((w825663 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B) ≤ F (F (F B)) :=
    g.mono ((up w560602 (by decide : 2 ≤ 9)).trans (g.le _))
  have s1 : D.n * F B ≤ A 1 (F B) := v665522 w528889 (hn.trans (w963061 g B)) le_rfl
  have s2 : D.n * F B + 1 ≤ A 2 (F B) := ad w528889 s1 (w220534 w528889 (by decide))
  have w624511 : (D.n * F B + 1) ^ B ≤ A 3 (F B) := w857491 w528889 s2 (v381367 (w963061 g B))
  have w886459 : (D.n * F B + 1) ^ B ≤ F (F (F B)) := ((up w624511 (by decide : 3 ≤ 9)).trans (g.le _)).trans (w963061 g _)
  have w892533 : w524132 (F (F (F B))) := (w528889.trans (w963061 g _)).trans (w963061 g _)
  have K2 : 2 ≤ F (F (F B)) := (show 2 ≤ 65536 by decide).trans w892533
  have fin : A 1 (F (F (F B))) ≤ w733626 F B := v651521 g (i := 3) (j := 1) le_rfl
  intro j
  change w123946 (w733626 F B) (∑ l, ((t.1 j.1 l : ℤ) : ℝ) * w l)
  have hm : ∀ l ∈ (Finset.univ : Finset (Fin D.n)), w123946 (w060607.w857491^[4] (F (F (F B)))) (((t.1 j.1 l : ℤ) : ℝ) * w l) := fun l _ =>
    w060607.w722621 (w060607.w511838 ((st j.1 l).1.trans (by exact_mod_cast w886459)) (by omega)) (w060607.w758391 (al (l, ())) w531508) K2
  have hs := w060607.w430289 (s := Finset.univ) (by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (hn.trans ((w963061 g B).trans ((w963061 g _).trans (w963061 g _)))).trans (w060607.w180749 4 _)) hm
  exact w060607.w758391 hs (by rw [← Function.iterate_add_apply]; exact (w060607.w461592 w892533).trans fin)
theorem w068536 : w215467 := fun cos F g red w342267 dim w345994 D R s w942729 => by
  have e0 : ∀ B, F B ≤ w733626 F B := fun B => w620359 g (j := 0) (by decide)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro B hB Γ k n f lv sec li
    have w131807 := w899648 s hB
    have w774495 : w524132 B := w131807.1
    obtain ⟨c, hc, e⟩ := dim D B w131807 w942729
    have h := e D 1 _ Γ B k n (fun i y => f y i) w942729 le_rfl w997269 lv sec li
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have w528889 : w524132 (F B) := w774495.trans (w963061 g B)
    have x0 : (w825663 D.L ℤ).det.natAbs + 1 + 2 ≤ A 0 (F B) :=
      (up (ad w774495 (w782603 w774495 (w385090 w131807)) (w220534 w774495 (by decide))) (by decide : 7 ≤ 9)).trans (g.le B)
    have p1 : ((w825663 D.L ℤ).det.natAbs + 1 + 2) ^ c ≤ A 1 (F B) := w857491 w528889 x0 hc
    exact (v665522 w528889 p1 (v381367 (w963061 g B))).trans (w620359 g (by decide))
  · intro B hB Γ k hk f lv sec hf
    have w131807 := w899648 s hB
    have w774495 : w524132 B := w131807.1
    obtain ⟨c, hc, e⟩ := w345994 D.n B w774495 w131807.2.1.1
    refine e D _ le_rfl w942729 w997269.2.2.2.2.1 Γ B k f lv sec fun y sp => ?_
    have w864910 : R ≤ ((w825663 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B := hB.trans le_add_self
    obtain ⟨⟨γ, hγ, cm, al⟩, -⟩ := w342267 D _ y (w899648 s w864910) (w569026.w708367.w871686 sp le_self_add)
    have gen := (red D B w131807).2.2 3 (by decide) ((show 3 ≤ 65536 by decide).trans w774495)
    obtain ⟨t, ht, st, hδ⟩ := cos D (F B) B Γ gen lv γ⁻¹ (inv_mem hγ)
    have w362432 : y ∈ D.X := sp.1.1
    have w922789 : v089970 t (v089970 γ y) ∈ D.X := w634359 ht (w634359 hγ w362432)
    have ye : y = v089970 (γ⁻¹ * t⁻¹) (v089970 t (v089970 γ y)) := by
      rw [← w465339, ← w465339, show γ⁻¹ * t⁻¹ * t * γ = 1 by group, w755447]
    have w371618 := (w484330.1 sec).2 _ hδ _ w922789
    rw [ye, w371618, hf _ ⟨w382585 ht cm, w497734 g w774495 w131807.2.1.1 hk hc (w782603 w774495 (w385090 w131807)) st al⟩, mul_zero]
  · intro B hB M lv
    obtain ⟨h1, h2⟩ := (red D B (w899648 s hB)).2.2 M lv.1 lv.2.2
    have l := e0 B
    have sg : ∀ γ : w473129 D.n, w421579 (F B) γ → w421579 (w733626 F B) γ := fun γ h i j =>
      ⟨(h i j).1.trans (by exact_mod_cast l), (h i j).2.trans (by exact_mod_cast l)⟩
    exact ⟨h1.trans (Subgroup.closure_mono fun γ h => ⟨h.1, sg γ h.2⟩), fun γ m => (h2 γ m).imp fun t h => ⟨sg t h.1, h.2⟩⟩
end w399838.w651187
