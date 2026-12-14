import P.M66530
import P.M95536
import P.M13423
import P.M95035
import P.M12715
import P.M37336
import P.M41786
import P.M15518
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521 w581521.w063846 Matrix w581521.L w581521.w926680 w581521.w569026.w725121 w693945
open W (w467740 w039537 w921278)

variable {D : w063846}

theorem w720540 {γ : w473129 D.n} (h : γ ∈ D.w499190 3) {y : w295602 D.n ℝ} (m : y ∈ D.X) : v089970 γ y ∈ D.X :=
  w590317 γ y ▸ (w174531 h).2.2.2 y m
theorem w242941 {α : w427199 D.n ℚ} (a : D.v463352 D α) {U : w508236 D.n} (h : D.w107538 U = ⊥) :
    D.w107538 (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : w508236 D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem w226942 {γ : w473129 D.n} (h : γ ∈ D.w499190 3) {x : w295602 D.n ℝ} (c : D.w296332 x) : D.w296332 (v089970 γ x) := by
  have a := w174531 h
  obtain ⟨-, -, -, m, -⟩ := w748808 D D (w277309 γ) _ x a (w115923 (w958473 c.1))
  refine ⟨w720540 h c.1, ?_⟩
  rw [← w590317]
  change D.w107538 (D.v804134 (w343542 (w277309 γ) *ᵥ x)) = ⊥
  rw [m]
  exact w242941 a c.2
theorem w474565 {y : w295602 D.n ℝ} (c : D.w296332 y) {U : w508236 D.n} (a : D.w668408 U y)
    (hU : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.v804134 y) : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' = 0 := by
  have le : D.v804134 y ≤ U := sInf_le ⟨a.2.1, a.2.2⟩
  have w258636 : y ∈ w398963 (D.v804134 y) := (w958473 c.1).2.2
  have w085426 : ∀ b ∈ D.v804134 y, ∀ b' ∈ D.v804134 y, ad D.L ℚ b *ᵥ b' = 0 := fun b m b' m' =>
    (Submodule.mem_bot ℚ).1 (c.2 ▸ Submodule.subset_span ⟨b, m, b', m', rfl⟩)
  have z : ∀ b ∈ D.v804134 y, b ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0 → b = 0 := fun b m e =>
    w581521.w234091.w763171.w070683 (w581521.w234091.w763171.w744499 c.1 (w776037 c.2 y w258636 _ (w663332 m)) (by
      rw [w581521.w234091.v027078, v286093.w330584, e, Rat.cast_zero]))
  have s1 : ∀ b ∈ D.v804134 y, ∀ x ∈ U, ad D.L ℚ b *ᵥ x = 0 := fun b m x hx => by
    have w841755 := hU b (le m) x hx
    refine z _ w841755 ?_
    rw [w519622, w085426 b m _ w841755, mulVec_zero, dotProduct_zero, neg_zero]
  intro x hx x' hx'
  have w845128 := hU x hx x' hx'
  refine z _ w845128 ?_
  rw [w519622, w605519, s1 _ w845128 x hx, neg_zero, mulVec_zero, dotProduct_zero, neg_zero]
theorem w838548 {F : ℕ → ℕ} (g : w265480 F) {R : ℕ} {y : w295602 D.n ℝ} (s : w224615 D R) (sp : w467740 D R y) {α : w427199 D.n ℚ}
    (a : D.v463352 D α) (q : w599178 R α) (q' : w599178 R α⁻¹) : w467740 D (w733626 F R) (w039537 α y) := by
  have w807418 : ∀ β : w427199 D.n ℚ, w599178 R β → w921278 R.factorial β := fun β h =>
    ⟨R.factorial, Nat.factorial_pos R, le_rfl, fun i j => Nat.dvd_factorial (β i j).den_pos (w718058 (h i j)).1⟩
  refine w569026.w708367.w871686 (w569026.w708367.w626678 a (w807418 α q) (w807418 _ q') sp) ?_
  have w774495 := s.1
  have f1 : R.factorial ≤ A 1 R := w249014 w774495 le_rfl
  have f2 : R.factorial ^ 2 ≤ A 2 R := w857491 w774495 f1 (w220534 w774495 (by decide))
  have w207706 : R * R.factorial ^ 2 ≤ A 3 R := v665522 w774495 (v381367 le_rfl) (up f2)
  have w816711 : R * R.factorial ^ 2 * R.factorial ≤ A 4 R := v665522 w774495 w207706 (up f1)
  have e : F R ≤ w733626 F R := w620359 g (j := 0) (by decide)
  exact (up w816711 (by decide : 4 ≤ 9)).trans ((g.le R).trans e)
theorem w351209 {F : ℕ → ℕ} (g : w265480 F) (red : w399838.w883958 F) (w833695 : w424436.w744042 F) (w059456 : w581521.F.w406020) {R : ℕ} {y : w295602 D.n ℝ}
    (s : w224615 D R) (sp : w467740 D R y) : ∃ γ ∈ D.w499190 3, w561525.w145145 D (w733626 F R) (v089970 γ y) := by
  obtain ⟨w456816, w509314, N, hN, U, hA, hU, den⟩ := sp
  have w362432 : y ∈ D.X := w456816.1
  have c : D.w296332 y := ((w059456 D).2.1 y w362432).2 w509314
  have w085426 := w474565 c hA hU
  obtain ⟨γ, hγ, w293067⟩ := (red D R s).1 y w362432
  have w109143 := v905798 hγ
  obtain ⟨w632168, -, -⟩ := v286093.v159054 w229411 w748808 w109143 (w115923 hA)
  have den' := v286093.w497516 w109143 den
  choose v w573381 using fun i => den'.2 (Pi.single i 1)
  have pr : D.v547096 (U.map (w430843 γ).mulVecLin) N (of v)ᵀ :=
    w936179 den'.1 v fun i => ⟨(w573381 i).1, fun x m => by simpa only [w360149] using (w573381 i).2 x m⟩
  have w222901 := (red D (F R) (w899648 s (w963061 g R))).2.1 _ (v089970 γ y) N (of v)ᵀ w293067 w632168 pr
  have K1 : 1 ≤ F (F R) * R ^ 2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) ((s.1.trans (w963061 g R)).trans (w963061 g _))))
    (pow_ne_zero 2 (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) s.1))))
  have vb : ∀ i j, |(of v)ᵀ i j| ≤ ((F (F R) * R ^ 2 : ℕ) : ℤ) := fun i j => (w222901 i j).trans (by
    push_cast; gcongr)
  have w395834 : U.map (w430843 γ).mulVecLin ≤ Submodule.span ℚ {w ∈ U.map (w430843 γ).mulVecLin | w424436.w734571 (F (F R) * R ^ 2) w} := by
    intro x m
    have w314287 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 den.1.ne'
    refine (Submodule.smul_mem_iff _ w314287).1 ?_
    have col : ∀ j, w684624 ((of v)ᵀ *ᵥ Pi.single j 1) ∈ {w ∈ U.map (w430843 γ).mulVecLin | w424436.w734571 (F (F R) * R ^ 2) w} :=
      fun j => ⟨(pr.2 _).1, fun i => w060607.w511838 (by simpa using vb i j) K1⟩
    have e : (N : ℚ) • x = ∑ j, x j • w684624 ((of v)ᵀ *ᵥ Pi.single j 1) := by
      refine sub_eq_zero.1 (v286093.w458269 w632168 (sub_mem (Submodule.smul_mem _ _ m)
        (sum_mem fun j _ => Submodule.smul_mem _ _ (pr.2 _).1)) fun z u => ?_)
      rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • w684624 (Pi.single j 1 : w295602 D.n ℤ) by
        simp only [w360149, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (pr.2 _).2 z u, smul_zero]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (col j))
  have sl : w424436.w812906 (F (F R) * R ^ 2 + R) D.L := ⟨s.1.trans le_add_self,
    ⟨s.2.1.1.trans le_add_self, fun i k m => (s.2.1.2 i k m).trans (Nat.cast_le.2 le_add_self)⟩⟩
  have w129582 : w424436.w496833 (F (F R) * R ^ 2 + R) (U.map (w430843 γ).mulVecLin) :=
    w395834.trans (Submodule.span_mono fun w h => ⟨h.1, fun i => w060607.w758391 (h.2 i) le_self_add⟩)
  have w004400 : D.w668408 (U.map (w430843 γ).mulVecLin) (v089970 γ y) := ⟨w632168.1, w632168.2.1, v286093.w035153 hA.2.2⟩
  have hom : ∀ x, w430843 γ * ad D.L ℚ x = ad D.L ℚ (w430843 γ *ᵥ x) * w430843 γ := (w174531 hγ).2.2.1
  have w433060 : U.map (w430843 γ).mulVecLin ≤ D.w481399 (U.map (w430843 γ).mulVecLin) := by
    rintro _ ⟨w, hw, rfl⟩
    refine w860166.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change ad D.L ℚ (w430843 γ *ᵥ u) *ᵥ (w430843 γ *ᵥ w) = 0
    rw [mulVec_mulVec, ← hom u, ← mulVec_mulVec, w085426 u hu w hw, mulVec_zero]
  have w743629 := ((w833695 D _ (U.map (w430843 γ).mulVecLin) (U.map (w430843 γ).mulVecLin) sl).2.2.2 w129582).2.2.2.2.1 _ w004400 w433060
  have Q : w524132 (F (F R)) := (s.1.trans (w963061 g R)).trans (w963061 g _)
  have w575353 : R ≤ A 0 (F (F R)) := (w963061 g R).trans (w963061 g _)
  have r2 : R ^ 2 ≤ A 1 (F (F R)) := w857491 Q w575353 (w220534 Q (by decide))
  have w080042 : F (F R) * R ^ 2 ≤ A 2 (F (F R)) := v665522 Q (v381367 le_rfl) (up r2)
  have w773159 : F (F R) * R ^ 2 + R ≤ A 3 (F (F R)) := ad Q w080042 (up w575353)
  have w126696 : F (F (F R) * R ^ 2 + R) ≤ F (F (F (F R))) := g.mono ((up w773159 (by decide : 3 ≤ 9)).trans (g.le _))
  have w884570 : F (F (F (F R))) ≤ w733626 F R := v651521 g (i := 4) (j := 0) le_rfl
  exact ⟨γ, hγ, w226942 hγ c, fun j => w060607.w758391 (w743629 j.1) (w126696.trans w884570)⟩
theorem w767328 (w059456 : w581521.F.w406020) : w092046 := fun F g red w833695 D R y s sp =>
  ⟨w351209 g red w833695 w059456 s sp, fun _ a q q' => w838548 g s sp a q q'⟩
theorem w402520 : w092046 := w767328 (w377192 w764984 w926741)
end w399838.w651187
