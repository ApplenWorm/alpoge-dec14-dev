module

public import P.M48366
public import P.M64267
public import P.M18009
public import P.M10499
public import P.M74261

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w809118

open w883580 w357961 w357961.w080701 w903466 w920300.w233765

variable {w : w883580.w178017} {sc : w816080} {a b : ℕ → ℝ → ℝ≥0}


private theorem w021718 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q Q₂ : ℕ} [NeZero Q] [NeZero q]
    [NeZero Q₂] (w961230 : w.w514595 sc Q b) (J₂ : w.w514595 sc Q₂ a) {ζ : w551197 w sc q b}
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T / 2) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hT : w841544 sc) {Z : w131897 → ZMod Q₂} {X : w131897 → ZMod q} (w437781 : w369767 (v908891 Z X)) :
    dist (J₂.Y Z ⊞₂ ζ.Y X) (J₂.Y (v156606 Z (w136914 X)) ⊞₂ ζ.Y X) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
  classical
  obtain ⟨w512847, hX, w384499⟩ := w250976.1 w437781
  obtain ⟨B, hB, w489499⟩ := w264918 (ZMod Q) (Loc.v908891 w512847.1 hX.1)
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w201064 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hBX : Indep B X := Indep.mono w489499 (w063112.w656511 _) (w063112.w240671 Z X)
  have w160140 : Indep Z (v908891 B X) := (Indep.v084743 w489499 w384499).2
  have w698812 : w369767 (v908891 B X) := w250976.2 ⟨hB, hX, hBX⟩
  obtain ⟨w792005, -⟩ := Indep.w381272 hB hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set C : w131897 → ZMod Q := v156606 B (w136914 X) with w328731
  have w207133 : w704569 C (v908891 B X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [C, v156606, w136914, h1, h2]
  obtain ⟨w466980, w141536⟩ := Indep.w381272 w512847 w160140 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.2.val : ℤ)) : ZMod Q₂)
  set w409123 : w131897 → ZMod Q₂ := v156606 Z (w136914 X) with w676968
  have w152487 : Indep w409123 (v908891 B X) := w141536
  have w903838 : w704569 w409123 (v908891 Z X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [w409123, v156606, w136914, h1, h2]
  obtain ⟨w575570, w793388⟩ := Indep.w381272 w466980 w152487 fun p : ZMod Q × ZMod q =>
    Equiv.subRight (((((p.1 + (((p.2.val : ℤ)) : ZMod Q)).val : ℤ)) : ZMod Q₂))
  set D : w131897 → ZMod Q₂ := fun ω => w409123 ω - (((C ω).val : ℤ) : ZMod Q₂) with w527052
  have w490493 : Indep D (v908891 B X) := w793388
  have w938349 : w369767 D := w575570
  have w134881 : Indep D C := Indep.mono w490493 (w063112.w656511 _) w207133
  have w634891 : Indep D B := Indep.mono w490493 (w063112.w656511 _) (w063112.w918754 B X)
  have w903885 : w369767 (v908891 D C) := w250976.2 ⟨w938349, w792005, w134881⟩
  have w268985 : v156606 D (w136914 C) = w409123 := by
    funext ω
    simp only [v156606, w136914, D]
    ring
  obtain ⟨w904687, w952469⟩ := Indep.w381272 w938349 w490493 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set w568087 : ZMod Q → ℤ := fun x => (x.val : ℤ) with w546330
  set E : w131897 → ZMod Q₂ := v156606 D (w568087 ∘ B) with w903910
  have w432704 : Indep E (v908891 B X) := w952469
  have w504623 : w369767 E := w904687
  set w920562 := w851296 w.A.tow058570 B with w768197
  have w799154 : w920562.v463997 = 0 := w920300.v477383.w521421 B hB.1
  have w716035 : v050344 (v908891 B X) w920562 := w678941.w858294 (w063112.w918754 B X) (w866599 hB.1)
  have w398046 : v050344 (v908891 B X) (ζ.Y X) := w678941.w858294 (w063112.w240671 B X) (ζ.fix X hX)
  have w415334 : v050344 (v908891 B X) (w961230.Y C) := w678941.w858294 w207133 (w961230.fix C w792005)
  have w035235 : v050344 (v908891 Z X) (J₂.Y Z ⊞₂ ζ.Y X) :=
    w849039.w005887 (w678941.w858294 (w063112.w918754 Z X) (J₂.fix Z w512847))
      (w678941.w858294 (w063112.w240671 Z X) (ζ.fix X hX))
  have w804479 : v050344 (v908891 Z X) (J₂.Y w409123 ⊞₂ ζ.Y X) :=
    w849039.w005887 (w678941.w858294 w903838 (J₂.fix w409123 w466980))
      (w678941.w858294 (w063112.w240671 Z X) (ζ.fix X hX))
  have w136933 : (J₂.Y Z ⊞₂ ζ.Y X).v463997 = 0 := by rw [w560912.w115079, J₂.mean Z w512847, ζ.mean X hX]; ring
  have w694780 : (J₂.Y w409123 ⊞₂ ζ.Y X).v463997 = 0 := by rw [w560912.w115079, J₂.mean w409123 w466980, ζ.mean X hX]; ring
  have c1 := w128941 (w := w) w489499.symm w136933 w694780 w035235 w804479 (w866599 hB.1)
  rw [← c1]
  have r1 : (J₂.Y Z ⊞₂ ζ.Y X) ⊞₂ w920562 = J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ w920562) :=
    w839499 w160140 (J₂.mean Z w512847) (J₂.fix Z w512847) w398046 w716035
  have r2 : (J₂.Y w409123 ⊞₂ ζ.Y X) ⊞₂ w920562 = J₂.Y w409123 ⊞₂ (ζ.Y X ⊞₂ w920562) :=
    w839499 w152487 (J₂.mean w409123 w466980) (J₂.fix w409123 w466980) w398046 w716035
  rw [r1, r2]
  have hcell : dist (w961230.Y C ⊞₂ w920562) (ζ.Y X ⊞₂ w920562) ≤ 1 / sc.T := ζ.cell Q hQ w869645 w961230 B X w698812
  have s1 : dist (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ w920562)) (J₂.Y Z ⊞₂ (w961230.Y C ⊞₂ w920562)) ≤ 1 / sc.T := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, zero_add, dist_comm]; exact hcell
  have s2 : dist (J₂.Y w409123 ⊞₂ (w961230.Y C ⊞₂ w920562)) (J₂.Y w409123 ⊞₂ (ζ.Y X ⊞₂ w920562)) ≤ 1 / sc.T := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, zero_add]; exact hcell
  have w943554 : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    have : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have t1 : J₂.Y w409123 ⊞₂ (w961230.Y C ⊞₂ w920562) = (J₂.Y w409123 ⊞₂ w961230.Y C) ⊞₂ w920562 :=
    (w839499 w152487 (J₂.mean w409123 w466980) (J₂.fix w409123 w466980) w415334 w716035).symm
  have w800729 := w581311 hT J₂ w961230 hab w903885 w943554
  rw [w268985] at w800729
  have t2 : dist ((J₂.Y w409123 ⊞₂ w961230.Y C) ⊞₂ w920562) ((J₂.Y D ⊞₂ w961230.Y C) ⊞₂ w920562) ≤ 24 * sc.e + 16 / sc.T := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact w800729
  have w823203 : (J₂.Y D ⊞₂ w961230.Y C) ⊞₂ w920562 = (J₂.Y D ⊞₂ w920562) ⊞₂ w961230.Y C := by
    rw [w839499 w490493 (J₂.mean D w938349) (J₂.fix D w938349) w415334 w716035, w661912 (w961230.Y C) w920562,
      ← w839499 w490493 (J₂.mean D w938349) (J₂.fix D w938349) w716035 w415334]
  obtain ⟨hs1, w344415, w874173⟩ := w745615 hQ₂
  have w252779 : H B ≤ sc.G := by
    have h1 := w357961.w075803.w110713.w093035 hB.1
    rw [ZMod.card] at h1
    linarith [sc.w935568]
  have hκ : ∀ c : ZMod Q, |((w568087 c : ℤ) : ℝ)| ≤ (Q : ℝ) / Q₂ * Q₂ := by
    intro c
    rw [div_mul_cancel₀ _ w201064.ne', w546330]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt c).le
  have w484628 := w883580.w178017.w514595.w703757 w J₂ w938349 hB.1 w634891 w252779 w568087 hs1 hκ
  have hfp := w146912 hT w344415 w874173
  have w748634 : dist ((J₂.Y D ⊞₂ w920562) ⊞₂ w961230.Y C) ((J₂.Y E ⊞₂ w920562) ⊞₂ w961230.Y C) ≤ 50 * sc.e + 20 * (4 / sc.T) := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    refine w484628.trans ?_
    linarith
  have w874698 : (J₂.Y E ⊞₂ w920562) ⊞₂ w961230.Y C = J₂.Y E ⊞₂ (w961230.Y C ⊞₂ w920562) := by
    rw [w839499 w432704 (J₂.mean E w504623) (J₂.fix E w504623) w716035 w415334, w661912 w920562 (w961230.Y C)]
  have w433316 : ∀ ω, |((w136914 X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [w136914, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have w090820 : Indep B (w136914 X) := Indep.mono hBX (w063112.w656511 _) (by
    intro ω ω' h; simp only [w136914, h])
  have w069565 := w401992 hB w090820 w433316
  have w478534 : ∀ ω, w136914 C ω = w136914 B ω + w136914 X ω → E ω = Z ω := by
    intro ω hω
    have w399353 : (((C ω).val : ℤ) : ZMod Q₂) = (((B ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [w136914] using this
    simp only [E, D, w409123, v156606, w136914, Function.comp, w568087]
    rw [w399353]
    ring
  have w270793 : v780494 (fun ω => w136914 E ω ≠ w136914 Z ω) ≤ (q : ℝ) / Q := by
    refine le_trans (w357961.w075803.w110713.w344807 fun ω h => ?_) w069565
    intro hω
    apply h
    simp only [w136914] at hω ⊢
    rw [w478534 ω hω]
  obtain ⟨w094685, w423175, hq3⟩ := w745615 hQ
  have w245098 := w883580.w178017.w514595.w979577 w J₂ J₂ w504623 w512847 w094685 w270793
  have hfq := w146912 hT w423175 hq3
  have w673434 : dist (J₂.Y E ⊞₂ (w961230.Y C ⊞₂ w920562)) (J₂.Y Z ⊞₂ (w961230.Y C ⊞₂ w920562)) ≤ 20 * sc.e + 20 * (4 / sc.T) := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine w245098.trans ?_
    linarith
  rw [t1] at s2
  rw [w823203] at t2
  rw [← w874698] at w673434
  have d1 := dist_triangle (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ w920562)) (J₂.Y Z ⊞₂ (w961230.Y C ⊞₂ w920562)) (J₂.Y w409123 ⊞₂ (ζ.Y X ⊞₂ w920562))
  have d2 := dist_triangle (J₂.Y Z ⊞₂ (w961230.Y C ⊞₂ w920562)) ((J₂.Y E ⊞₂ w920562) ⊞₂ w961230.Y C)
    (J₂.Y w409123 ⊞₂ (ζ.Y X ⊞₂ w920562))
  have d3 := dist_triangle ((J₂.Y E ⊞₂ w920562) ⊞₂ w961230.Y C) ((J₂.Y D ⊞₂ w920562) ⊞₂ w961230.Y C)
    (J₂.Y w409123 ⊞₂ (ζ.Y X ⊞₂ w920562))
  have w485701 := dist_triangle ((J₂.Y D ⊞₂ w920562) ⊞₂ w961230.Y C) ((J₂.Y w409123 ⊞₂ w961230.Y C) ⊞₂ w920562)
    (J₂.Y w409123 ⊞₂ (ζ.Y X ⊞₂ w920562))
  rw [dist_comm] at w673434 w748634 t2
  have w264725 := le_trans d1 (add_le_add s1 (le_trans d2 (add_le_add w673434 (le_trans d3 (add_le_add w748634
    (le_trans w485701 (add_le_add t2 s2)))))))
  refine w264725.trans (le_of_eq ?_)
  ring

theorem w803293 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.w514595 sc Q a)
    (w952795 : w.w514595 sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (w210099 : w.w514595 sc Q₂ a)
    {ζ : w551197 w sc q b} (hζ : w464626 ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : w841544 sc) :
    Le (w549808 Q q) J.tow223076.tow889322 ζ.tow889322 (v670591 sc 1) := by
  classical
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X w611673 => ?_⟩
  have w800729 : (fun o => w549808 Q q (A o) (X o)) = v156606 A (w136914 X) := by
    funext o; simp [w549808, v156606, w136914]
  show dist (J.Y A ⊞₂ ζ.Y X) (J.Y (fun o => w549808 Q q (A o) (X o)) ⊞₂ ζ.Y X) ≤ v670591 sc 1
  rw [w800729]
  obtain ⟨w879478, -, w738180⟩ := w678941.w345026 hT w869645
  obtain ⟨-, -, w912955⟩ := w678941.w345026 hT w435889
  have w404670 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨w529600, w964087, -⟩ := w985539 hT w869645 J
  have hY : ∀ V, w529600.Y V = J.Y V := fun V => congrFun (congrArg w889322.Y w964087) V
  have w671918 : w369767 (v908891 A X) := w611673
  obtain ⟨hA, hX, w333160⟩ := w250976.1 w671918
  obtain ⟨W₀, hW, w313628⟩ := w264918 (ZMod Q₂) (Loc.v908891 hA.1 hX.1)
  obtain ⟨w696270, w181723⟩ := Indep.w381272 hA w333160 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set A' : w131897 → ZMod Q := v156606 A (w136914 X) with w469233
  have w296058 : w369767 A' := w696270
  have w792169 : Indep A' X := w181723
  have w174849 : w704569 A' (v908891 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [A', v156606, w136914, h1, h2]
  have w035883 : w704569 (v908891 A' X) (v908891 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    show (A' ω, X ω) = (A' ω', X ω')
    simp only [A', v156606, w136914, h1, h2]
  have w002037 : Indep W₀ (v908891 A' X) := Indep.mono w313628 (w063112.w656511 _) w035883
  have w582853 : Indep (v908891 W₀ A) X := (Indep.v084743 w313628 w333160).1
  have w034832 : Indep (v908891 W₀ A') X := (Indep.v084743 w002037 w792169).1
  have w712313 : Indep W₀ A := Indep.mono w313628 (w063112.w656511 _) (w063112.w918754 A X)
  have w581498 : Indep W₀ A' := Indep.mono w002037 (w063112.w656511 _) (w063112.w918754 A' X)
  have w415469 : w369767 (v908891 W₀ A) := w250976.2 ⟨hW, hA, w712313⟩
  have w147113 : w369767 (v908891 W₀ A') := w250976.2 ⟨hW, w296058, w581498⟩
  set w756613 := w851296 w.A.tow058570 W₀ with w102697
  have w000513 : w756613.v463997 = 0 := w920300.v477383.w521421 W₀ hW.1
  have w096349 : v050344 (v908891 W₀ A) w756613 := w678941.w858294 (w063112.w918754 W₀ A) (w866599 hW.1)
  have w102436 : v050344 (v908891 W₀ A') w756613 := w678941.w858294 (w063112.w918754 W₀ A') (w866599 hW.1)
  have fx : v050344 (v908891 A X) (J.Y A ⊞₂ ζ.Y X) :=
    w849039.w005887 (w678941.w858294 (w063112.w918754 A X) (J.fix A hA))
      (w678941.w858294 (w063112.w240671 A X) (ζ.fix X hX))
  have fx' : v050344 (v908891 A X) (J.Y A' ⊞₂ ζ.Y X) :=
    w849039.w005887 (w678941.w858294 w174849 (J.fix A' w296058))
      (w678941.w858294 (w063112.w240671 A X) (ζ.fix X hX))
  have w382937 : (J.Y A ⊞₂ ζ.Y X).v463997 = 0 := by rw [w560912.w115079, J.mean A hA, ζ.mean X hX]; ring
  have w404413 : (J.Y A' ⊞₂ ζ.Y X).v463997 = 0 := by rw [w560912.w115079, J.mean A' w296058, ζ.mean X hX]; ring
  have c0 := w128941 (w := w) w313628.symm w382937 w404413 fx fx' (w866599 hW.1)
  rw [← c0]
  have g1 : (J.Y A ⊞₂ ζ.Y X) ⊞₂ w756613 = (J.Y A ⊞₂ w756613) ⊞₂ ζ.Y X :=
    w458634 w582853 (J.mean A hA) w000513
      (w678941.w858294 (w063112.w240671 W₀ A) (J.fix A hA)) w096349 (ζ.fix X hX)
  have g2 : (J.Y A' ⊞₂ ζ.Y X) ⊞₂ w756613 = (J.Y A' ⊞₂ w756613) ⊞₂ ζ.Y X :=
    w458634 w034832 (J.mean A' w296058) w000513
      (w678941.w858294 (w063112.w240671 W₀ A') (J.fix A' w296058)) w102436 (ζ.fix X hX)
  rw [g1, g2]
  have hc1 := w529600.cell Q₂ hQ₂ w912955 w210099 W₀ A w415469
  have w009678 := w529600.cell Q₂ hQ₂ w912955 w210099 W₀ A' w147113
  rw [hY] at hc1 w009678
  obtain ⟨w336062, w222497⟩ := Indep.w381272 hW w313628 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z : w131897 → ZMod Q₂ := v156606 W₀ (w136914 A) with w634240
  have w617924 : w369767 Z := w336062
  have w820764 : Indep Z (v908891 A X) := w222497
  have w437781 : Indep Z X := Indep.mono w820764 (w063112.w656511 _) (w063112.w240671 A X)
  have w496863 : w369767 (v908891 Z X) := w250976.2 ⟨w617924, hX, w437781⟩
  have w194241 : w704569 Z (v908891 W₀ A) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z, v156606, w136914, h1, h2]
  obtain ⟨w562964, -⟩ := Indep.w381272 hW w002037 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z' : w131897 → ZMod Q₂ := v156606 W₀ (w136914 A') with w679782
  have w276043 : w369767 Z' := w562964
  have w802587 : w704569 Z' (v908891 W₀ A') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z', v156606, w136914, h1, h2]
  have w731638 : (w210099.Y Z ⊞₂ ζ.Y X) ⊞₂ w756613 = (w210099.Y Z ⊞₂ w756613) ⊞₂ ζ.Y X :=
    w458634 w582853 (w210099.mean Z w617924) w000513 (w678941.w858294 w194241 (w210099.fix Z w617924)) w096349 (ζ.fix X hX)
  have w969539 : (w210099.Y Z' ⊞₂ ζ.Y X) ⊞₂ w756613 = (w210099.Y Z' ⊞₂ w756613) ⊞₂ ζ.Y X :=
    w458634 w034832 (w210099.mean Z' w276043) w000513 (w678941.w858294 w802587 (w210099.fix Z' w276043)) w102436
      (ζ.fix X hX)
  have w359813 := w021718 hab w952795 w210099 (ζ := ζ) hQ w738180 hQ₂ hT w496863
  obtain ⟨w466980, -⟩ := Indep.w381272 w617924 w437781 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q₂)
  have w322258 : w369767 (v156606 Z (w136914 X)) := w466980
  have w433316 : ∀ ω, |((w136914 X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [w136914, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have w273309 : Indep A (w136914 X) := Indep.mono w333160 (w063112.w656511 _) (by
    intro ω ω' h; simp only [w136914, h])
  have w069565 := w401992 hA w273309 w433316
  have w518767 : ∀ ω, w136914 A' ω = w136914 A ω + w136914 X ω → Z' ω = v156606 Z (w136914 X) ω := by
    intro ω hω
    have w399353 : (((A' ω).val : ℤ) : ZMod Q₂) = (((A ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [w136914] using this
    simp only [Z', Z, v156606, w136914]
    rw [w399353]
    ring
  have w696890 : v780494 (fun ω => w136914 (v156606 Z (w136914 X)) ω ≠ w136914 Z' ω) ≤ (q : ℝ) / Q := by
    refine le_trans (w357961.w075803.w110713.w344807 fun ω h => ?_) w069565
    intro hω
    apply h
    simp only [w136914] at hω ⊢
    rw [w518767 ω hω]
  obtain ⟨w094685, w423175, hq3⟩ := w745615 hQ
  have w245098 := w883580.w178017.w514595.w979577 w w210099 w210099 w322258 w276043 w094685 w696890
  have hfq := w146912 hT w423175 hq3
  have e1 : dist ((J.Y A ⊞₂ w756613) ⊞₂ ζ.Y X) ((w210099.Y Z ⊞₂ w756613) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]; exact hc1
  have e2 : dist ((w210099.Y Z ⊞₂ w756613) ⊞₂ ζ.Y X) ((w210099.Y (v156606 Z (w136914 X)) ⊞₂ ζ.Y X) ⊞₂ w756613) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
    rw [← w731638]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact w359813
  have w694113 : dist ((w210099.Y (v156606 Z (w136914 X)) ⊞₂ ζ.Y X) ⊞₂ w756613) ((w210099.Y Z' ⊞₂ w756613) ⊞₂ ζ.Y X) ≤
      20 * sc.e + 20 * (4 / sc.T) := by
    rw [← w969539]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine w245098.trans ?_
    linarith
  have w033666 : dist ((w210099.Y Z' ⊞₂ w756613) ⊞₂ ζ.Y X) ((J.Y A' ⊞₂ w756613) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact w009678
  have w264725 := le_trans (dist_triangle _ _ _) (add_le_add e1 (le_trans (dist_triangle _ _ _)
    (add_le_add e2 (le_trans (dist_triangle _ _ _) (add_le_add w694113 w033666)))))
  refine w264725.trans ?_
  have hsum : 1 / sc.T + ((2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) +
      (20 * sc.e + 20 * (4 / sc.T))) + ((20 * sc.e + 20 * (4 / sc.T)) + 1 / sc.T)) =
      260 / sc.T + 114 * sc.e := by ring
  rw [hsum]
  have w921840 : 114 * sc.e ≤ 114 / sc.T := by
    have := sc.w174030
    calc 114 * sc.e ≤ 114 * (1 / sc.T) := by gcongr
      _ = 114 / sc.T := by ring
  have w621190 : 260 / sc.T + 114 / sc.T ≤ 1000 / sc.T := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) w404670.le
  have hfin := w966141 hT
  linarith

end w920300.w648824.w809118
