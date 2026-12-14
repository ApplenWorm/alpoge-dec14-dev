module

public import P.M24752
public import P.M89781
public import P.M81169
public import P.M68071
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w753308

open w883580 w357961 w357961.w080701 w903466

def w066216 (N s : ℕ) [NeZero N] [NeZero s] : ZMod (N * s) ≃ ZMod s × ZMod N where
  toFun x := (((x.val / N : ℕ) : ZMod s), ((x.val % N : ℕ) : ZMod N))
  invFun p := ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s))
  left_inv x := by
    have hN : 0 < N := NeZero.pos N
    have hx : x.val < N * s := ZMod.val_lt x
    show ((N * ((x.val / N : ℕ) : ZMod s).val + ((x.val % N : ℕ) : ZMod N).val : ℕ) : ZMod (N * s)) = x
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hx), ZMod.val_natCast_of_lt (Nat.mod_lt _ hN),
      Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have hN : 0 < N := NeZero.pos N
    have h1 : p.1.val < s := ZMod.val_lt p.1
    have h2 : p.2.val < N := ZMod.val_lt p.2
    have hlt : N * p.1.val + p.2.val < N * s :=
      calc N * p.1.val + p.2.val < N * p.1.val + N := Nat.add_lt_add_left h2 _
        _ = N * (p.1.val + 1) := by ring
        _ ≤ N * s := Nat.mul_le_mul_left _ h1
    have w573381 : ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val = N * p.1.val + p.2.val :=
      ZMod.val_natCast_of_lt hlt
    have hd : (N * p.1.val + p.2.val) / N = p.1.val := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt h2, add_zero]
    have hm : (N * p.1.val + p.2.val) % N = p.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    show (((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val / N : ℕ) : ZMod s),
      ((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val % N : ℕ) : ZMod N)) = p
    rw [w573381, hd, hm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem w077052 (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (w066216 N s x).1.val = x.val / N :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt x))

theorem w903468 (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (w066216 N s x).2.val = x.val % N :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N))

def w154686 (N s Q Q₂ : ℕ) [NeZero N] [NeZero s] :
    (ZMod Q × ZMod (N * s)) × ZMod Q₂ ≃ (ZMod Q × ZMod s) × (ZMod Q₂ × ZMod N) where
  toFun p := ((p.1.1, (w066216 N s p.1.2).1), (p.2, (w066216 N s p.1.2).2))
  invFun q := ((q.1.1, (w066216 N s).symm (q.1.2, q.2.2)), q.2.1)
  left_inv p := by simp
  right_inv q := by simp

theorem w350169 {R : Type} [CommRing R] (Q b a r : ℕ) (hb : b < Q) (hx : a + r < Q) :
    ((((b + (a + r)) % Q : ℕ)) : R) - (r : R) +
        (bif decide (b + a < Q ∧ Q ≤ b + a + r) then (Q : R) else 0) =
      ((b + a : ℕ) : R) - bif decide (Q ≤ b + a) then (Q : R) else 0 := by
  by_cases h1 : Q ≤ b + a
  · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
    rw [h2, decide_eq_false h3, decide_eq_true h1, cond_false, cond_true, Nat.cast_sub (by omega)]
    push_cast; ring
  · by_cases h3 : Q ≤ b + a + r
    · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h4 : b + a < Q ∧ Q ≤ b + a + r := ⟨by omega, h3⟩
      rw [h2, decide_eq_true h4, decide_eq_false h1, cond_false, cond_true, Nat.cast_sub (by omega)]
      push_cast; ring
    · have h4 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
      rw [Nat.mod_eq_of_lt (by omega), decide_eq_false h4, decide_eq_false h1, cond_false]
      push_cast; ring

theorem w664886 (N : ℕ) [NeZero N] {Q s : ℕ} [NeZero Q] [NeZero s] {B : w131897 → ZMod Q}
    {X : w131897 → ZMod (N * s)} (h : w369767 (v908891 B X)) :
    v780494 (fun ω => (B ω).val + N * ((X ω).val / N) < Q ∧ Q ≤ (B ω).val + (X ω).val) ≤ (N : ℝ) / Q := by
  classical
  refine (w063112.w134808 h (fun z : ZMod Q × ZMod (N * s) =>
    z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val)).trans_le ?_
  rw [w932335.v780494, Fintype.card_prod, ZMod.card, ZMod.card]
  have hN : 0 < N := NeZero.pos N
  have hcard : ∀ inst : DecidablePred (fun z : ZMod Q × ZMod (N * s) =>
      z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val),
      (@Finset.filter _ _ inst Finset.univ).card ≤ (N * s) * N := by
    intro inst
    calc _ ≤ ((Finset.univ : Finset (ZMod (N * s))) ×ˢ Finset.range N).card := by
          refine Finset.card_le_card_of_injOn (fun z => (z.2, z.1.val + z.2.val - Q)) ?_ ?_
          · intro z hz
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
            have hd := Nat.div_add_mod z.2.val N
            have hr := Nat.mod_lt z.2.val hN
            simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ,
              Set.mem_Iio, true_and]
            omega
          · intro z hz z' hz' w808970
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
            simp only [Prod.mk.injEq] at w808970
            obtain ⟨h2, h1⟩ := w808970
            rw [h2] at h1 hz
            have : z.1.val = z'.1.val := by omega
            exact Prod.ext (ZMod.val_injective _ this) h2
      _ = (N * s) * N := by simp [Finset.card_product]
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hpos : (0 : ℝ) < ((Q * (N * s) : ℕ) : ℝ) := by
    have : 0 < Q * (N * s) := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos hQ]
  calc _ ≤ ((N * s * N : ℕ) : ℝ) * Q := by gcongr; exact hcard _
    _ = _ := by push_cast; ring

theorem w286699 {e : w131897 → Bool} (he : Loc e) : H e = Real.binEntropy (v780494 fun ω => e ω = true) := by
  have hs := w063112.w710407 he (s := Finset.univ) (fun _ => Finset.mem_univ _)
  rw [Fintype.sum_bool] at hs
  rw [H, finsum_eq_sum_of_fintype, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← hs, add_sub_cancel_left]

theorem w486201 {K : Type} [Field K] (W : w058570 K) {Γ Δ : Type} [AddGroup Δ] (P : w131897 → Γ)
    (B₂ : w131897 → Δ) (g : Γ → Δ) : w851296 W (v908891 P B₂) = w851296 W (v908891 P fun o => B₂ o + g (P o)) := by
  refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω + g (P ω) = B₂ ω' + g (P ω') := congrArg Prod.snd h
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω = B₂ ω' := congrArg Prod.snd h
    exact Prod.ext h1 (show B₂ ω + g (P ω) = B₂ ω' + g (P ω') by rw [h1, h2])

theorem w100226 {K : Type} [Field K] (W : w058570 K) {Γ Δ Θ : Type} [AddGroup Δ]
    {P : w131897 → Γ} {M M' : w131897 → Δ} {e : w131897 → Θ} (hP : Loc P) (hM : Loc M) (he : Loc e) (c : Θ → Δ)
    (h : ∀ o, M' o = M o + c (e o)) :
    dist (w851296 W (v908891 P M')) (w851296 W (v908891 P M)) ≤ 2 * √(H e) := by
  have hM' : Loc M' := (hM.v908891 he).w966344 fun ω ω' h' => by
    have h1 : M ω = M ω' := congrArg Prod.fst h'
    have h2 : e ω = e ω' := congrArg Prod.snd h'
    rw [h ω, h ω', h1, h2]
  have hA : Loc (v908891 P M') := hP.v908891 hM'
  have hA' : Loc (v908891 P M) := hP.v908891 hM
  have f1 : w704569 (v908891 (v908891 P M') (v908891 P M)) (v908891 (v908891 P M) e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M ω = M ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h ω, h ω', h1, h2, h3]
  have f2 : w704569 (v908891 (v908891 P M') (v908891 P M)) (v908891 (v908891 P M') e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M' ω = M' ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    have h4 : M ω = M ω' := by
      rw [eq_sub_of_add_eq (h ω).symm, eq_sub_of_add_eq (h ω').symm, h2, h3]
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h1, h2, h4]
  have e1 : H (v908891 (v908891 P M') (v908891 P M)) - H (v908891 P M) ≤ H e := by
    have := w899499 (hA'.v908891 he) f1
    have := w011795 hA' he
    linarith
  have e2 : H (v908891 (v908891 P M') (v908891 P M)) - H (v908891 P M') ≤ H e := by
    have := w899499 (hA.v908891 he) f2
    have := w011795 hA he
    linarith
  calc dist (w851296 W (v908891 P M')) (w851296 W (v908891 P M))
      ≤ √(H (v908891 (v908891 P M') (v908891 P M)) - H (v908891 P M)) +
          √(H (v908891 (v908891 P M') (v908891 P M)) - H (v908891 P M')) := w626059 hA hA'
    _ ≤ √(H e) + √(H e) := add_le_add (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2)
    _ = 2 * √(H e) := by ring

theorem w331717 (w : w883580.w178017) {q₀ m s Q Q₂ : ℕ} [NeZero q₀] [NeZero s] [NeZero Q] [NeZero Q₂]
    (w071167 : q₀ ^ m * s ≤ Q) (h2 : 2 * q₀ ^ m ≤ Q)
    {B : w131897 → ZMod Q} {X : w131897 → ZMod (q₀ ^ m * s)} {B₂ : w131897 → ZMod Q₂}
    (hu : w369767 (v908891 (v908891 B X) B₂)) (U : w131897 → ZMod s) (hU : ∀ o, (U o).val = (X o).val / q₀ ^ m)
    (X₀ : w131897 → ZMod (q₀ ^ m)) (w640087 : ∀ o, (X₀ o).val = (X o).val % q₀ ^ m) :
    ∃ M : w131897 → ZMod Q₂, w369767 (v908891 M X₀) ∧
      (∀ o, B₂ o + ((v156606 B (w136914 X) o).val : ZMod Q₂) = M o + ((X₀ o).val : ZMod Q₂)) ∧
      ∀ y : w.A.M.F, v050344 (fun o => B₂ o + ((v156606 B (w136914 X) o).val : ZMod Q₂)) y →
        w530770 y (w851296 w.A.tow058570 (v908891 (v908891 B U) B₂)) ≤
          w530770 y (w851296 w.A.tow058570 M) + 2 * w225675 y * Real.sqrt (Real.binEntropy ((q₀ ^ m : ℕ) / (Q : ℝ))) := by
  classical
  obtain ⟨hBX, hB₂, hi⟩ := w250976.mp hu
  set L : w131897 → ZMod Q₂ := fun o => B₂ o + ((v156606 B (w136914 X) o).val : ZMod Q₂) with w842274
  have hL : w369767 L ∧ Indep L (v908891 B X) :=
    Indep.w381272 hB₂ hi.symm fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight (((z.1 + (((z.2.val : ℤ)) : ZMod Q)).val : ZMod Q₂))
  have hUX : ∀ o, w066216 (q₀ ^ m) s (X o) = (U o, X₀ o) := fun o =>
    Prod.ext (ZMod.val_injective _ ((w077052 _ _ _).trans (hU o).symm))
      (ZMod.val_injective _ ((w903468 _ _ _).trans (w640087 o).symm))
  have hsplit : w369767 (v908891 (v908891 B U) (v908891 L X₀)) := by
    have h := w063112.w523873 (w250976.mpr ⟨hBX, hL.1, hL.2.symm⟩)
      (w154686 (q₀ ^ m) s Q Q₂)
    have he : (fun ω => w154686 (q₀ ^ m) s Q Q₂ (v908891 (v908891 B X) L ω)) = v908891 (v908891 B U) (v908891 L X₀) := by
      funext o
      show ((B o, (w066216 (q₀ ^ m) s (X o)).1), (L o, (w066216 (q₀ ^ m) s (X o)).2)) = _
      rw [hUX o]
    rw [he] at h
    exact h
  obtain ⟨w873894, w898405, hind⟩ := w250976.mp hsplit
  obtain ⟨w161208, w835569, w279851⟩ := w250976.mp w898405
  set M : w131897 → ZMod Q₂ := fun o => L o - ((X₀ o).val : ZMod Q₂) with w357003
  have w873647 : w369767 M ∧ Indep M X₀ :=
    Indep.w381272 w161208 w279851 fun r : ZMod (q₀ ^ m) => Equiv.subRight ((r.val : ℕ) : ZMod Q₂)
  have w400271 : w704569 M (v908891 L X₀) :=
    w063112.w733382 (v908891 L X₀) fun z => z.1 - ((z.2.val : ℕ) : ZMod Q₂)
  refine ⟨M, w250976.mpr ⟨w873647.1, w835569, w873647.2⟩, fun o => (sub_add_cancel (L o) _).symm, ?_⟩
  intro y hy
  set g : ZMod Q × ZMod s → ZMod Q₂ := fun p =>
    ((p.1.val + q₀ ^ m * p.2.val : ℕ) : ZMod Q₂) -
      bif decide (Q ≤ p.1.val + q₀ ^ m * p.2.val) then (Q : ZMod Q₂) else 0 with w799495
  set c : Bool → ZMod Q₂ := fun b => bif b then (Q : ZMod Q₂) else 0 with w839225
  set e : w131897 → Bool := fun o => decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
    Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) with w768611
  have hx : ∀ o, q₀ ^ m * (U o).val + (X₀ o).val = (X o).val := fun o => by
    rw [hU o, w640087 o]; exact Nat.div_add_mod _ _
  have w432643 : ∀ o, (fun o => B₂ o + g (v908891 B U o)) o = M o + c (e o) := by
    intro o
    have w702711 : (X o).val < Q := lt_of_lt_of_le (ZMod.val_lt _) w071167
    have hs : (v156606 B (w136914 X) o).val = ((B o).val + (q₀ ^ m * (U o).val + (X₀ o).val)) % Q := by
      rw [hx o]
      show (B o + (((X o).val : ℤ) : ZMod Q)).val = _
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt w702711]
    have key := w350169 (R := ZMod Q₂) Q (B o).val (q₀ ^ m * (U o).val) (X₀ o).val (ZMod.val_lt _)
      (by rw [hx o]; exact w702711)
    show B₂ o + ((((B o).val + q₀ ^ m * (U o).val : ℕ) : ZMod Q₂) -
        bif decide (Q ≤ (B o).val + q₀ ^ m * (U o).val) then (Q : ZMod Q₂) else 0) =
      B₂ o + (((v156606 B (w136914 X) o).val : ℕ) : ZMod Q₂) - ((X₀ o).val : ZMod Q₂) +
        bif decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
          Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) then (Q : ZMod Q₂) else 0
    rw [hs]
    linear_combination (-1 : ZMod Q₂) * key
  have w649725 : Loc e := (w873894.1.v908891 w835569.1).w966344 (w063112.w733382 (v908891 (v908891 B U) X₀)
    fun z => decide (z.1.1.val + q₀ ^ m * z.1.2.val < Q ∧ Q ≤ z.1.1.val + q₀ ^ m * z.1.2.val + z.2.val))
  have hdist := w100226 w.A.tow058570 (M' := fun o => B₂ o + g (v908891 B U o)) w873894.1 w873647.1.1
    w649725 c w432643
  have hpr : v780494 (fun ω => e ω = true) ≤ ((q₀ ^ m : ℕ) : ℝ) / Q := by
    refine le_of_eq_of_le ?_ (w664886 (q₀ ^ m) hBX)
    refine w063112.w262259 fun ω => ?_
    simp only [w768611, decide_eq_true_eq]
    rw [← hU ω, ← hx ω]
    constructor <;> intro h <;> omega
  have w068227 : ((q₀ ^ m : ℕ) : ℝ) / Q ≤ 2⁻¹ := by
    have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
    rw [div_le_iff₀ hQ]
    have : ((2 * q₀ ^ m : ℕ) : ℝ) ≤ Q := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  have hp0 : 0 ≤ v780494 (fun ω => e ω = true) := w063112.w814336 _
  have hH : H e ≤ Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q) := by
    rw [w286699 w649725]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hpr.trans w068227⟩ ⟨hp0.trans hpr, w068227⟩ hpr
  have w105903 : Indep (v908891 B U) M := hind.mono (w063112.w656511 _) w400271
  have w046396 : w530770 y (w851296 w.A.tow058570 (v908891 (v908891 B U) M)) = w530770 y (w851296 w.A.tow058570 M) := by
    rw [(w878789 (W := w.A.tow058570) w105903).1, w044525,
      w368836.w627729 hind (w386961 w873894.1) (w866599 w873894.1) ((w866599 w873647.1.1).mono w400271)
        (hy.mono (w063112.w918754 L X₀)), w044525]
  have habs := w366186 y (w851296 w.A.tow058570 (v908891 (v908891 B U) fun o => B₂ o + g (v908891 B U o)))
    (w851296 w.A.tow058570 (v908891 (v908891 B U) M))
  have hsq : √(H e) ≤ √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) := Real.sqrt_le_sqrt hH
  have hn := w603083 y
  have h3 : w225675 y * dist (w851296 w.A.tow058570 (v908891 (v908891 B U) fun o => B₂ o + g (v908891 B U o)))
      (w851296 w.A.tow058570 (v908891 (v908891 B U) M)) ≤
      2 * w225675 y * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) :=
    calc _ ≤ w225675 y * (2 * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q))) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hn
      _ = _ := by ring
  rw [w486201 w.A.tow058570 (v908891 B U) B₂ g]
  have h1 := (abs_le.mp habs).2
  linarith

end w920300.v476208.w753308
