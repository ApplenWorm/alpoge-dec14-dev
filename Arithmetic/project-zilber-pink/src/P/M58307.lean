module
public import P.M24065
public import P.M31066
public import P.M93241
public import P.M12605

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701 w063112

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace w371279

theorem w866054 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (h : w369767 Z) : w369767 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact w063112.w523873 h e

theorem w775159 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

theorem w360908 (A : w131897 → Prop) : 0 ≤ v780494 A := by
  unfold v780494
  exact measureReal_nonneg

theorem w577046 (b : Module.Basis D ℤ O) {q : ℕ} (x : w778835 D q) (j : D) :
    b.repr (w136914 b x) j = ((x j).val : ℤ) := by
  rw [w136914, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem w597044 (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] (n : ℕ) (y : w778835 D q) :
    w154501 b (((n : ℤ) : O) * w136914 b y) ≤ n * q := by
  unfold w154501
  refine Finset.sup_le fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, w577046, smul_eq_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ZMod.val_lt _).le

end w371279

theorem w381464 (q₁ w073512 : ℕ) [NeZero q₁] [NeZero w073512] :
    ∃ (X : w131897 → w778835 D q₁) (Y : w131897 → w778835 D w073512), w369767 (v908891 X Y) ∧ Loc (v908891 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := w945056 (w778835 D q₁ × w778835 D w073512) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem w337875 (b : Module.Basis D ℤ O) {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → w778835 D q₁}
    {Y : w131897 → w778835 D w073512} (h : w369767 (v908891 X Y)) (k : O) :
    w369767 (fun o => w251105 b (X o) (k * w136914 b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := w250976.mp h
  exact (Indep.w381272 hX hXY fun y => Equiv.addRight (w909024 b q₁ (k * w136914 b y))).1

theorem w277766 (b : Module.Basis D ℤ O) {q₁ w073512 : ℕ} {X : w131897 → w778835 D q₁} {Y : w131897 → w778835 D w073512}
    (h : Loc (v908891 X Y)) (k : O) :
    Loc (fun o => w136914 b (w251105 b (X o) (k * w136914 b (Y o)))) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun x y hxy => ?_⟩
  have he := hI hxy
  simp only [v908891, Prod.mk.injEq] at he
  simp only [he.1, he.2]

theorem w453658 (b : Module.Basis D ℤ O) {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512]
    {X : w131897 → w778835 D q₁} {Y : w131897 → w778835 D w073512} (hXY : w369767 (v908891 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (w904298 : m ≤ w073512) :
    ∃ E₆ E' : w131897 → ZMod m, w369767 (v908891 E₆ E') ∧
      Indep E' (v908891 (fun o => w136914 b (w251105 b (X o) (6 * w136914 b (Y o)))) E₆) ∧
      v780494 (fun ω => E₆ ω ≠ ρ (w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      v780494 (fun ω => E' ω ≠ ρ (w136914 b (Y ω))) ≤ (m : ℝ) / w073512 := by
  classical
  obtain ⟨hX, hY, w157515⟩ := w250976.mp hXY
  set Z : w131897 → w778835 D q₁ := fun o => w251105 b (X o) (6 * w136914 b (Y o)) with w508491
  have w512847 : w369767 Z ∧ Indep Z Y := Indep.w381272 hX w157515 fun y => Equiv.addRight (w909024 b q₁ (6 * w136914 b y))
  obtain ⟨Θ, _, _, _, E, Q, dec, -, w554030, w089491, hind, w032394⟩ :=
    w577091 (σ := Unit) b ρ hρ (q := fun _ => q₁) (X := fun _ => Z)
      (w371279.w866054 w512847.1) hY.1 (w512847.2.mono (fun ω ω' e => funext fun _ => e) (w063112.w656511 Y))
      (fun _ => hm₁)
  have w529637 : w369767 (E ()) := by
    have h1 := w063112.w523873 w089491 (Equiv.funUnique Unit (ZMod m × Θ ()))
    exact (w250976.mp h1).1
  have hYW : Indep Y (v908891 Z (E ())) := by
    refine hind.symm.mono (w063112.w656511 Y) ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrFun e.1 ()) (congrFun e.2.1 ())
  obtain ⟨w223361, _, _, _, E', Q', w952105, -, w813456, w950780, w105903, w476890⟩ :=
    w577091 (σ := Unit) b ρ hρ (q := fun _ => w073512) (X := fun _ => Y)
      (w371279.w866054 hY) (w512847.1.1.v908891 w529637.1)
      (hYW.mono (fun ω ω' e => funext fun _ => e) (w063112.w656511 _)) (fun _ => w904298)
  have w745764 : w369767 (E' ()) := by
    have h1 := w063112.w523873 w950780 (Equiv.funUnique Unit (ZMod m × w223361 ()))
    exact (w250976.mp h1).1
  have w767909 : w704569 (E' ()) (fun o => ((fun _ : Unit => Y o), (fun α => E' α o), (fun α => Q' α o))) := by
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact congrFun e.2.1 ()
  have w787423 : Indep (E' ()) (v908891 (fun o => w136914 b (Z o)) (E ())) := by
    refine w105903.mono w767909 ?_
    intro ω ω' e
    simp only [v908891, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1], e.2⟩
  have w458281 : Indep (E ()) (E' ()) :=
    (w105903.mono w767909 (w063112.w240671 Z (E ()))).symm
  refine ⟨E (), E' (), w250976.mpr ⟨w529637, w745764, w458281⟩, w787423, ?_, ?_⟩
  · refine le_trans (w371279.w775159 (B := fun o => Z o ≠ dec () (E () o, Q () o)) fun ω h he => h ?_) (w032394 ())
    show E () ω = ρ (w136914 b (Z ω))
    rw [he, w554030]
  · refine le_trans (w371279.w775159 (B := fun o => Y o ≠ w952105 () (E' () o, Q' () o)) fun ω h he => h ?_) (w476890 ())
    rw [he, w813456]

theorem w577176 (b : Module.Basis D ℤ O) {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512]
    {X : w131897 → w778835 D q₁} {Y : w131897 → w778835 D w073512} (hXY : w369767 (v908891 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : w131897 → ZMod m} (v : ℕ) (w573381 : v ≤ 6) :
    v780494 (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠
             ρ (w136914 b (w251105 b (X ω) (((v : ℤ) : O) * w136914 b (Y ω))))) ≤
      v780494 (fun ω => E₆ ω ≠ ρ (w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω))))) +
        v780494 (fun ω => E' ω ≠ ρ (w136914 b (Y ω))) + 12 * Fintype.card D * (w073512 : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, w157515⟩ := w250976.mp hXY
  have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have wrap : ∀ n : ℕ, n ≤ 6 → v780494 (fun ω => w136914 b (w251105 b (X ω) (((n : ℤ) : O) * w136914 b (Y ω))) ≠
      w136914 b (X ω) + ((n : ℤ) : O) * w136914 b (Y ω)) ≤ 6 * Fintype.card D * (w073512 : ℝ) / q₁ := by
    intro n hn
    refine (w155340 b hX (t := fun ω => ((n : ℤ) : O) * w136914 b (Y ω))
      (w157515.mono (w063112.w656511 X) fun ω ω' e => by simp only [e]) (B := n * w073512)
      fun ω => w371279.w597044 b n (Y ω)).trans ?_
    rw [div_le_div_iff_of_pos_right hq]
    push_cast
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ (Fintype.card D : ℝ) * w073512 := by positivity
    nlinarith
  have w911673 : (((6 : ℕ) : ℤ) : O) = 6 := by norm_num
  have w231367 := wrap 6 le_rfl
  simp only [w911673] at w231367
  have w454046 := wrap v w573381
  have key : ∀ ω, ¬(E₆ ω ≠ ρ (w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω)))) ∨ E' ω ≠ ρ (w136914 b (Y ω))) →
      ¬(w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω))) ≠ w136914 b (X ω) + 6 * w136914 b (Y ω) ∨
        w136914 b (w251105 b (X ω) (((v : ℤ) : O) * w136914 b (Y ω))) ≠ w136914 b (X ω) + ((v : ℤ) : O) * w136914 b (Y ω)) →
      ¬(E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ ρ (w136914 b (w251105 b (X ω) (((v : ℤ) : O) * w136914 b (Y ω))))) := by
    intro ω hBC hW
    push_neg at hBC hW ⊢
    rw [hW.2, hBC.1, hW.1, hBC.2]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [Nat.cast_sub w573381]
    push_cast
    ring
  have h1 := w357961.w080701.v724198.w268309 key
  have h2 := w357961.w080701.v724198.w268309
    (A := fun ω => E₆ ω ≠ ρ (w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω)))) ∨ E' ω ≠ ρ (w136914 b (Y ω)))
    (B := fun ω => E₆ ω ≠ ρ (w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω)))))
    (C := fun ω => E' ω ≠ ρ (w136914 b (Y ω))) fun ω hb hc h => h.elim hb hc
  have h3 := w357961.w080701.v724198.w268309
    (A := fun ω => w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω))) ≠ w136914 b (X ω) + 6 * w136914 b (Y ω) ∨
        w136914 b (w251105 b (X ω) (((v : ℤ) : O) * w136914 b (Y ω))) ≠ w136914 b (X ω) + ((v : ℤ) : O) * w136914 b (Y ω))
    (B := fun ω => w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω))) ≠ w136914 b (X ω) + 6 * w136914 b (Y ω))
    (C := fun ω => w136914 b (w251105 b (X ω) (((v : ℤ) : O) * w136914 b (Y ω))) ≠ w136914 b (X ω) + ((v : ℤ) : O) * w136914 b (Y ω))
    fun ω hb hc h => h.elim hb hc
  have w824796 : 12 * (Fintype.card D : ℝ) * w073512 / q₁ =
      6 * Fintype.card D * (w073512 : ℝ) / q₁ + 6 * Fintype.card D * (w073512 : ℝ) / q₁ := by ring
  linarith

theorem w753626 (b : Module.Basis D ℤ O) {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512]
    {X : w131897 → w778835 D q₁} {Y : w131897 → w778835 D w073512} (hXY : w369767 (v908891 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : w131897 → ZMod m} (hE : w369767 (v908891 E₆ E')) {τ : ℝ}
    (hτ : v780494 (fun ω => E₆ ω ≠ ρ (w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω))))) +
      v780494 (fun ω => E' ω ≠ ρ (w136914 b (Y ω))) + 12 * Fintype.card D * (w073512 : ℝ) / q₁ ≤ τ) (v : ℕ) (w573381 : v ≤ 6) :
    w006034 ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => w136914 b (w251105 b (X ω) (((v : ℤ) : O) * w136914 b (Y ω)))) := by
  obtain ⟨w911673, -, w458281⟩ := w250976.mp hE
  have hu := (Indep.w381272 w911673 w458281 fun e => Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1
  exact ⟨w371279.w866054 hu, fun _ => (w577176 b hXY ρ v w573381).trans hτ⟩

theorem w328990 (b : Module.Basis D ℤ O) {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512]
    {X : w131897 → w778835 D q₁} {Y : w131897 → w778835 D w073512} (hXY : w369767 (v908891 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : w131897 → ZMod ((P : ℕ) ^ 1)} (hE : w369767 (v908891 E₆ E'))
    (hind : Indep E' (v908891 (fun o => w136914 b (w251105 b (X o) (6 * w136914 b (Y o)))) E₆)) {τ : ℝ}
    (hτ : v780494 (fun ω => E₆ ω ≠ ρ (w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω))))) +
      v780494 (fun ω => E' ω ≠ ρ (w136914 b (Y ω))) + 12 * Fintype.card D * (w073512 : ℝ) / q₁ ≤ τ) :
    w006034 ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => w136914 b (w251105 b (X ω) (6 * w136914 b (Y ω))))
          (fun (_ : Unit) ω => w136914 b (w251105 b (X ω) ((((2 : ℕ) : ℤ) : O) * w136914 b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (v908891 (fun o (_ : Unit) => w136914 b (w251105 b (X o) (6 * w136914 b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
  have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4
  set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with hu
  have w265392 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := by
    rw [hu, ZMod.coe_unitOfCoprime]
    norm_num
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, c⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← w265392, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← w265392, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have w035851 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (v908891 E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [w035851]
    exact w063112.w523873 hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := w371279.w360908 (fun ω => E' ω ≠ ρ (w136914 b (Y ω)))
      have h2 : (0 : ℝ) ≤ 12 * Fintype.card D * (w073512 : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (w577176 b hXY ρ (E₆ := E₆) (E' := E') 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      have h42 : (((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1))) = 4 := by norm_num
      rw [h42] at h
      exact h
  ·
    obtain ⟨-, h', -⟩ := w250976.mp hE
    have w800729 := (Indep.w381272 h' hind fun w => (Units.mulLeft u).trans (Equiv.subLeft w.2)).2
    refine w800729.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [Equiv.trans_apply, Units.mulLeft_apply, Equiv.subLeft_apply, w265392] at h
      exact h
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem w612531 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {m : ℕ}
    [NeZero m] {f : O → ZMod m} {τ : ℝ} {E : σ → w131897 → ZMod m} {E' : σ' → w131897 → ZMod m}
    {V : σ → w131897 → O} {V' : σ' → w131897 → O} (h : w006034 f τ (Sum.elim E E') (Sum.elim V V')) :
    w006034 f τ E V :=
  ⟨w051669 (i := Sum.inl) Sum.inl_injective h.1, fun α => h.2 (Sum.inl α)⟩

theorem w309963 (b : Module.Basis D ℤ O) {q₀ q' : ℕ} [NeZero q₀] [NeZero q']
    {X : w131897 → w778835 D q₀} {Y : w131897 → w778835 D q'} (h : w369767 (v908891 X Y)) (k : O) :
    ∃ g : w328301, w205776 g X = (fun o => w251105 b (X o) (-k * w136914 b (Y o))) ∧ w205776 g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := w250976.mp h
  obtain ⟨g, hg, w101366⟩ := w707265 hX hXY fun y => Equiv.addRight (w909024 b q₀ (-k * w136914 b y))
  exact ⟨g, hg, w101366⟩

end w883580.Field
