module

public import P.M62159
public import P.M98568
import P.M30674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

variable {Γ Δ : Type}

def w136914 {q : ℕ} (X : w131897 → ZMod q) : w131897 → ℤ := fun ω => ((X ω).val : ℤ)
def w398963 (m : ℕ) (V : w131897 → ℤ) : w131897 → ZMod m := fun ω => (V ω : ZMod m)
def v156606 {q : ℕ} (X : w131897 → ZMod q) (V : w131897 → ℤ) : w131897 → ZMod q := fun ω => X ω + (V ω : ZMod q)
def w648824 (s : Sc) {m : ℕ} [NeZero m] (E : w131897 → ZMod m) (V : w131897 → ℤ) : Prop :=
  w369767 E ∧ v780494 (fun ω => E ω ≠ w398963 m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def w323743 (s : Sc) (n C₀ : ℕ) (V : w131897 → ℤ) : Prop := Loc V ∧ ∀ p : w353565 C₀ s.J,
  ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w369767 E ∧ v780494 (fun ω => E ω ≠ w398963 _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def v322820 (J z : ℝ) (L : w131897 → ℤ) : Prop :=
  ∃ I, v973332.w662836 (Setoid.ker L) I ∧ ∀ A : Set ℤ, |w631387 I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def v339805 (z : ℝ) (l : ℕ) : w131897 → ℤ :=
  fun ω => w136914 (v724479 (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def w876262 (z : ℝ) (l : ℕ) : v642603 := v558972 (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  w688841 : ℕ
  w369714 : ℕ
  ne : v558972 q w688841 ≠ v558972 q' w369714
  g : ℕ → w328301
  g_add : ∀ v v', g (v + v') = g v * g v'
  w876644 : ∀ v, Renaming (g v).1 {v558972 q w688841, v558972 q' w369714}
  w315688 : ∀ v : ℕ, w205776 (g v) (v724479 q w688841) = v156606 (v724479 q w688841) fun ω => v * w136914 (v724479 q' w369714) ω
  w188252 : ∀ v, w205776 (g v) (v724479 q' w369714) = v724479 q' w369714
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : w131897 → ZMod q := v724479 q B.w688841
abbrev Y : w131897 → ZMod q' := v724479 q' B.w369714
abbrev I : Finset v642603 := {v558972 q B.w688841, v558972 q' B.w369714}
theorem w405995 [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : w369767 (v908891 B.X B.Y) := by
  exact w250976.2 ⟨v724198.w333730 h _, v724198.w333730 h' _, v724198.w545128 B.ne⟩
theorem w945478 (h : 2 ≤ q) (h' : 2 ≤ q') :
    w704569 (v908891 B.X B.Y) (w886509 B.I) ∧ w704569 (w886509 B.I) (v908891 B.X B.Y) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact Prod.ext
      (congrArg (fun x => (Fin.val x : ZMod q)) (congrFun e ⟨_, Finset.mem_insert_self _ _⟩))
      (congrArg (fun x => (Fin.val x : ZMod q'))
        (congrFun e ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (v724198.w185648 h B.w688841).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (v724198.w185648 h' B.w369714).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem w060629 {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {w688841 w369714 : ℕ} (ne : v558972 q w688841 ≠ v558972 q' w369714) :
    ∃ B : Box q q', B.w688841 = w688841 ∧ B.w369714 = w369714 := by
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨⟨w688841, w369714, ne, fun v => v724198.w347050 h ne v,
    fun v v' => by rw [Nat.cast_add, v724198.w754563], fun v => v724198.w443384 h ne v,
    fun v => v724198.w937109 h ne v, fun v => v724198.w375178 h ne v⟩, rfl, rfl⟩
theorem w112164 (q : ℕ) (I : Finset v642603) : ∃ l, v558972 q l ∉ I := by
  exact (Infinite.exists_notMem_finset (I.image Prod.snd)).imp fun l hl h =>
    hl (Finset.mem_image_of_mem Prod.snd h)
theorem w542097 (q l : ℕ) :
    DependsOn (v724479 q l) (({v558972 q l} : Finset v642603) : Set v642603) := by
  exact v724198.w542097 q l
theorem w025352 (q l : ℕ) (I : Finset v642603) :
    ∃ (g : w328301) (l' : ℕ), v558972 q l' ∉ I ∧ w205776 g (v724479 q l) = v724479 q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := w070184 {v558972 q l} I
  have hm : w066047 τ (v558972 q l) ∈ I' := hI ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd hm (Finset.mem_union_right _ h),
    funext fun ω => ?_⟩
  show ((g.1.symm ω (v558972 q l) : ℕ) : ZMod q) = _
  rw [hg]
  rfl
theorem w445814 [Fintype Γ] {Z : w131897 → Δ} {V E₀ : w131897 → Γ} (hV : Loc V) (h₀ : w369767 E₀)
    (hi : Indep E₀ Z)
    (I : Finset v642603) : ∃ (E : w131897 → Γ) (U : Finset v642603), Disjoint I U ∧ w369767 E ∧ Indep E Z ∧
      v780494 (fun ω => E ω ≠ V ω) ≤ v780494 (fun ω => E₀ ω ≠ V ω) ∧ w704569 E (v908891 (v908891 Z V) (w886509 U)) := by
  exact v724198.w445814 hV h₀ hi I
theorem w648824.w205776 {s : Sc} {m : ℕ} [NeZero m] {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w648824 s E V)
    (hV : Loc V) (g : w328301) :
    w648824 s (w205776 g E) (w205776 g V) := by
  exact ⟨h.1.w205776 g, (w428642 g (A := fun ω => E ω ≠ w398963 m V ω)
    (v724198.w863886 h.1.1 (hV.comp _) Ne)).trans_le h.2⟩
theorem w401992 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X) (hi : Indep X V)
    {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : v780494 (fun ω => w136914 (v156606 X V) ω ≠ w136914 X ω + V ω) ≤ m / q := by
  exact v724198.w401992 hX hi hm
theorem w528022 {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : w131897 → ZMod q} {Z : w131897 → Δ}
    (hX : w369767 X) (hi : Indep X Z) : ∃ (E : w131897 → ZMod m) (Q : w131897 → Fin (q / m)), w369767 (v908891 E Q) ∧
      Indep (v908891 E Q) Z ∧
      v780494 (fun ω => w136914 X ω ≠ w136914 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hi', hτ⟩ := v724198.w480219 (m := m) rfl hX hi
  let e := (Equiv.refl (ZMod m)).prodCongr (v724198.w532904 (q / m)).symm
  exact ⟨E, fun ω => (v724198.w532904 _).symm (K ω), hE.comp (w546029 e),
    v724198.w838602 hi' fun _ _ h => congrArg e h, hτ⟩
private theorem w172689 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, s.J ^ 20 ≤ s.v929462 n C₀ ∧
    ∀ p : w353565 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.v929462 n C₀ := by
  filter_upwards [w537993 n h, w163605 1] with s hs w513829
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) w513829]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem w358252 {J a q : ℝ} (w513829 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have w754179 : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) w513829 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left w754179 ha]
private theorem w300440 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (q : ℕ) [NeZero q]
    (X : w131897 → ZMod q)
    (c : ℤ), s.v929462 n C₀ ≤ q → w369767 X → ∀ p : w353565 C₀ s.J, ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w369767 E ∧
      v780494 (fun ω => E ω ≠ w398963 _ (fun ω => w136914 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [w172689 n h, w163605 2] with s hb w513829 q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := w358252 w513829 m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := v724198.w242266 (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (v724198.w873154 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (w546029 (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (v724198.w262259 fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [w398963, w136914, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]
theorem w742222 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (q : ℕ) [NeZero q]
    (X : w131897 → ZMod q),
    s.v929462 n C₀ ≤ q → w369767 X → w323743 s n C₀ (w136914 X) := by
  filter_upwards [w300440 n h, w163605 0] with s hs w513829 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (by linarith [pow_nonneg (inv_nonneg.2 w513829) 5])⟩
theorem w323743.hat : ∀ᶠ s : Sc in v620471, ∀ {n C₀ : ℕ} {V : w131897 → ℤ}, w323743 s n C₀ V → ∀ p : w353565 C₀ s.J,
    ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w648824 s E V := by
  filter_upwards [w163605 2] with s w513829 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  exact ⟨E, hE, hτ.trans (by
    nlinarith [inv_anti₀ two_pos w513829, pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4])⟩
theorem w213420 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.w109547 c := by
  filter_upwards [w580555, w687751 3 (c * (2 * 2))] with s ⟨h2, h3, h4⟩ w513829 τ N h0 hτ hN
  have w847787 : 0 < s.J := by linarith
  have w702372 := pow_pos (by linarith : 0 < s.lam) c
  have i0 := inv_nonneg.2 w847787.le
  have w674330 : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hτ1 : τ ≤ s.J⁻¹ ^ 2 := hτ.trans (pow_le_pow_of_le_one i0 w674330 (by norm_num))
  have := v724198.w882061 h0 (hτ1.trans (pow_le_one₀ i0 w674330))
  have := Real.sqrt_le_iff.2 ⟨i0, hτ1⟩
  have := mul_le_mul_of_nonneg_right hτ1 w847787.le
  have : s.J⁻¹ ^ 2 * s.J = s.J⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ w847787.ne', mul_one]
  have : 3 * s.J⁻¹ ≤ (s.w109547 c ^ 2) ^ 2 := by
    rw [Sc.w109547, ← pow_mul, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ w847787, inv_mul_eq_div,
      le_div_iff₀ (pow_pos (by linarith) _)]
    exact w513829
  calc _ ≤ s.lam ^ c * s.w109547 c ^ 2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
        ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hN h0]⟩) w702372.le
    _ = s.w109547 c := by rw [Sc.w109547, inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ w702372.ne', one_mul]
theorem v322820.v807956 {J z : ℝ} {L : w131897 → ℤ} (h : v322820 J z L) : Loc L := by
  exact h.imp fun _ h => w736670.2 h.1
open Classical in
private theorem w957314 {J z : ℝ} {L : w131897 → ℤ} : v322820 J z L ↔ Loc L ∧
    ∀ A : Set ℤ, |v780494 (fun ω => L ω ∈ A) -
      𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have e : ∀ A : Set ℤ, (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1) = 𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
        if a ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Int.card_Icc,
      ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    congr 1
    norm_cast
    omega
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, w736670.2 hI⟩, fun A => ?_⟩
    rw [← e, w432888 fun _ _ e' => congrArg (· ∈ A) (w736670.2 hI e')]
    exact h A
  · rintro ⟨⟨I, hI⟩, h⟩
    refine ⟨I, w736670.1 hI, fun A => ?_⟩
    rw [e, ← w432888 fun _ _ e' => congrArg (· ∈ A) (hI e')]
    exact h A
private theorem w366709 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega
open Classical in
private theorem w669270 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : v780494 (fun ω => v339805 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := v724198.w333730 (w366709 hz) l
  simp only [v339805, w136914, sub_eq_add_neg]
  rw [v724198.w832242 hX (v724198.w873154 hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [v780494, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega
private theorem w373917 (z : ℝ) (l : ℕ) : Loc (v339805 z l) := by
  exact Loc.comp ⟨_, v724198.w542097 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
    (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem w355114 {J z : ℝ} (w513829 : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : v322820 J z (v339805 z l) := by
  exact w957314.2 ⟨w373917 z l, fun A => by
    rw [w669270 hz, sub_self, abs_zero]; exact pow_nonneg (inv_nonneg.2 w513829) 5⟩
set_option linter.unusedVariables false in
theorem w592819 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : w131897) : |(v339805 z l ω : ℝ)| ≤ Real.exp z := by
  have h₁ : ((v724479 (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℝ) ≤ 2 * ⌊Real.exp z⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have h₂ := Nat.floor_le (Real.exp_pos z).le
  simp only [v339805, w136914, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (v724479 (2 * ⌊Real.exp z⌋₊ + 1) l ω).val]
theorem w131669 (z : ℝ) (l : ℕ) :
    DependsOn (v339805 z l) (({w876262 z l} : Finset v642603) : Set v642603) := by
  exact fun _ _ e => congrArg (fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊)
    (v724198.w542097 _ l e)
theorem v322820.w104601 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (z : ℝ) (L : w131897 → ℤ),
    s.w637976 n C₀ ≤ z → v322820 s.J z L → w323743 s n C₀ L := by
  filter_upwards [w300440 n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := w957314.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.v929462 n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (v724479 _ 0) ⌊Real.exp z⌋₊ hq (v724198.w333730 (w366709 z0) 0) p
  exact (v724198.w642039 (v724198.w307206 ()) (V := w398963 ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := v724198.w672579 E (w398963 _ (v339805 z 0)) fun c => ((), c) ∈ A
      rw [← w669270 z0 0] at a
      rw [v724198.w841384 hE (v724198.w873154 hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [w398963, v339805, Set.mem_setOf_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩
theorem v322820.conj {J z : ℝ} {L L' : w131897 → ℤ} (h : v322820 J z L) (h' : v322820 J z L') :
    ∃ g : w328301, v780494 (fun ω => w205776 g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨hL, h₁⟩ := w957314.1 h
  obtain ⟨hL', h₂⟩ := w957314.1 h'
  exact (v724198.w841115 (v724198.w307206 ()) hL' hL (τ := 2 * J⁻¹ ^ 5) fun A => by
    have a := h₁ {a | ((), a) ∈ A}
    have b := h₂ {a | ((), a) ∈ A}
    simp only [Set.mem_setOf_eq] at a b ⊢
    linarith [(abs_le.1 a).1, (abs_le.1 b).2]).imp fun _ h => h.2
def w288375 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem w272938 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (z : ℝ) (l l' : ℕ),
    30 * s.w637976 n C₀ ≤ z →
    w876262 (z / 2 + s.w637976 n C₀) l ≠ w876262 (z - Real.log (w288375 z)) l' →
    let X := v339805 (z / 2 + s.w637976 n C₀) l
    let Y := v339805 (z - Real.log (w288375 z)) l'
    let L := fun ω => X ω + w288375 z * Y ω
    v322820 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : w328301,
      v780494 (fun ω => w205776 g (v908891 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : w353565 C₀ s.J, ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w369767 E ∧ Indep E L ∧
      v780494 (fun ω => E ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [w172689 n h, w537993 n h, w580555] with s hb hD ⟨t2, w344057, w446294⟩ z l l' hz w713276
  intro X Y L
  have w153466 : (2 : ℝ) ≤ s.J := by linarith
  have w153494 : (2 : ℝ) ≤ s.J ^ 20 := w153466.trans (le_self_pow₀ (by linarith) (by norm_num))
  have w951997 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w858269 : (0 : ℝ) < s.v929462 n C₀ := by linarith [hb.1]
  have w121947 : Real.exp (s.w637976 n C₀) = s.v929462 n C₀ := Real.exp_log w858269
  have hx2 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
  have w252782 : (s.v929462 n C₀ : ℝ) ^ 2 ≤ Real.exp (z / 2) := by
    rw [← w121947, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [hD.1])
  have : NeZero (w288375 z) := ⟨(Nat.floor_pos.2 (by nlinarith)).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, (2 * ⌊Real.exp (z / 2 + s.w637976 n C₀)⌋₊ + 1) / w288375 z = k := ⟨_, rfl⟩
  obtain ⟨⟨A1, w971503, h₁, h₂⟩, w040448, f1, f2, w207706, w816711⟩ := v724198.w883345 (D := s.v929462 n C₀) (Q := w288375 z)
    (B := ⌊Real.exp (z - Real.log (w288375 z))⌋₊) (M := ⌊Real.exp z⌋₊) (by linarith [hb.1]) w252782
    (by rw [Real.exp_add, w121947]) rfl
    (by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (NeZero.pos _)), hx2]) (by rw [hx2]) hk
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 ((Nat.one_le_cast (α := ℝ)).1 (by linarith [hb.1]))⟩
  have hu := w250976.2
    ⟨v724198.w333730 (by omega) l, v724198.w333730 (by omega) l', v724198.w545128 w713276⟩
  have s1 := (w358252 w153466 zero_le_one (q := s.v929462 n C₀) (by linarith [hb.1]) w858269).2
  have d0 : 0 ≤ 1 / (s.v929462 n C₀ : ℝ) := one_div_nonneg.2 w858269.le
  simp only [div_eq_mul_inv] at f1 f2 w207706 w816711 s1 d0
  refine ⟨w957314.2 ⟨v724198.w863886 (w373917 _ l) (w373917 _ l') fun a b => a + w288375 z * b,
    fun S => (v724198.w798835 hk hu h₁ h₂ S).trans ?_⟩, fun v w573381 => ?_, fun p => ?_⟩
  · simp only [div_eq_mul_inv]
    linarith
  · obtain ⟨g, hg⟩ := v724198.w636818 hu v
    have s2 := (w358252 w153466 (by linarith : (0 : ℝ) ≤ s.J) (q := s.v929462 n C₀)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s.J) (by norm_num : 16 ≤ 20),
                hb.1]) w858269).2
    have := mul_le_mul (w573381.trans w446294) w816711 (by positivity) (by linarith)
    refine ⟨g, hg.trans ?_⟩
    simp only [div_eq_mul_inv, mul_assoc] at this s2 ⊢
    linarith
  · have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
    have w624511 := (w358252 w153466 m0 (q := s.v929462 n C₀)
      (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left w951997 m0]) w858269).2
    obtain ⟨E, hE, hi, hτ⟩ := v724198.w176550 hk
      ((Nat.cast_le (α := ℝ)).1 (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left w153494 m0])) hu
    refine ⟨E, hE, hi, hτ.trans ?_⟩
    have := div_le_div_of_nonneg_left m0 (by linarith) w040448
    rw [div_div_eq_mul_div] at this
    simp only [div_eq_mul_inv] at this w624511 ⊢
    linarith
end w357961.w080701
