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
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def v339805 (z : ℝ) (l : ℕ) : w131897 → ℤ := fun ω => w136914 (v724479 (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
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
theorem w405995 [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : w369767 (v908891 B.X B.Y) :=
  w250976.2 ⟨v724198.w333730 h _, v724198.w333730 h' _, v724198.w545128 B.ne⟩
theorem w945478 (h : 2 ≤ q) (h' : 2 ≤ q') : w704569 (v908891 B.X B.Y) (w886509 B.I) ∧ w704569 (w886509 B.I) (v908891 B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (v724198.w185648 h _) (congrFun e ⟨v558972 q B.w688841, by simp⟩)
  · exact congrArg (v724198.w185648 h' _) (congrFun e ⟨v558972 q' B.w369714, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (v724198.w185648 h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (v724198.w185648 h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem w060629 {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {w688841 w369714 : ℕ} (ne : v558972 q w688841 ≠ v558972 q' w369714) :
    ∃ B : Box q q', B.w688841 = w688841 ∧ B.w369714 = w369714 :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨w688841, w369714, ne, fun v => v724198.w347050 h ne v, fun v v' => by rw [Nat.cast_add, v724198.w754563],
    fun v => v724198.w443384 h ne v, fun v => v724198.w937109 h ne v,
    fun v => v724198.w375178 h ne v⟩, rfl, rfl⟩
theorem w112164 (q : ℕ) (I : Finset v642603) : ∃ l, v558972 q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem w542097 (q l : ℕ) : DependsOn (v724479 q l) (({v558972 q l} : Finset v642603) : Set v642603) :=
  v724198.w542097 q l
theorem w025352 (q l : ℕ) (I : Finset v642603) :
    ∃ (g : w328301) (l' : ℕ), v558972 q l' ∉ I ∧ w205776 g (v724479 q l) = v724479 q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := w070184 {v558972 q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (w066047 τ) (Finset.mem_singleton_self (v558972 q l))
  · rw [w205776, hg]
    rfl

theorem w445814 [Fintype Γ] {Z : w131897 → Δ} {V E₀ : w131897 → Γ} (hV : Loc V) (h₀ : w369767 E₀) (hi : Indep E₀ Z)
    (I : Finset v642603) : ∃ (E : w131897 → Γ) (U : Finset v642603), Disjoint I U ∧ w369767 E ∧ Indep E Z ∧
      v780494 (fun ω => E ω ≠ V ω) ≤ v780494 (fun ω => E₀ ω ≠ V ω) ∧ w704569 E (v908891 (v908891 Z V) (w886509 U)) :=
  v724198.w445814 hV h₀ hi I
theorem w648824.w205776 {s : Sc} {m : ℕ} [NeZero m] {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w648824 s E V) (hV : Loc V) (g : w328301) :
    w648824 s (w205776 g E) (w205776 g V) :=
  ⟨h.1.w205776 g, (w428642 g (v724198.w863886 h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem w401992 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : v780494 (fun ω => w136914 (v156606 X V) ω ≠ w136914 X ω + V ω) ≤ m / q :=
  v724198.w401992 hX hi hm
theorem w528022 {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : w131897 → ZMod q} {Z : w131897 → Δ} (hX : w369767 X)
    (hi : Indep X Z) : ∃ (E : w131897 → ZMod m) (Q : w131897 → Fin (q / m)), w369767 (v908891 E Q) ∧ Indep (v908891 E Q) Z ∧
      v780494 (fun ω => w136914 X ω ≠ w136914 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, w952469, hτ⟩ := v724198.w480219 (m := m) rfl hX hi
  exact ⟨E, fun ω => (v724198.w532904 _).symm (K ω),
    hE.comp (w546029 ((Equiv.refl _).prodCongr (v724198.w532904 _).symm)),
    v724198.w838602 w952469 fun _ _ e => congrArg (Prod.map id (v724198.w532904 _).symm) e, hτ⟩
private theorem w172689 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, s.J ^ 20 ≤ s.v929462 n C₀ ∧
    ∀ p : w353565 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.v929462 n C₀ := by
  filter_upwards [w537993 n h, w163605 1] with s hs w513829
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) w513829]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem w358252 {J a q : ℝ} (w513829 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have w754179 : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two w513829 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem w300440 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (q : ℕ) [NeZero q] (X : w131897 → ZMod q)
    (c : ℤ), s.v929462 n C₀ ≤ q → w369767 X → ∀ p : w353565 C₀ s.J, ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w369767 E ∧
      v780494 (fun ω => E ω ≠ w398963 _ (fun ω => w136914 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [w172689 n h, w163605 2] with s hs w513829 q _ X c hq hX p
  have hq' : (s.v929462 n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have w147580 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := w358252 w513829 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, w745764⟩ := v724198.w242266 (Nat.cast_le.1 hm) hX (v724198.w873154 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (w546029 (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (v724198.w325027 w745764 fun ω e => by simp [w398963, w136914, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem w742222 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (q : ℕ) [NeZero q] (X : w131897 → ZMod q),
    s.v929462 n C₀ ≤ q → w369767 X → w323743 s n C₀ (w136914 X) := by
  filter_upwards [w300440 n h, w163605 0] with s hs w513829 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem w323743.hat : ∀ᶠ s : Sc in v620471, ∀ {n C₀ : ℕ} {V : w131897 → ℤ}, w323743 s n C₀ V → ∀ p : w353565 C₀ s.J,
    ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w648824 s E V := by
  filter_upwards [w163605 2] with s w513829 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem w213420 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.w109547 c := by
  filter_upwards [w687751 3 (4 * c), w163605 1, w194841 1] with s hc w513829 hl τ N h0 hτ hN
  have w632629 : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w513829
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (v724198.w882061 h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have w747488 : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ w632629 (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.w109547 c := by rw [Sc.w109547, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp

theorem v322820.v807956 {J z : ℝ} {L : w131897 → ℤ} (h : v322820 J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, w736670.2 hI⟩
open Classical in
private theorem w957314 {J z : ℝ} {L : w131897 → ℤ} : v322820 J z L ↔ Loc L ∧ ∀ A : Set ℤ, |v780494 (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset v642603}, DependsOn L (I : Set v642603) → ∀ A : Set ℤ,
      v780494 (fun ω => L ω ∈ A) = w631387 I fun ω => L ω ∈ A := fun hI A => w432888 fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, w736670.2 hI⟩, fun A => count (w736670.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, w736670.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem w366709 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem w669270 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : v780494 (fun ω => v339805 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := v724198.w333730 (w366709 hz) l
  refine (v724198.w445639 hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((v724198.w485665 _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem w373917 (z : ℝ) (l : ℕ) : Loc (v339805 z l) :=
  Loc.comp ⟨_, w542097 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem w355114 {J z : ℝ} (w513829 : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : v322820 J z (v339805 z l) :=
  w957314.2 ⟨w373917 z l, fun A => by rw [w669270 hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem w592819 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : w131897) : |(v339805 z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (v724479 (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |v339805 z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [v339805, w136914, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem w131669 (z : ℝ) (l : ℕ) : DependsOn (v339805 z l) (({w876262 z l} : Finset v642603) : Set v642603) :=
  fun _ _ e => by simp only [v339805, w136914, w542097 _ l e]
theorem v322820.w104601 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (z : ℝ) (L : w131897 → ℤ),
    s.w637976 n C₀ ≤ z → v322820 s.J z L → w323743 s n C₀ L := by
  filter_upwards [w300440 n h, w537993 n h, w028810 1] with s hs hD ht z L hz hL
  have w333658 : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.v807956, fun p => ?_⟩
  have hq : s.v929462 n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.v929462 n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (v724198.w333730 (w366709 w333658) 0) p
  obtain ⟨I, hI, hI'⟩ := v724198.w181075 (w373917 z 0) hL.v807956
  obtain ⟨g, -, hg⟩ := w872715 hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [w669270 w333658]
    exact (abs_sub_le_iff.1 ((w957314.1 hL).2 A)).2
  replace hτ := (w428642 g (v724198.w863886 hE.1 (w373917 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨w205776 g E, hE.w205776 g, le_trans (v724198.w268309 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [w398963, ← not_not.1 h₂]
  exact h₁
theorem v322820.conj {J z : ℝ} {L L' : w131897 → ℤ} (h : v322820 J z L) (h' : v322820 J z L') :
    ∃ g : w328301, v780494 (fun ω => w205776 g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := v724198.w181075 h.v807956 h'.v807956
  obtain ⟨g, -, hg⟩ := w872715 hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((w957314.1 h).2 A), abs_sub_le_iff.1 ((w957314.1 h').2 A)]
  exact ⟨g, hg⟩
def w288375 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem w272938 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (z : ℝ) (l l' : ℕ), 30 * s.w637976 n C₀ ≤ z →
    w876262 (z / 2 + s.w637976 n C₀) l ≠ w876262 (z - Real.log (w288375 z)) l' →
    let X := v339805 (z / 2 + s.w637976 n C₀) l
    let Y := v339805 (z - Real.log (w288375 z)) l'
    let L := fun ω => X ω + w288375 z * Y ω
    v322820 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : w328301,
      v780494 (fun ω => w205776 g (v908891 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : w353565 C₀ s.J, ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w369767 E ∧ Indep E L ∧
      v780494 (fun ω => E ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [w172689 n h, w163605 2, w580555] with s hs w513829 hpos z l l' hz ne X Y L
  set D : ℝ := (s.v929462 n C₀ : ℝ)
  have w147580 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have w697661 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (w513829.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have w121947 : Real.exp (s.w637976 n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.w637976 n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← w121947, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < w288375 z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have w337609 : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := v724198.w883345 hD hx (A := ⌊Real.exp (z / 2 + s.w637976 n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (w288375 z))⌋₊) (Q := w288375 z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, w121947]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), w337609]) (by rw [w337609]) rfl
  have : NeZero (w288375 z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.w637976 n C₀)⌋₊ + 1) / w288375 z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := w250976.2 ⟨v724198.w333730 (l := l) (by omega), v724198.w333730 (l := l') (by omega),
    v724198.w545128 ne⟩
  have small := (w358252 w513829 zero_le_one (w147580 1 (by linarith)) hD0).2
  have w727708 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨w957314.2 ⟨v724198.w863886 (w373917 _ l) (w373917 _ l') fun a b => a + w288375 z * b, fun A =>
    (v724198.w798835 rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v w573381 => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := v724198.w636818 hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (w358252 w513829 (abs_nonneg (v : ℝ)) (w147580 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two w513829 5)
    obtain ⟨hm₁, hm₂⟩ := w358252 w513829 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := v724198.w176550 rfl (Nat.cast_le.1 hm₁) hXY
    have w632629 : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩

end w357961.w080701
