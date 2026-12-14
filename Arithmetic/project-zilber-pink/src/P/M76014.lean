import P.M34976
import P.M70019
import P.M19245
import P.M38650
import P.M55979
import P.M19053
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.N
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)
open w228282.w642562.w641763 (w905812 w101995 w007145 w232782)
variable {g r : ℕ}

def v505362 {ι E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (f : ι → E) : Prop := ∀ i, ‖f i‖ ≤ B i ^ k
def w508730 {ι m n E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, v505362 k B fun i => F i p q
def w448691 {ι : Type} (R : ℕ) (B : ι → ℝ) : Prop := ∀ i, 2 ≤ B i ∧ (R : ℝ) ≤ B i
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E} {a b c d R : ℕ}
theorem v505362.v558824 {f' : ι → E'} (h : v505362 a B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : v505362 a B f' := fun i => (e i).trans (h i)
theorem v505362.self (h : ∀ i, ‖f i‖ ≤ B i) : v505362 1 B f := fun i => by simpa using h i
theorem v505362.mul (h : v505362 a B f) (h' : v505362 b B f') : v505362 (a + b) B fun i => f i * f' i := fun i => (norm_mul_le _ _).trans (by
  rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))
theorem v505362.pow {f : ι → ℝ} (h : v505362 a B f) (c : ℕ) : v505362 (a * c) B fun i => f i ^ c := fun i => by
  rw [norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) c
theorem v505362.v791575 {x : E} (h : ‖x‖ ≤ 1) : v505362 0 B fun _ => x := fun _ => by rwa [pow_zero]
theorem w508730.congr {F F' : ι → Matrix m n E} (h : w508730 a B F) (e : ∀ i, F' i = F i) : w508730 a B F' := by rwa [funext e]
theorem w508730.v480196 {F : ι → Matrix m n E} (h : w508730 a B F) : w508730 a B fun i => -F i := fun p q =>
  (h p q).v558824 fun _ => (norm_neg _).le
theorem w508730.v159054 {F : ι → Matrix m n E} (h : w508730 a B F) : w508730 a B fun i => (F i)ᵀ := fun p q => h q p
theorem w508730.sub' {F : ι → Matrix m n E} (h : w508730 a B F) (x : l → m) (y : k → n) : w508730 a B fun i => (F i).submatrix x y :=
  fun _ _ => h _ _
theorem w508730.map {F : ι → Matrix m n E} (h : w508730 a B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : w508730 a B fun i => (F i).map φ :=
  fun p q => (h p q).v558824 fun _ => e _
theorem w508730.v665726 : w508730 0 B fun _ => (0 : Matrix m n E) := fun _ _ => v505362.v791575 (norm_zero.trans_le zero_le_one)
theorem w508730.v122109 [DecidableEq m] [NormOneClass E] : w508730 0 B fun _ => (1 : Matrix m m E) := fun p q => v505362.v791575 (by
  rw [Matrix.one_apply]; split_ifs <;> simp)
theorem w508730.w403562 {E : Type} [NormedCommRing E] [NormOneClass E] : w508730 0 B fun _ => J (Fin g) E := by
  rintro (p | p) (q | q)
  exacts [w508730.v665726 p q, w508730.v122109.v480196 p q, w508730.v122109 p q, w508730.v665726 p q]
theorem w508730.smul {F : ι → Matrix m n E} (h : w508730 a B F) {x : E} (e : ‖x‖ ≤ 1) : w508730 (0 + a) B fun i => x • F i := fun p q =>
  (v505362.v791575 e).mul (h p q)
theorem w508730.w068695 {F : ι → Matrix m n E} {K : ι → ℝ} (h : v505362 a B K) (e : ∀ i, w488775 (K i) (F i)) :
    w508730 a B F := fun p q => h.v558824 fun i => (e i p q).trans (le_abs_self _)
theorem w508730.v382633 {F : ι → Matrix m n ℂ} (h : w508730 a B F) : w508730 a B fun i => (F i).map re := h.map abs_re_le_norm
theorem w508730.v825352 {F : ι → Matrix m n ℂ} (h : w508730 a B F) : w508730 a B fun i => (F i).map im := h.map abs_im_le_norm
theorem w508730.v708981 {F : ι → Matrix m n ℝ} (h : w508730 a B F) : w508730 a B fun i => v708981 (F i) := h.map fun x => (norm_real x).le
theorem w508730.w236842 {F : ι → Matrix m n E} (h : w508730 a B F) (e : a ≤ 65536 := by decide) :
    ∃ c ≤ 65536, ∀ i, w488775 (B i ^ c) (F i) := ⟨a, e, fun i p q => h p q i⟩
variable (hB : w448691 R B)
include hB
theorem v505362.mono (h : v505362 a B f) (e : a ≤ b) : v505362 b B f := fun i =>
  (h i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i).1) e)
theorem v505362.v284890 (x : E) (c : ℕ) (h : ‖x‖ ≤ c := by norm_num) : v505362 c B fun _ => x := fun i =>
  h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (hB i).1 c))
theorem v505362.const (x : ℝ) (h0 : 0 ≤ x) (h : x ≤ R) : v505362 1 B fun _ => x := v505362.self fun i =>
  (Real.norm_of_nonneg h0).trans_le (h.trans (hB i).2)
theorem v505362.v011996 : v505362 1 B B := v505362.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i).1)).le
theorem v505362.add (h : v505362 a B f) (h' : v505362 b B f') : v505362 (a + b + 1) B fun i => f i + f' i := fun i => by
  have a1 := h.mono hB (Nat.le_add_right a b) i
  have a2 := h'.mono hB (Nat.le_add_left b a) i
  refine (norm_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [(hB i).1, (norm_nonneg _).trans a1]
theorem w508730.v208223 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : w508730 a B F₁) (h₂ : w508730 b B F₂) (h₃ : w508730 c B F₃) (h₄ : w508730 d B F₄) :
    w508730 (a + b + c + d) B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega), (h₃ p q).mono hB (by omega), (h₄ p q).mono hB (by omega)]
theorem w508730.w270753 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : w508730 a B F₁) (h₂ : w508730 b B F₂) :
    w508730 (a + b) B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem w508730.w581994 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix k n E} (h₁ : w508730 a B F₁) (h₂ : w508730 b B F₂) :
    w508730 (a + b) B fun i => fromRows (F₁ i) (F₂ i) := by
  rintro (p | p) q
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem w508730.add {F F' : ι → Matrix m n E} (h : w508730 a B F) (h' : w508730 b B F') : w508730 (a + b + 1) B fun i => F i + F' i :=
  fun p q => v505362.add hB (h p q) (h' p q)
theorem w508730.v121055 {F F' : ι → Matrix m n E} (h : w508730 a B F) (h' : w508730 b B F') : w508730 (a + b + 1) B fun i => F i - F' i :=
  (w508730.add hB h h'.v480196).congr fun _ => sub_eq_add_neg _ _
theorem w508730.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : w508730 a B F) (h' : w508730 b B F')
    (e : Fintype.card n ≤ R := by simp only [Fintype.card_sum, Fintype.card_fin]; omega) :
    w508730 (a + b + 1) B fun i => F i * F' i := fun p q i => by
  refine (norm_sum_le_of_le Finset.univ fun x _ => (h p x).mul (h' x q) i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ', Finset.card_univ]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 e).trans (hB i).2) (pow_nonneg (zero_le_two.trans (hB i).1) _)
theorem w508730.w040329 {τ : ι → w300491 g} (h : w508730 a B τ) (h' : w508730 b B fun i => ((τ i).map Complex.im)⁻¹) (e : g + 1 ≤ R := by omega) :
    w508730 (5 * (a + b + 1)) B fun i => w040329 (τ i) := fun p q => (w508730.v208223 hB (h.v382633.mul hB h')
  (h.v825352.add hB ((h.v382633.mul hB h').mul hB h.v382633)).v480196 h' (h'.mul hB h.v382633).v480196 p q).mono hB (by omega)
theorem w508730.w255345 {x : ι → ℂ} (h : v505362 a B x) : w508730 (0 + 0 + 0 + (a + 0)) B fun i => v394629 g (x i • (1 : w300491 r)) :=
  (w508730.v208223 hB w508730.v665726 w508730.v665726 w508730.v665726 fun p q => h.mul (w508730.v122109 p q)).sub' _ _
theorem w508730.w421220 {τ : ι → w300491 g} (h : ∀ i, τ i ∈ w499241 g ∧ w488775 (B i) (w810138.w040329 (τ i))) (e : g + 1 ≤ R := by omega) :
    w508730 (1 + 1 * 2) B τ := w508730.w068695 ((v505362.const hB ((g : ℝ) + 1) (by positivity) (by exact_mod_cast e)).mul
  ((v505362.v011996 hB).pow 2)) fun i => w916522 _ (h i).1 _ (one_le_two.trans (hB i).1) (h i).2
end
theorem w009678 : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
theorem w264240 : ‖(2 * I)⁻¹‖ ≤ 1 := by norm_num
theorem w367731 : ‖(2 : ℝ)⁻¹‖ ≤ 1 := by norm_num
theorem w423175 : ‖(2 : ℚ)⁻¹‖ ≤ 1 := by rw [← Rat.norm_cast_real]; norm_num
theorem w937172 {B : ℝ} {R : ℕ} (hR : w299695.w524132 R) (h : 2 ≤ B) : B ≤ B ^ R ∧ 2 ≤ B ^ R ∧ (R : ℝ) ≤ B ^ R :=
  have a := le_self_pow₀ (one_le_two.trans h) (lt_of_lt_of_le (by norm_num) hR).ne'
  ⟨a, h.trans a, le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h R)⟩
theorem w987613 {R c : ℕ} (hR : w299695.w524132 R) (h : c ≤ 65536) : R * c ≤ w299695.E 1 R :=
  w299695.w938564 hR (w299695.Le.mul (w299695.Le.v570375 le_rfl) (w299695.Le.v458496 h))

theorem w726064 (l1 : v804937) (w079641 : v972529) (w367541 : w468798.w153466) (w066881 : w867821) (w894543 : w907858) : w007145 := by
  intro g r R₀ hF₀
  have hl := hF₀.lin
  let ι := {x : ℝ × w541248 (g + r) × ℝ // x.2.1 ∈ w624951 (g + r) ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ |x.1| ≤ x.2.2 ∧ w488775 x.2.2 (w990159 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : w448691 R₀ B := fun i => i.2.2.1
  let T : ι → w300491 (g + r) := fun i => w905812 i.1.1 i.1.2.1
  have p1 : w508730 _ B T := (w508730.w421220 hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (w508730.w255345 hB (v505362.self fun i => by simpa using i.2.2.2.1))
  have p2 : w508730 _ B fun i => v918804 (T i) := p1.sub' _ _
  have w042049 : w508730 _ B fun i => ((v918804 (T i)).map im)⁻¹ := w508730.w068695 (v505362.v011996 hB) fun i => by
    rw [show v918804 (T i) = v918804 (sym i.1.2.1) from w197813 _ _]
    refine w365147 (w370808 i.2.1).2.2 (zero_le_two.trans (hB i).1) fun x a => ?_
    have := w769893 l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [w088417, Fin.append_left] at this
  have w182631 : w508730 _ B fun i => w476996 (T i) := p1.sub' _ _
  have w682313 : w508730 _ B fun i => w340883 (T i) := w508730.w581994 hB (w182631.v382633.v121055 hB (p2.v382633.mul hB (w042049.mul hB w182631.v825352))) (w042049.mul hB w182631.v825352).v480196
  have w734003 : w508730 _ B fun i => v708981 (w340883 (T i)).toRows₂ := w508730.v708981 fun p q => w682313 (.inr p) q
  have w868376 : w508730 _ B fun i => w833695 (T i) := (p1.sub' _ _).add hB (((w734003.v159054.mul hB w182631).add hB (w182631.v159054.mul hB w734003)).smul w009678)
  obtain ⟨c, k₁, hc⟩ := (w508730.v208223 hB (w508730.v208223 hB p1 w508730.v665726 w508730.v665726 w868376) w508730.v665726 w508730.v665726
    (w508730.w270753 hB (p2.w040329 hB w042049).v708981 w682313.v708981)).w236842
  refine ⟨R₀ * c, w987613 hF₀.w641148 k₁, fun lam w hw => ⟨w541258 (w370808 hw) (w408640 _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [w905812, w905812, w635917 w367541 γ w hw, (w117055 w079641 w066881 w894543 hγ (w370808 hw)).2.2 _ (w408640 _)]
  · have b := w937172 hF₀.w641148 h1
    have := hc ⟨(lam, w, B ^ R₀), hw, b.2, h2.trans b.1, w006661 h3 b.1⟩
    rw [pow_mul]
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem w235234 (l1 : v804937) (w894543 : w907858) (w258653 : w781981) (g r R₀ : ℕ) (hF₀ : w387038 (g + r) R₀) : ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
    ∀ T ∈ w982834 g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    w132934 lam T → w488775 B (w779923 T) → w488775 (B ^ c) (w040329 (up (lam + 1) T)) := by
  have hl := hF₀.lin
  let ι := {x : ℝ × w300491 (g + r) × ℝ // x.2.1 ∈ w982834 g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧
    |x.1 + 1| ≤ x.2.2 ∧ w132934 x.1 x.2.1 ∧ w488775 x.2.2 (w779923 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : w448691 R₀ B := fun i => i.2.2.1
  let T : ι → w300491 (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, w488775 (B i) (v602622 I (v708981 (w040329 (v918804 (T i)))) (I • v708981 (w340883 (T i)) - v708981 (w040329 (v918804 (T i)) * w340883 (T i)))
      ((2 * I) • w833695 (T i) - (2 : ℂ)⁻¹ • v708981 (w601501 (w340883 (T i)) (w040329 (v918804 (T i)) * w340883 (T i))))) := fun i =>
    (w258653 g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have w747348 : ∀ i, w488775 (B i) (w040329 (v918804 (T i))) := fun i p q => by
    have := hg i (w694113 g r (.inl p)) (w694113 g r (.inl q))
    rw [(w410453 _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : w508730 _ B fun i => w040329 (v918804 (T i)) := w508730.w068695 (v505362.v011996 hB) w747348
  have p2 : w508730 _ B fun i => v918804 (T i) := w508730.w421220 hB fun i => ⟨i.2.1.2, w747348 i⟩
  have w042049 : w508730 _ B fun i => w340883 (T i) := w508730.w068695 (v505362.v011996 hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (w694113 g r (.inl p)) (w694113 g r (.inr (.inr q))))
    rw [(w410453 _ _ _ _).2.1] at this
    simpa [v708981] using this
  have w182631 : w508730 _ B fun i => (2 * I) • w833695 (T i) - (2 : ℂ)⁻¹ • v708981 (w601501 (w340883 (T i)) (w040329 (v918804 (T i)) * w340883 (T i))) :=
    w508730.w068695 (v505362.v011996 hB) fun i p q => by
      have := hg i (w694113 g r (.inr (.inl p))) (w694113 g r (.inr (.inr q)))
      rwa [(w410453 _ _ _ _).2.2] at this
  have w682313 := p1.mul hB w042049
  have w734003 : w508730 _ B fun i => w601501 (w340883 (T i)) (w040329 (v918804 (T i)) * w340883 (T i)) :=
    ((w682313.v159054.mul hB w508730.w403562).mul hB w042049).v121055 hB ((w042049.v159054.mul hB w508730.w403562).mul hB w682313)
  have w868376 : w508730 _ B fun i => w833695 (T i) := ((w182631.add hB (w734003.v708981.smul w009678)).smul w264240).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have w849435 : w508730 _ B fun i => w805591 (v918804 (T i)) * v708981 (w340883 (T i)) := (w508730.w270753 hB w508730.v122109 p2.v480196).mul hB w042049.v708981
  have w268965 : w508730 _ B fun i => v708981 (w340883 (T i)).toRows₂ := w508730.v708981 fun p q => w042049 (.inr p) q
  have w087246 : w508730 _ B fun i => v749107 (v918804 (T i)) (w340883 (T i)) (w833695 (T i)) :=
    (w508730.v208223 hB p2 w849435 w849435.v159054 (w868376.v121055 hB (((w268965.v159054.mul hB w849435).add hB (w849435.v159054.mul hB w268965)).smul w009678))).sub' _ _
  have w105579 : w508730 _ B fun i => up (i.1.1 + 1) (T i) := (w087246.congr fun i => ((w894543 g r).1 _ i.2.1).1.symm).add hB
    (w508730.w255345 hB (v505362.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  have n1 := v505362.const hB ((g + r : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_le.2 hF₀.s)
  have w358612 : w508730 _ B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := w508730.w068695
    ((v505362.v284890 hB 1 1).add hB ((v505362.v011996 hB).mul ((v505362.v284890 hB 2 2).add hB ((v505362.v284890 hB 2 2).mul (n1.mul
      (n1.mul ((v505362.v011996 hB).pow _))))))) fun i =>
    w800970 l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i).1) (pow_nonneg (zero_le_two.trans (hB i).1) _) (w747348 i)
      fun p q => w105579.v825352 p q i
  obtain ⟨c', k₁, hc'⟩ := (w105579.w040329 hB w358612).w236842
  refine ⟨R₀ * c', w987613 hF₀.w641148 k₁, fun T h1 lam B h2 h3 h4 h5 => ?_⟩
  have b := w937172 hF₀.w641148 h2
  rw [pow_mul]
  exact hc' ⟨(lam, T, B ^ R₀), h1, b.2, h3.trans b.1, h4, w006661 h5 b.1⟩

theorem w946252 (l1 : v804937) (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (g r R₀ : ℕ) (hF₀ : w387038 (g + r) R₀) :
    ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧ ∀ T ∈ w982834 g r, ∀ (lam B : ℝ)
    (γ : w467740 (g + r)), w419489 γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ w499241 (g + r) → w488775 B (w779923 (v089970 γ.1 T)) →
    w488775 (B ^ c) (w040329 (v089970 γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, k₁, H⟩ := w235234 l1 w894543 w258653 g r R₀ hF₀
  refine ⟨c, k₁, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := w117055 w079641 w066881 w894543 hγ hT
  have := (w875781 w079641 γ h3).1
  rw [up, a3 _ (w408640 _)] at this ⊢
  exact H _ a1 lam B h1 h2 (w219098 this) h4

theorem w709523 (l1 : v804937) (w079641 : v972529) (w886459 : w239677) (g : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hR₀ : w299695.w524132 R₀)
    (hg₀ : g ≤ R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ K : ℝ, K ≤ w299695.E 3 R₀ ∧ 1 ≤ K ∧ ∀ τ ∈ w499241 g,
    ∀ (γ : w467740 g) (B : ℝ), 1 ≤ B → w488775 B (w040329 τ) → v354052 c (v089970 γ.1 τ) → w488775 (K * B) (w154094 ℝ γ) := by
  obtain ⟨c', k₁, h', w886459⟩ := w886459 g c hc R₀ hR₀ hg₀ hc₀
  have w456038 : 0 < c⁻¹ / c' := by positivity
  have w475049 : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', (by
    have w277002 := fun j => w299695.w090616.v570375 (j := j) (inv_nonneg.2 h'.le) (w299695.w956890 (k := 2) k₁)
    have w747348 := fun j => w299695.w090616.v570375 (j := j) (inv_nonneg.2 hc.le) (w299695.w003310 2 hc₀)
    refine w299695.w956890 (w299695.w117147 (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.w090616.v964276
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  clear k₁ hc₀ hg₀ hR₀
  obtain ⟨⟨-, -, w850106, -⟩, -⟩ := w886459 _ hr
  have w253539 : ∀ i, 0 < (v089970 γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (v089970 γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : w154094 ℝ γ *ᵥ w154094 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← w731977, mul_inv_cancel, w081880, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show w154094 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, w154094, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (w693528 l1 τ hτ B hb (w154094 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← w353516 w079641 γ τ hτ, e, w313975, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * w814766 (v089970 γ.1 τ) (.inl i) (.inl i) ≤ (v089970 γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (w850106 (.inl i) (.inl i))
    have w560602 : c' ≤ B * (v089970 γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (w253539 i)] at w560602
    rwa [le_inv_mul_iff₀ h']
  have w087246 : w488775 ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (w814766 (v089970 γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((w850106 (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((w850106 (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have w105579 := w490184 _ _ w087246
  rw [w814766, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at w105579
  have := w383630 l1 τ _ hr.1 _ 1 (w154094 ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) w105579
    (fun x => by rw [w353516 w079641 γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem w372701 (l1 : v804937) (w079641 : v972529) (w886459 : w239677) (w066881 : w867821) (w894543 : w907858) : w232782 := by
  intro g r c hc R₁ hF₁ hc₁
  obtain ⟨K, k₀, hK, H⟩ := w709523 l1 w079641 w886459 g hc R₁ hF₁.w641148 hF₁.v153197 hc₁
  have hF₀ := hF₁.up 3
  rw [← w299695.w579519 1 3]
  generalize w299695.E 3 R₁ = R₀ at k₀ hF₀ ⊢
  have hl := hF₀.lin
  let ι := {x : w300491 (g + r) × w467740 (g + r) × ℝ // x.1 ∈ w982834 g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ w101995 x.2.2 x.1 ∧ w419489 x.2.1 ∧
    w869835 c (v089970 x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : w448691 R₀ B := fun i => i.2.2.1
  choose γ₀ b s e1 e2 w694113 w033666 using fun i : ι => w698423 w079641 w066881 w894543 i.2.2.2.2.1 i.2.1
  have p1 : w508730 _ B fun i => w154094 ℝ (γ₀ i) := w508730.w068695 ((v505362.const hB K (by linarith) k₀).mul (v505362.v011996 hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i).1) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (w508730.w068695 (v505362.v011996 hB) fun i : ι => i.2.2.2.1.2.1)
  have w042049 : w508730 _ B fun i => w343542 (b i) := ((w508730.w068695 (F := fun i : ι => w340883 (v089970 i.1.2.1.1 i.1.1)) (v505362.v284890 hB 1 1)
    fun i => i.2.2.2.2.2.2.2.1).v121055 hB p2).congr w694113
  have w182631 : w508730 _ B fun i => (w833695 (v089970 i.1.2.1.1 i.1.1)).map re := w508730.w068695 (v505362.v284890 hB 1 1) fun i => i.2.2.2.2.2.2.2.2
  have w682313 : w508730 _ B fun i => w343542 (s i) := ((w182631.v121055 hB (w508730.w068695 (v505362.v011996 hB) fun i : ι => i.2.2.2.1.2.2).v382633).v121055 hB
    ((((p2.v159054.mul hB w508730.w403562).mul hB w042049).v121055 hB ((w042049.v159054.mul hB w508730.w403562).mul hB p2)).smul w367731)).congr w033666
  have w087246 : w508730 _ B fun i => v886128 (γ₀ i).1 := fun p q => (p1 p q).v558824 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have w358612 : w508730 _ B b := fun p q => (w042049 p q).v558824 fun i => (Rat.norm_cast_real _).ge
  have w343697 : w508730 _ B s := fun p q => (w682313 p q).v558824 fun i => (Rat.norm_cast_real _).ge
  have w330112 := w358612.v159054.mul hB (w508730.w403562 (g := g) (E := ℚ))
  have w622047 : w508730 _ B fun i => v453658 (v886128 (γ₀ i).1) (b i) (s i) := w508730.sub' (w508730.v208223 hB w087246 (w508730.w270753 hB w508730.v665726 w358612)
    (w508730.w581994 hB (w330112.mul hB w087246).v480196 w508730.v665726)
    (w508730.v208223 hB w508730.v122109 (w343697.v121055 hB ((w330112.mul hB w358612).smul w423175)) w508730.v665726 w508730.v122109)) _ _
  have w092675 : w508730 _ B fun i => i.1.2.1.1 := fun p q => ((w622047.congr e1) p q).v558824 fun i => (Int.norm_cast_rat _).ge
  have w098008 : w508730 _ B fun i => i.1.2.1⁻¹.1 := (w508730.w403562.v480196.mul hB w092675.v159054).mul hB w508730.w403562
  obtain ⟨e, k₁, he⟩ := (w508730.w270753 hB w092675 w098008).w236842
  refine ⟨R₀ * e, w987613 hF₀.w641148 k₁, fun T h1 γ B h2 h3 h4 h5 => ?_⟩
  have x := w937172 hF₀.w641148 h2
  have := he ⟨(T, γ, B ^ R₀), h1, x.2, ⟨w006661 h3.1 x.1, w006661 h3.2.1 x.1, w006661 h3.2.2 x.1⟩, h4, h5⟩
  rw [pow_mul]
  exact ⟨fun p q => this p (.inl q), fun p q => this p (.inr q)⟩

theorem w846879 (w079641 : v972529) (w180622 : w571978) (G R₀ : ℕ) (hF₀ : w387038 G R₀) : ∃ C : ℝ, C ≤ w299695.E 1 R₀ ∧
    1 ≤ C ∧ ∀ τ ∈ w499241 G, ∀ τ' ∈ w499241 G, ∀ (α α' κ : w467740 G) (B K : ℝ),
    1 ≤ K → w488775 B (w040329 (v089970 α.1 τ)) → w488775 B (w040329 (v089970 α'.1 τ')) → Eqv K τ' (v089970 κ.1 τ) → w488775 (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, k₁, hC, E⟩ := w180622 G R₀ hF₀.w641148 hF₀.s
  have am : ∀ (γ : w467740 G), ∀ τ ∈ w499241 G, v089970 γ.1 τ ∈ w499241 G := fun γ τ h => by
    rw [(w079641 G).1]; exact (((w079641 G).2.2.2 _ ((w079641 G).2.1 γ).1).2 τ h).1
  refine ⟨C, k₁, hC, fun τ h τ' h' α α' κ B K hK w747348 w583709 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (w154094 ℝ (α' * κ * α⁻¹)) (by linarith) w747348 w583709 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (w154094 ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← w731977, mul_inv_cancel, w081880, one_mulVec] at a1
  rw [w731977, w731977, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : v156560 τ' _ ≤ K * v156560 (v089970 κ.1 τ) _ := (e (w154094 ℝ κ *ᵥ w154094 ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (w379476 τ h _))

theorem w490098 (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) (R₀ : ℕ) (hR₀ : w299695.w524132 R₀) (k₀ : c₀ ≤ R₀) (k₁ : c₁ ≤ R₀) (k₂ : c₂ ≤ R₀)
    (k₄ : c₄ ≤ R₀) (h0 : 0 ≤ C) (w405401 : C ≤ R₀) : ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧ ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : w448691 0 fun i : {X : ℝ // 2 ≤ X} => i.1 := fun i => ⟨i.2, Nat.cast_zero.trans_le (zero_le_two.trans i.2)⟩
  have x := v505362.v011996 hB
  have w := x.pow c₁
  have y := (((v505362.v284890 hB (c₂ : ℝ) c₂).mul (((((x.add hB w).pow c₀).add hB (x.mul w))).add hB (v505362.v284890 hB 1 1))).add hB
    ((v505362.v284890 hB 4 4).mul ((w.add hB ((v505362.v284890 hB 2 2).mul x)).add hB (v505362.v284890 hB 2 2)))).add hB
    (v505362.v284890 hB C R₀ ((Real.norm_of_nonneg h0).trans_le w405401))
  have hc := (v505362.v284890 hB 2 2).mul (y.add hB (y.pow c₄))
  refine ⟨_, ?_, fun X Y hX e =>
    (congrArg (fun Y => 2 * (Y + Y ^ c₄)) e).trans_le ((le_abs_self _).trans (hc ⟨X, hX⟩))⟩
  exact (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 k₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 k₁)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 k₂)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 k₄)
    have w810668 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 (le_refl R₀))
    refine w299695.up (w299695.v791119 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible exact w810668 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))

end w228282.w642562.N
