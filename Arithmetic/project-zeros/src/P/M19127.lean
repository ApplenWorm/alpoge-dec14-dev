module
public import P.M75980
import P.M80717
import P.M00188
import P.M18360
import P.M57948

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
theorem w023178.v415705 {L : Type*} [w694147 L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    w023178 f := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := And.intro low high
  have hlo : ∀ a ≤ -(|a₀| + |b₀|), f a = ⊤ := fun a ha =>
    top_le_iff.1 (ha₀ ▸ anti (by linarith [neg_abs_le a₀, abs_nonneg b₀]))
  have hhi : ∀ a > |a₀| + |b₀|, f a = ⊥ := fun a ha =>
    le_bot_iff.1 (hb₀ ▸ anti (by linarith [le_abs_self b₀, abs_nonneg a₀]))
  have w399788 := w560912.w011977 anti hlo hhi
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_,
    top_le_iff.1 (le_iSup_of_le _ (hlo _ le_rfl).ge),
    le_bot_iff.1 (iInf_le_of_le _ (hhi _ (lt_add_one _)).le), w399788.1, w399788.2⟩
  obtain ⟨ε, hε, hs⟩ := left a
  exact iInf₂_le_of_le (a - ε / 2) (by simpa)
    (hs _ ⟨by linarith, by linarith⟩).le

namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

section
variable {J : Type} [Fintype J]
theorem w380618 (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (w264436 A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  unfold w264436
  rw [w322504.w487361]
  refine forall_congr' fun j => Iff.of_eq ?_
  change (v089970 M.W _ x ∈ (A j).1) = _
  congr 1
  funext u
  exact (w830422 _ x u).trans (by classical simp)
theorem w918782 (A : J → M.Sub Unit) : w322504.w553964 (w264436 A) = ∑ j, w322504.w553964 (A j) := by
  have e : w264436 A = (v747052.Sub.v361912 A).v663963 (w996693 K (Equiv.punitProd J)) := v747052.Sub.ext fun x => by
    rw [w380618, v747052.Sub.w336600, v747052.Sub.v089462]
    rfl
  rw [e, w322504.w423731, w322504.w476142]
theorem w139815 (A B : J → M.Sub Unit) : w264436 A ⊓ w264436 B = w264436 fun j => A j ⊓ B j :=
  v747052.Sub.ext fun x => by simp only [v747052.Sub.v105341, Submodule.mem_inf, w380618, forall_and]
theorem w096462 {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : w264436 A ≤ w264436 B :=
  v747052.Sub.v186788.2 fun x hx => (w380618 B x).2 fun j => h j ((w380618 A x).1 hx j)
theorem w800802 : w264436 (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  v747052.Sub.ext fun x => by simp [w380618]
theorem w738055 : w264436 (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  v747052.Sub.ext fun x => by simp [w380618, funext_iff]
theorem w333347 (x : J → M.F) : w023178 fun a => w264436 fun j => (x j).step a :=
  w560912.w022878 (f := w264436) (fun _ _ h => w096462 h) w800802 w738055
    (fun U V _ => by simp [w322504.w230914, w918782]) x
def w768039 (x : J → M.F) : w560912 (M.Sub J) := (w333347 x).w392085
private theorem w953934 (x : J → M.F) (a : ℝ) :
    (w768039 x).step a = w264436 fun j => (x j).step a := rfl
private theorem w593178 (x y : J → M.F) :
    w560912.w663959 (w768039 x) (w768039 y) = ∑ j, w560912.w663959 (x j) (y j) := by
  refine w560912.w562734 _ _ fun a b => ?_
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, w953934, w953934, w139815]
  exact (Finset.sum_congr rfl fun j _ => w560912.w076839 _ _ a b).trans (w918782 _).symm
theorem w075336 (x y : J → M.F) : w530770 (w768039 x) (w768039 y) = ∑ j, w530770 (x j) (y j) := by
  simp only [w560912.w360990]
  rw [w593178, integral_finsetSum_measure (f := fun p : ℝ × ℝ => p.1 * p.2)
    fun j _ => (w560912.w317781 _ _).integrable_mul (w560912.w039952 _ _)]
private theorem w758528 (x y : J → M.F) :
    dist (w768039 x) (w768039 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [v758105, ← w206583, w075336]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
theorem w025257 (c : ℝ≥0) (x : J → M.F) : c • w768039 x = w768039 fun j => c • x j := by
  refine w560912.ext (funext fun a => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [w903466.v720974, w953934, w560912.w767154]
    split_ifs <;> simp [w800802, w738055]
  · simp only [w560912.w927538 hc, w953934]
theorem w656314 (x y : J → M.F) : w768039 x ⊞₂ w768039 y = w768039 fun j => x j ⊞₂ y j := by
  have w836529 : ∀ {c : ℝ} (u v : J → M.F), 0 ≤ c → (∀ j, dist (u j) (v j) = c * dist (x j) (y j)) →
      dist (w768039 u) (w768039 v) = c * dist (w768039 x) (w768039 y) := fun u v hc h => by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg), mul_pow, w758528, w758528,
      Finset.mul_sum]
    simp only [h, mul_pow]
  have w755921 : (1 / 2 : ℝ≥0) • (w768039 fun j => x j ⊞₂ y j) = w768039 fun j => mid (x j) (y j) := by
    simp only [w025257, w275544]
  have e : (1 / 2 : ℝ≥0) • (w768039 fun j => x j ⊞₂ y j) = mid (w768039 x) (w768039 y) := by
    refine w626702 (t := 1 / 2) (by norm_num) ?_ ?_ <;> rw [w755921]
    · exact (w836529 _ _ (by norm_num) fun j => w525881 _ _ (by norm_num)).le
    · exact (w836529 _ _ (by norm_num) fun j => w038080 _ _ (by norm_num)).le
  change (2 : ℝ≥0) • mid (w768039 x) (w768039 y) = _
  rw [← e, ← mul_smul]
  norm_num
end

private theorem w327685.v377363 {z : M.F} {R : ℕ} (h : w327685 z R) : z.v804745 R :=
  w656444.w833015.w694196 h.1 h.2.1 h.2.2
private theorem w480122 {z : M.F} {R : ℕ} (h : w656444.w833015 z) {r : ℝ}
    (hr : z.v804745 r) (le : r ≤ R) : w327685 z R :=
  ⟨h, (hr.mono le).low _ le_rfl, (hr.mono le).high _ (by linarith)⟩
private theorem w408450 (R : ℕ) (z : M.F) (a : ℝ) :
    (w381057 R z).step a = (z.v311397 R).step (⌈a⌉ : ℤ) := by
  simp [w381057]
theorem w179018 (R : ℕ) (z : M.F) : w327685 (w381057 R z) R := by
  refine ⟨fun a => by simp [w408450], ?_, ?_⟩
  · simp [w408450, w560912.w664324, Int.ceil_neg]
  · rw [w408450]
    exact (w560912.w750666 z R).high _ (by simp)
theorem w327685.w381057 {z : M.F} {R : ℕ} (h : w327685 z R) : w381057 R z = z := by
  refine w560912.ext (funext fun a => ?_)
  rw [w408450, w560912.v804745.w630759 (by simpa using h.v377363)]
  exact (h.1 a).symm
theorem w327685.mono {z : M.F} {R R' : ℕ} (h : w327685 z R) (hR : R ≤ R') : w327685 z R' :=
  w480122 h.1 h.v377363 (by exact_mod_cast hR)
theorem w327685.v665726 : w327685 (0 : M.F) 0 :=
  ⟨w656444.w833015.v665726, by simp [w560912.w767154], by simp [w560912.w767154]⟩
theorem w327685.box {z z' : M.F} {R R' : ℕ} (h : w327685 z R) (h' : w327685 z' R') : w327685 (z ⊞₂ z') (R + R') :=
  w480122 (w656444.w833015.box h.1 h'.1) (w656444.w953733 h.v377363 h'.v377363)
    (by simp)
theorem w327685.w823686 {z z' : M.F} {R R' : ℕ} (h : w327685 z R) (h' : w327685 z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [w656444.w833015.w823686 h.1 h'.1, Int.ceil_intCast]
theorem w327685.smul {z : M.F} {R : ℕ} (h : w327685 z R) (n : ℕ) : w327685 ((n : ℝ≥0) • z) (n * R) :=
  w480122 (w656444.w833015.smul h.1 n) (h.v377363.smul n) (by simp)
theorem w327685.v933416 {z : M.F} {R : ℕ} (h : w327685 z R) (q : ℤ) : w327685 (z.v933416 q) (R + q.natAbs) := by
  have := abs_le.1 (le_refl |(q : ℝ)|)
  refine w480122 (w656444.w833015.v933416 h.1 q) (r := R + |(q : ℝ)|)
    ⟨fun a ha => h.v377363.low _ (by linarith), fun a ha => h.v377363.high _ (by linarith)⟩
    (by simp)
theorem w327685.w499633 {z : M.F} {R : ℕ} (h : w327685 z R) :
    z.v463997 + R * M.v296260 = ∑ i ∈ Finset.range (2 * R), w322504.w553964 (z.step (R - i)) :=
  w656444.w833015.w499633 h.1 h.v377363
theorem w327685.w803044 {z : M.F} {R : ℕ} (h : w327685 z R) :
    w225675 z ^ 2 = R ^ 2 * M.v296260 + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * w322504.w553964 (z.step (R - i)) :=
  w656444.w833015.w803044 h.1 h.v377363
theorem w327685.w649972 {z : M.F} {R : ℕ} (h : w327685 z R) (S : M.Sub Unit) :
    w530770 (w560912.v777704 S) z + R * w322504.w553964 S = ∑ i ∈ Finset.range (2 * R), w322504.w553964 (M := M) (S ⊓ z.step (R - i)) :=
  w656444.w833015.w649972 h.1 h.v377363 S

end w904492
end w357961
