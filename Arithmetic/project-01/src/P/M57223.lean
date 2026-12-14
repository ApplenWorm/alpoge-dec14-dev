import P.M67397
import P.M71032
import P.M72746
import P.M54559
import P.M25865

namespace w595962.w325710

open w807688 w242173.K

variable {s n g k m j ν : ℕ} {f : Fin (s + 1) → ℤ} (φ : w507421 f →+* w340002) (ζ : w507421 f)
  (y : w529675 (Fin g) (w019135 g k) → w507421 f) (c : Finset (w529675 (Fin g) k))
  (v : Fin m → w529675 (Fin g) (16 * k * w019135 g k) → w507421 f) (o : Fin m → w507421 f)
  (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → w507421 f)

noncomputable def w159529 : w838412 g k m where
  classes := c
  table l b := φ (w631975 k ζ y l b)
  w071700 b := φ (w631975 k ζ y (0 : w529675 (Fin g) 1) b)
  value i := φ ∘ v i
  origin := φ ∘ o
  w382262 := List.ofFn fun i => φ ∘ F i

theorem w295206 {ι W : Type} [AddCommGroup W] [Module w340002 W] (p : ι → Prop) [DecidablePred p] (u : ι → W) :
    Submodule.span w340002 (Set.range fun i => if p i then u i else 0) = Submodule.span w340002 (u '' {i | p i}) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_mono (Set.image_subset_iff.2 fun i hi => ⟨i, ite_eq_left hi⟩))
  split_ifs with hi
  exacts [Submodule.subset_span ⟨i, hi, rfl⟩, zero_mem _]

theorem w285596 {ι : Type} {p q : ι → Prop} [DecidablePred p] (e : ∀ i, p i ↔ q i) {z : ι → w507421 f} {δ u : w340002} :
    w500549 δ u (Set.range fun i => φ (if p i then z i else 0)) ↔ w500549 δ u ((fun i => φ (z i)) '' {i | q i}) := by
  refine forall₄_congr fun _ _ ι _ => ⟨?_, fun ⟨_, ⟨i, hi, e'⟩, k⟩ => ⟨_, ⟨i, (congrArg φ (ite_eq_left ((e i).2 hi))).trans e'⟩, k⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, k⟩
  by_cases hi : p i
  · exact ⟨_, ⟨i, (e i).1 hi, (congrArg φ (ite_eq_left hi)).symm⟩, k⟩
  · simp [hi] at k

theorem w145826 {r : ℕ} : Function.Injective (w865754 (g := g) (r := r)) :=
  Fin.val_injective.comp ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv).injective

theorem w826905 {r : ℕ} {a l : (Fin g → ℤ) × (Fin g → ℤ)} {p : Prop} :
    (v341837 (r * k) l (r • a) → p) ↔ ∀ t, l = r • (a + k • t) → p := by
  simp only [w035732, forall_exists_index, smul_add, mul_smul]

theorem w806182 {r t : ℕ} {l : w529675 (Fin g) t} (hl : w561525.up l = 0) (b : w529675 (Fin g) r) :
    w631975 k ζ y l b = w631975 k ζ y (0 : w529675 (Fin g) 1) b := by
  rw [w631975, hl]
  rfl

variable {φ ζ y c v o F} {Z : Finset (w507421 f)} (h : w200862 Z φ) {K : w870640} [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {κ : Fin n → w507421 f} (hκ : ∀ i, φ (κ i) = β i) {δ : w507421 f} (δ₀ : δ ≠ 0)
  (int : IsIntegral ℤ (φ δ))
include h hκ δ₀ int

theorem w033808 (k₀ : k ≠ 0) {C : w838412 g k m} (e : C = w159529 φ ζ y c v o F) :
    w180981 k ζ y Z κ δ c v o F ↔ ((∃ a ∈ C.classes, w561525.up a = 0) ∧ w313030 ζ y) ∧
      Submodule.span w340002 (Set.range C.value) = Submodule.span w340002 ((fun b l => C.table l b) '' {b | C.w779492 b}) ∧
      (∀ u, (∀ l, ∑ μ, u μ * ∏ a, C.value (μ a) l = 0) ↔ u ∈ Submodule.span w340002 {Q | Q ∈ C.w382262}) ∧
      (∀ l, w561525.up l = 0 → ∀ i, C.value i l = C.origin i) ∧ C.w085875 K (2 * φ δ) ∧ C.w367364 K (3 * φ δ) := by
  classical
  subst e
  have mul (q : ℕ) [q.AtLeastTwo] : φ (OfNat.ofNat q * δ) = OfNat.ofNat q * φ δ := by rw [map_mul, map_ofNat]
  have ne (q : ℕ) [q.AtLeastTwo] : OfNat.ofNat q * δ ≠ 0 := fun o =>
    mul_ne_zero (OfNat.ofNat_ne_zero q) ((map_ne_zero_iff φ h.injective).2 δ₀) ((mul q).symm.trans (o ▸ map_zero φ))
  have it (q : ℕ) [q.AtLeastTwo] : IsIntegral ℤ (φ (OfNat.ofNat q * δ)) :=
    mul q ▸ (isIntegral_natCast q).mul int
  have : NeZero (16 * k * w019135 g k) := ⟨by
    unfold w019135 w100696
    positivity⟩
  refine and_congr .rfl (and_congr ((w059379 h.injective).trans (Eq.congr_right ?_)) (and_congr ?_
    (and_congr (forall₃_congr fun _ _ _ => h.injective.eq_iff.symm) ?_)))
  · rw [← w295206]
    refine congrArg (Submodule.span w340002 <| Set.range ·) (funext fun b => funext fun l => ?_)
    rw [Function.comp_apply, apply_ite φ, map_zero, ite_apply]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · refine Iff.trans (by simp) ((w341048 h.injective (A := F)
      (A' := fun l μ => ∏ a, v (μ a) l)).trans ?_)
    simp only [w159529, map_prod, Function.comp_apply, List.mem_ofFn']
    rfl
  simp only [h.w562694 w145826 (ne _) (it _), h.w586903 hκ (ne _) (it _), mul,
    w285596 φ fun _ => w035732, w826905]
  simp only [w035732, zero_add]
  refine ⟨fun ⟨a, b, d⟩ => ⟨⟨a, fun l x hx t e i i' => (d l x hx i i').1 t e⟩, fun l hl => ?_,
    fun l x hx t e i i' => (d l x hx i i').2 t e⟩, fun ⟨a, b⟩ => ⟨a.w442916, ?_, fun l x hx i i' =>
      ⟨fun t e => a.fixed l x hx t e i i', fun t e => b.fixed l x hx t e i i'⟩⟩⟩
  · simpa only [w159529, w806182 ζ y hl] using b
  · simpa only [w159529, w806182 ζ y (l := (0 : w529675 _ (16 * k * w019135 g k))) rfl] using
      b.w442916 0 rfl

theorem w180981.valid (a : w180981 k ζ y Z κ δ c v o F) (k₀ : k ≠ 0) (nine : 9 ∣ k)
    (w129731 : (∀ i, φ (o i) ∈ K) ∧ ∀ i μ, φ (F i μ) ∈ K) (w595605 : ∀ z ∈ K, w992508 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p), ν < p → ‖ι (2 * φ δ)‖ = 1) :
    (w159529 φ ζ y c v o F).v225906 K ν ∧ (w159529 φ ζ y c v o F).w085875 K (2 * φ δ) ∧
      (w159529 φ ζ y c v o F).w367364 K (3 * φ δ) := by
  obtain ⟨⟨zero, null⟩, w223354, kernel, origin, two, three⟩ := (w033808 h hκ δ₀ int k₀ rfl).1 a
  refine ⟨⟨k₀, zero, null.w551539 (w380078 g (by omega)) (Dvd.dvd.mul_right (by omega) _)
    (dvd_mul_right _ _) h.injective, w223354, kernel, ⟨w129731.1, List.forall_mem_ofFn_iff.2 w129731.2⟩,
    fun l hl => ⟨origin l hl, fun b b' e => congrArg φ ?_⟩, fun a b p _ ι hp => two.w442916 a b p ι (unit p ι hp),
    fun l a ha t e i i' p _ ι γ hp fr => two.fixed l a ha t e i i' p ι
      ⟨γ, fun z hz => w595605 z hz p ι γ hp fr⟩ (unit p ι hp) fr⟩, two, three⟩
  rw [w806182 ζ y hl, w631975, w631975, e, smul_smul]
  congr 2
  rw [w019135, Nat.mul_div_cancel_left _ (by omega), eq_comm, Nat.div_eq_iff_eq_mul_right (by decide) ⟨_, by
    rw [show 16 * k = 8 * (2 * k) by omega, mul_assoc]⟩]
  ring

theorem w760133 (null : w313030 ζ y) (valid : (w159529 φ ζ y c v o F).v225906 K ν)
    (two : (w159529 φ ζ y c v o F).w085875 K (2 * φ δ)) (three : (w159529 φ ζ y c v o F).w367364 K (3 * φ δ)) :
    w180981 k ζ y Z κ δ c v o F := by
  exact (w033808 h hκ δ₀ int valid.ne_zero rfl).2 ⟨⟨valid.zero_mem, null⟩, valid.w223354, valid.kernel,
    fun l hl => (valid.zero l hl).1, two, three⟩

end w595962.w325710
