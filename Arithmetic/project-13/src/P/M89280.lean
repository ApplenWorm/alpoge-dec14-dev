import P.M95830
import P.M19092
import P.M10674
import P.M88122
import P.M00188

namespace w439130.w906888.w682013

def w691245 : Prop := w281456 → w669826
def w667914 : Prop := w246908
def w276543 : Prop := w669826 → v518328
def w722160 : Prop := w377374
def w121293 : Prop := w289083
def w280427 : Prop := w792634
def w619251 : Prop := w932280
def w635650 : Prop := w148753
def w920845 : Prop := w669826 → v518328 → w289083 → w274531
def w176287 : Prop := w669826 → v518328 → w289083 → w792634 → w639872
def w307327 : Prop := w669826 → w246908 → w238157
def w310130 : Prop := w669826 → w289083 → w238157 → w530675
def w255200 : Prop := w669826 → v518328 → w289083 → w595590
def w069964 : Prop := w279169
def w947767 : Prop := w669826 → v518328 → w279169 → w143386
def w268143 : Prop := v518328 → w143386 → w901559
def w797978 : Prop := v646900
def w783535 : Prop := w289083 → w792634 → w453938
def w134668 : Prop := w312431
def w092376 : Prop := w992968
def w849595 : Prop := w281456 → w965798

end w439130.w906888.w682013

noncomputable section
namespace w439130.w906888.w682013
open scoped NumberField BigOperators
open NumberField w439130.v896959

namespace w246908

variable {F : Type} [Field F] [NumberField F]

theorem w588110 (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem w008533 (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem w432398 (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (w008533 t)

theorem w560976 {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (w008533 a).le)

theorem w120012 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := by
  unfold w168457
  rw [← Real.log_mul (w008533 _).ne' (w008533 _).ne']
  refine Real.log_le_log (w008533 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (w560976 (house_nonneg _))

theorem w880773 (x y : 𝓞 F) : w168457 (x + y) ≤ w168457 x + w168457 y + 1 := by
  unfold w168457
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (w008533 _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (w008533 _) (w008533 _)).ne',
          Real.log_mul (w008533 _).ne' (w008533 _).ne']
    _ ≤ _ := by linarith

theorem w223511 (x : 𝓞 F) : w168457 (-x) = w168457 x := by
  unfold w168457
  push_cast
  simp only [house, map_neg, norm_neg]

theorem w191515 (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem w735406 (x : 𝓞 F) : 0 ≤ w370835 x :=
  div_nonneg (w588110 _) (Nat.cast_nonneg _)

theorem w936728 (x : 𝓞 F) : w370835 x ≤ w168457 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold w370835 w439130.v023688 w168457
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (w008533 _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (w191515 (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem w835727 {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : w370835 x ≤ w370835 y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold w370835 w439130.v023688
  refine div_le_div_of_nonneg_right (Real.log_le_log (w008533 _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem w690860 (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    w168457 (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold w168457
  rw [w432398, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem w671127 : 0 ≤ w848556 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold w848556 w836812
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem w119883 {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, w168457 (f i) ≤ X) : w168457 (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((w432398 _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold w168457
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (w008533 _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem w755273 {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, w168457 (f i) ≤ X) : w168457 (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, w168457 (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := w690860 (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [w120012 (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end w246908

open w246908 in
theorem w666841 : w667914 := by
  intro F _ _ x y
  exact ⟨w735406 x, w936728 x, w120012 x y, w880773 x y, w223511 x,
    fun hy hxy => w835727 hy hxy, fun N X hX hN => w690860 N hX hN,
    w671127, fun f X hX hf => ⟨w119883 f hX hf, w755273 f hf⟩⟩

end w439130.w906888.w682013

end

section

open scoped NNReal BigOperators
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466

private theorem w189509 {g : Nat.Primes → ℝ} {X : ℝ} (h : w212787 g X) {k : ℝ}
    (hk : 0 ≤ k) : w212787 (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem w341633 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : w212787 g X) (hX : X ≤ X') :
    w212787 g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem w604204 : w276543 := by
  intro mk A n S y y' hy hy'
  obtain ⟨w971534, ly, w157196⟩ := hy
  obtain ⟨w197121, w821584, w452373⟩ := hy'
  have hc := S.w727006.nonneg
  have hR : (1 : ℝ) ≤ S.w392597 := by exact_mod_cast S.one_le
  have hη := S.w890138
  obtain ⟨hcol, hdist, hip⟩ := S.w727006.box.box y y' S.w392597 S.one_le w971534 w197121 ly w821584
  have w109557 := A.w285291 w971534
  have w872993 := A.w285291 w197121
  have w736811 := A.w285291 (w971534.box w197121)
  have w463900 : Real.log (2 * S.w392597) ≤ 2 * S.w392597 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have w575453 : S.c₀ * S.w392597 * Real.log (2 * S.w392597) ≤ S.w894435 := by
    calc S.c₀ * S.w392597 * Real.log (2 * S.w392597) ≤ S.c₀ * S.w392597 * (2 * S.w392597) := by gcongr
      _ = S.w894435 := by rw [v501792.w894435]; ring
  have w045662 : 0 ≤ S.w894435 := by rw [v501792.w894435]; positivity
  have hX : w212787 (fun ℓ => A.B.v345744 ℓ y y') (2 * S.w806956 + S.w894435) := w341633 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have w376869 : 0 < 8 * (S.w392597 : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.w392597 : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).w298296 hdist (w189509 hX (k := 8 * S.w392597) (by positivity)) w376869
  have m₃ := (mk S).w298296 hip (w189509 hX (k := 4 * S.w392597) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.w392597 * (2 * S.w806956 + S.w894435)) / (8 * S.w392597 * S.η) =
        2 * (2 * S.w806956 + S.w894435) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.w392597 * (2 * S.w806956 + S.w894435)) / (4 * S.w392597 * S.η) =
        2 * (2 * S.w806956 + S.w894435) / S.η := by
      field_simp
    rw [e₈, e₄, v501792.w456622, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have w592256 : S.v159054 ^ 2 = 8 * (S.w392597 : ℝ) * S.η := Real.sq_sqrt w376869.le
    have w627932 : 0 ≤ S.v159054 := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.w420401 P y) (y := A.w420401 P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [w903466.w530770, v166225.w466093] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.w420401 P y) (A.w420401 P y') ^ 2 + S.v159054 ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ w627932]

end w439130.w906888.w682013

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803

variable {A : v166225} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma w580116 (S : v501792 A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma w262840 (S : v501792 A n) (c : σ × Fin n → ℝ) :
    w915440 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.w963999
  have step : w915440 S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold w915440
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold v376252
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have w053551 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 w053551 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right w053551 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => w580116 S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma w897131 (S : v501792 A n) (a b : σ × Fin n → ℝ≥0) :
    w113447 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := w262840 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.w963999; positivity
  unfold w113447
  by_cases h0 : 0 ≤ w915440 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma w352113 (S : v501792 A n) (a : σ × Fin n → ℝ≥0) :
    w113447 S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.w963999
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : w113447 S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (w897131 S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma w999423 (S : v501792 A n) (a : σ × Fin n → ℝ≥0) : w113447 S a a = 0 := by
  simp [w113447, w915440]

theorem w189659 : w722160 := fun S _ _ _ a b =>
  ⟨w897131 S a b, w352113 S a, w999423 S a⟩

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w903466

theorem w990194 : w920845 := by
  intro w869096 w351038 w462405 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := w869096 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.w701285 (L.and (L.and hR hR') (w351038 S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.w420401 P y) (S.v749107 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.w420401 P y') (S.v749107 w b P E) ≤ e' := h2.2 E hE
  have w681963 : 0 ≤ e' := dist_nonneg.trans d2
  have hL := w462405 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, w960052, w152636⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.v163401 P).M.F, |w225675 x - w225675 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have w749115 : w357961.v296260 ((A.v163401 P).M.Sub Unit) = 1 := (A.v163401 P).mass
  have w254702 : |w225675 y - w113447 S a 0| ≤ e := by
    rw [← A.w466093 P y, ← hna]
    exact (key _ _).trans d1
  have w850081 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.v749107 w u P E).v463997 = 0 →
      dist (A.w420401 P x) (S.v749107 w u P E) ≤ c → |x.v463997| ≤ c := fun x c u hu hx => by
    have t := w560912.w869930 w749115 (A.w420401 P x) (S.v749107 w u P E)
    rw [A.w194888, hu, sub_zero] at t
    exact t.trans hx
  have w895458 := w850081 y e a w960052 d1
  have w628554 := w850081 y' e' b hmb d2
  have w994276 : dist (A.w420401 P y) (A.w420401 P y') ≤ dist y y' := by
    simpa using (A.w586893 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, w254702, w895458⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.w420401 P y) (A.w420401 P y') (S.v749107 w a P E) (S.v749107 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have w641870 := A.w191662 P y y'
    rw [w560912.w401340 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.v296260), ← w152636]
    have w674330 := w366186 (A.w420401 P y) (A.w420401 P y') (S.v749107 w b P E)
    have w399631 := w366186 (S.v749107 w b P E) (A.w420401 P y) (S.v749107 w a P E)
    rw [w044525 (S.v749107 w b P E) (A.w420401 P y), w044525 (S.v749107 w b P E) (S.v749107 w a P E), hnb] at w399631
    rw [A.w466093] at w674330
    have hg : 0 ≤ w113447 S b 0 := Real.sqrt_nonneg _
    have m1 : w225675 y * dist (A.w420401 P y') (S.v749107 w b P E) ≤ e' * w225675 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (w603083 _)
    have w066881 : w113447 S b 0 * dist (A.w420401 P y) (S.v749107 w a P E) ≤ e * w113447 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have w894543 : e' * w225675 y ≤ e' * (w113447 S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 w254702).2]) w681963
    have w728137 : |y.v463997 * y'.v463997| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul w895458 w628554 (abs_nonneg _) ((abs_nonneg _).trans w895458)
    have w630743 := abs_le.1 w674330
    have w367541 := abs_le.1 w399631
    have w030712 := abs_le.1 w728137
    rw [abs_le]
    constructor <;> nlinarith [w630743.1, w630743.2, w367541.1, w367541.2, w030712.1, w030712.2]
  · have hc : A.w420401 P y.w219048 = (A.w420401 P y).w219048 := by
      rw [show y.w219048 = y.v933416 (-y.v463997) from rfl, A.w997375, ← A.w194888 P y]
      rfl
    have hz : (S.v749107 w a P E).w219048 = S.v749107 w a P E := by
      rw [show (S.v749107 w a P E).w219048 = (S.v749107 w a P E).v933416 (-(S.v749107 w a P E).v463997) from rfl, w960052,
        neg_zero]
      simp
    rw [← A.w466093 P y.w219048, hc, ← hna, ← hz]
    exact (key _ _).trans ((w560912.w473092 w749115 _ _).trans d1)

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560

theorem w903177 : w134668 := by
  intro X _ _ _ y z r e hr hd w575353 he
  have w881442 : w225675 y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [v758105, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [v758105, w889675, w126598, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - w225675 y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - w225675 y), sq_nonneg (e ^ 2 / r)]

end w439130.w906888.w682013

end

end
