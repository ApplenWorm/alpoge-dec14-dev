import P.M99558
import P.M98904
import P.M60024

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.B
open w357961 w357961.w075803 w439130.G
open w357961.w560388 (w689164 w213904 w816080)

theorem w276987 {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring

theorem w314689 {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := w276987 l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this

theorem w172913 {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem w912928 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem w276666 {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  w912928 (w912928 hx hy) hz

theorem w266644 {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h

theorem w746740 {α : Type} (l : List α) (c w689893 LT : α → ℝ) (A w692049 ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * w692049 ≤ (l.map fun f => c f * (w689893 f + LT f)).sum) :
    A * (w692049 / ℓ) ≤ (l.map fun f => c f * (w689893 f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (w689893 f / ℓ + LT f / ℓ)) = l.map fun f => c f * (w689893 f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, w172913, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le

theorem w666234 {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem w677217 {α : Type} (l : List α) (a a' g w130748 w124289 w319061 w461399 : α → ℝ) (γ w374815 w516666 k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |w319061 f - w130748 f| ≤ η) (hT : ∀ f ∈ l, |w461399 f - w124289 f| ≤ η)
    (hP1 : ∀ f ∈ l, |w319061 f| ≤ 1) (w857782 : ∀ f ∈ l, |w461399 f| ≤ 1) (hK1 : |w516666| ≤ 1) (hK : |w516666 - w374815| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * w374815 ≤ (l.map fun f => a f * g f * (w130748 f + w124289 f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * w516666 ≤ (l.map fun f => a' f * g f * (w319061 f + w461399 f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    w276987 l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    w314689 l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have w033666 := w276987 l (fun f => a' f * g f * (w319061 f + w461399 f)) (fun f => a f * g f * (w130748 f + w124289 f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have w221971 : a' f * g f * (w319061 f + w461399 f) - a f * g f * (w130748 f + w124289 f) =
          (a' f - a f) * g f * (w319061 f + w461399 f) + a f * g f * ((w319061 f - w130748 f) + (w461399 f - w124289 f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have w158765 : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |w319061 f + w461399 f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, w857782 f hf])
      have hd : |(w319061 f - w130748 f) + (w461399 f - w124289 f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [w221971]
      exact (abs_add_le _ _).trans (add_le_add (w276666 (ha' f hf) hg' hs) (w276666 w158765 hg' hd))
  have w238731 : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * w516666| ≤ l.length * (ε * k) * 1 :=
    w912928 e1 hK1
  have w063976 : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have w034486 := w912928 w063976 hK
  have w139215 : ((l.map fun f => a' f * g f).sum - γ) * w516666 - ((l.map fun f => a f * g f).sum - γ) * w374815 =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * w516666 +
        ((l.map fun f => a f * g f).sum - γ) * (w516666 - w374815) := by ring
  rw [abs_le] at w238731 w034486 w033666
  nlinarith [w238731.1, w238731.2, w034486.1, w034486.2, w033666.1, w033666.2]

def w000368 (J : ℕ → ℝ) (w513829 : Tendsto J atTop atTop) (n : ℕ) : w913560 :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, w513829, n⟩

def w395842 {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → v998482 := fun v l i => y i v l

theorem w567111 {R : w913560} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z)) ∧ b ≤ R.v115716 z ∧ R.v115716 z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (w913560.w508728 (R := R)).eventually_gt_atTop 0] with i hi w513829
    exact ⟨(le_div_iff₀ w513829).2 hi.1, (div_le_iff₀ w513829).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z)) :=
    w913560.v064218 (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩

theorem w433016 {R : w913560} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (w513829 : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.v115716 z = 0 := by
  unfold w913560.v115716
  refine w913560.v999886 ?_
  have w721042 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [w721042] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (w513829 i))
  · filter_upwards [w721042] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (w513829 i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]

theorem w553513 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (v023688 x) := by
  rw [v023688, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

theorem w773313 {R : w913560} (u : v998482) (C : ℝ) (h : ∀ i, v023688 (u i) ≤ C * R.J i) : R.v860484 u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (w553513 (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩

theorem w812180 {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = v023688 x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have w860464 : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast w860464
  rw [h1, v023688, abs_of_pos (by linarith), max_eq_right h2]

theorem w953000 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : w689164 (w667447 ι V)) : |w726233 p dep N y x x'| ≤ 1 := by
  unfold w726233
  generalize x.eval (w124998 p dep N y) = A
  generalize x'.eval (w124998 p dep N y) = B
  have h1 : Module.finrank (w080701.w702044 p) B ≤ Module.finrank (w080701.w702044 p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have w860464 := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (w080701.w702044 p) B)
  rw [abs_le, w560388.w850890]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)

theorem w098144 {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]

theorem w658269 {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩

def w140197 (T : w673368) : List (w689164 (w667447 T.ι T.V) × w689164 (w667447 T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]

theorem w065755 {T : w673368} {r : v922959 T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ w140197 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem w792713 {T : w673368} {r : v922959 T.ι T.V} (hr : r ∈ T.rules) {f : w793557 T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ w140197 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem w507819 {T : w673368} {r : v922959 T.ι T.V} (hr : r ∈ T.rules) {f : w793557 T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, w689164.atom (w667447.t r.z {f.ϖ} r.θ)) ∈ w140197 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩

theorem w199393 {T : w673368} (hT : T.v855993) {r : v922959 T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.v783589 (w667447.v364617 T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (w689164.w103885 _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩

theorem w209957 {T : w673368} (hT : T.v855993) :
    ∀ q ∈ w140197 T, q.1.v783589 (w667447.v364617 T.k) ∧ q.2.v783589 (w667447.v364617 T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((w199393 hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩

section w703009
variable {T : w673368} (hT : T.v855993) {J : ℕ → ℝ} (w513829 : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV

theorem w396755 (i : ℕ) (v : T.V) (l : T.ι) : v023688 (y i v l) ≤ 2 * J i := by
  have w532320 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have w632629 : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have w578897 : (0 : ℝ) < 1 / T.k := one_div_pos.2 w532320
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) w632629)

theorem w142526 (v : T.V) : v732368 (w000368 J w513829 T.n) T.τ (w395842 y v) := by
  intro l
  have w532320 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have w578897 : (0 : ℝ) < 1 / T.k := one_div_pos.2 w532320
  refine ⟨w773313 _ 2 fun i => w396755 hT hV i v l, ?_⟩
  have := (w567111 (R := w000368 J w513829 T.n) (z := fun i => v023688 (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)

theorem w592227 (v : T.V) (w573381 : v ∈ T.small) : G.w428059 (w000368 J w513829 T.n) (w395842 y v) := fun l =>
  ⟨w773313 _ 2 fun i => w396755 hT hV i v l,
    w433016 (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v w573381 l) fun i => (hV i).1⟩

theorem w863749 : w395842 y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl

theorem w665785 {r : v922959 T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ w395842 y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩

theorem w668418 {r : v922959 T.ι T.V} (hr : r ∈ T.rules) {f : w793557 T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.w031609 r hr).1 f hf).1

theorem w285990 {r : v922959 T.ι T.V} (hr : r ∈ T.rules) {f : w793557 T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => v023688 (y i r.z f.ϖ) / J i) ((w000368 J w513829 T.n).U : Filter ℕ)
        (𝓝 ((v921748.fin (w610146 (w395842 y) r.z f.ϖ)).depth (w000368 J w513829 T.n))) ∧
      1 / (T.k : ℝ) ≤ (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).depth (w000368 J w513829 T.n) ∧
      (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).depth (w000368 J w513829 T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have w532320 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).depth (w000368 J w513829 T.n) = (w000368 J w513829 T.n).v115716 fun i => v023688 (y i r.z f.ϖ) := by
    unfold v921748.depth
    congr 1
    funext i
    exact w812180 (w668418 hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (w000368 J w513829 T.n).J i ≤ v023688 (y i r.z f.ϖ) ∧
      v023688 (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (w000368 J w513829 T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.w031609 r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact w567111 (Eventually.of_forall hb) (one_div_pos.2 w532320).le

theorem w343245 {r : v922959 T.ι T.V} (hr : r ∈ T.rules) {f : w793557 T.ι T.V} (hf : f ∈ r.pl) :
    (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).v364617 (w000368 J w513829 T.n) := by
  have w532320 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (w000368 J w513829 T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := w668418 hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.w031609 r hr).1 f hf
    by_contra hlt
    have w860464 : y i r.z f.ϖ = 1 := by omega
    rw [w860464] at h1
    have e1 : v023688 1 = 0 := by simp [v023688]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) w532320
    linarith
  · refine w773313 _ 2 fun i => ?_
    show v023688 (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (w668418 hT hV hr hf i).le]
    exact w396755 hT hV i _ _

theorem w093814 {r : v922959 T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).w712102 (w000368 J w513829 T.n) (.fin (w610146 (w395842 y) r.z f'.ϖ))) := by
  have w683248 := w658269 (fun i => ((hV i).2.w031609 r hr).2)
  refine w683248.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((w000368 J w513829 T.n).U : Filter ℕ), Nat.Coprime (w610146 (w395842 y) r.z f.ϖ i) (w610146 (w395842 y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (w668418 hT hV hr hf i).le,
    Int.toNat_of_nonneg (w668418 hT hV hr hf' i).le]
  exact h i

end w703009

theorem w646944 {T : w673368} (hT : T.v855993) {r : v922959 T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [w694147 𝔏]
    (ev : w689164 (w667447 T.ι T.V) → 𝔏) (D : w689164 (w667447 T.ι T.V) → w689164 (w667447 T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : w793557 T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ w140197 T, |w919496.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (w693142 : ((r.pl.map fun f => a f * f.g).sum - r.γ) * w919496.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (w919496.rel (ev r.S) (ev f.P) + w919496.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (w930953 : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have w532320 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have w578897 : (0 : ℝ) < 1 / T.k := one_div_pos.2 w532320
  have hδ : 0 < δ := by rw [w930953]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast w666234 T.rules (fun r => r.pl.length) r hr
  have w344882 := w199393 hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ w140197 T, |D q.1 q.2 - w919496.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => w266644 hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := w677217 r.pl a a' (fun f => f.g) (fun f => w919496.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => w919496.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (w919496.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith [((w344882.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨w578897.le.trans (ha f hf).1, by linarith [(ha f hf).2, hτ2 f.ϖ]⟩)
    hd (fun f hf => ap _ (w792713 hr hf)) (fun f hf => ap _ (w507819 hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ (w065755 hr)) w344882.1 hδ.le hδ.le
    (w746740 r.pl (fun f => a f * f.g) _ _ _ _ ℓ hℓ w693142)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [w930953]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) w532320.le) hδ.le

theorem w502160 (X : w213904) : w915627 X := by
  intro hL hA hR T hT J y M hV
  have w532320 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have w578897 : (0 : ℝ) < 1 / T.k := one_div_pos.2 w532320
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have w513829 : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (w000368 J w513829 T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, w930953⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [w930953]; positivity
  obtain ⟨s, hs⟩ := hA (w000368 J w513829 T.n) T.dep T.τ W T.k (w395842 y) (w140197 T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (w142526 hT w513829 hV') (w209957 hT) hδ
  have w573582 := fun r (hr : r ∈ T.rules) => hR (w000368 J w513829 T.n) T.dep T.τ W s T.k (w395842 y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (w142526 hT w513829 hV') (w863749 hT hV') (w592227 hT w513829 hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (w665785 hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, w668418 hT hV' hr hf,
      w343245 hT w513829 hV' hr hf, lt_of_lt_of_le w578897 (w285990 hT w513829 hV' hr hf).2.1,
      by linarith [(w285990 hT w513829 hV' hr hf).2.2]⟩) (w093814 hT w513829 hV' hr)
  have hU : ∀ᶠ i in ((w000368 J w513829 T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |v023688 (y i r.z f.ϖ) / J i - (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).depth (w000368 J w513829 T.n)| ≤ δ := by
    refine w098144 T.rules (P := fun r i => ∀ f ∈ r.pl,
      |v023688 (y i r.z f.ϖ) / J i - (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).depth (w000368 J w513829 T.n)| ≤ δ) fun r hr => ?_
    refine w098144 r.pl (P := fun f i =>
      |v023688 (y i r.z f.ϖ) / J i - (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).depth (w000368 J w513829 T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (w285990 hT w513829 hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have w267732 := (w000368 J w513829 T.n).w150986.eventually hU
  have hnd := (w000368 J w513829 T.n).w042499 M (w773313 M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have w619423 := (W.w641148.const_mul_atTop s.w161285).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, w218794, w387345, hbg⟩ := (hs.and (w267732.and (hnd.and ((W.small s.N).and w619423)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans w387345)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, w218794, ?_, by linarith, w387345, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact w646944 hT hr (W.eval s (w395842 y)) (w726233 (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => w953000 _ _ _ _ _ _)
    (fun f => (v921748.fin (w610146 (w395842 y) r.z f.ϖ)).depth (w000368 J w513829 T.n)) (fun f => v023688 (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (w573582 r hr) (fun f hf => hd r hr f hf) (fun f hf => (w285990 hT w513829 hV' hr hf).2) w930953 hm

end w439130.B
