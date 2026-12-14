module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section

namespace v921748.M
open Filter Topology Set

def v445937 {Y : Type} (d : Y → Y → ℝ) (x y : Y) (r : ℝ) (c : Y) : Prop :=
  d x c = r * d x y ∧ d c y = (1 - r) * d x y

structure w879582 (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) : Prop where
  self : ∀ {Y d}, S Y d → ∀ x, d x x = 0
  comm : ∀ {Y d}, S Y d → ∀ x y, d x y = d y x
  w881442 : ∀ {Y d}, S Y d → ∀ x y z, d x z ≤ d x y + d y z
  pull : ∀ {X Y d}, S Y d → ∀ f : X → Y, S X fun a b => d (f a) (f b)
  scale : ∀ {Y d}, S Y d → ∀ s : ℝ, 0 < s → S Y fun a b => s * d a b
  lim : ∀ {Y ι : Type} {d} (F : Filter ι) [F.NeBot] (e : ι → Y → Y → ℝ), (∀ i, S Y (e i)) →
    (∀ a b, Tendsto (fun i => e i a b) F (𝓝 (d a b))) → S Y d
  w345583 : ∀ {Y d}, S Y d → ∀ a c b b' e e', ∃ K : ℝ, ∀ m v : ℕ, v ≤ m → ∃ l : ℝ,
    l * d a c + m * d b e ≤ K + max (l * (d a b + d b b' + d b' c) + m * d b' e + (v + 1) * d b b')
      (l * (d a e + d e e' + d e' c) + m * d b e' - v * d e e')
  sat : ∀ {Y d}, S Y d → ∃ (Z : Type) (d' : Z → Z → ℝ) (i : Y → Z) (m : Y → Y → ℝ → Z), S Z d' ∧
    (∀ u v, d' (i u) (i v) = d u v) ∧ (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, v445937 d' (i x) (i y) r (m x y r)) ∧
    (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, d' (m x y r) (m x y r') ≤ |r - r'| * d x y) ∧
    ∀ x y x' y', ∀ r ∈ Icc (0:ℝ) 1, d' (m x y r) (m x' y' r) ≤ (1 - r) * d x x' + r * d y y'

variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : w879582 S) {Y : Type} {d : Y → Y → ℝ}
include I

lemma w879582.o153732 (h : S Y d) (x y) : 0 ≤ d x y := by
  have := I.w881442 h x y x
  rw [I.self h, I.comm h y x] at this
  linarith

lemma w879582.w187560 (h : S Y d) {a c b b' e e'} (h1 : d a b + d b b' + d b' c = d a c)
    (h2 : d a e + d e e' + d e' c = d a c) (h3 : d b b' = d e e') :
    2 * d b e ≤ d b' e + d b e' := by
  wlog hl : d b' e ≤ d b e' generalizing b b' e e'
  · have := this h2 h1 h3.symm (by rw [I.comm h e' b, I.comm h e b']; linarith)
    rw [I.comm h e b, I.comm h e' b, I.comm h e b'] at this
    linarith
  have t1 := I.w881442 h b b' e
  have t2 := I.w881442 h b e' e
  have w823203 := I.w881442 h b b' e'
  have w748634 := I.w881442 h b' e e'
  rw [I.comm h e' e, ← h3] at t2
  rw [← h3] at w748634
  rcases (I.o153732 h b b').eq_or_lt with h0 | hδ
  · rw [← h0] at t1 t2
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ * (2 * d b b') = d b e' - d b' e := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have w965683 : 0 ≤ θ := by nlinarith
  have w663229 : θ ≤ 1 := by nlinarith
  obtain ⟨K, hK⟩ := I.w345583 h a c b b' e e'
  have key : ∀ m : ℕ, (m : ℝ) * d b e ≤ K + d b b' + m * ((d b' e + d b e') / 2) := by
    intro m
    have hv1 : (⌊θ * m⌋₊ : ℝ) ≤ θ * m := Nat.floor_le (by positivity)
    have w291978 := Nat.lt_floor_add_one (θ * m)
    obtain ⟨l, hl'⟩ :=
      hK m ⌊θ * m⌋₊ (Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) w663229))
    rw [h1, h2, ← h3] at hl'
    have p1 := mul_le_mul_of_nonneg_right hv1 hδ.le
    have p2 := mul_le_mul_of_nonneg_right w291978.le hδ.le
    have w042049 : θ * m * d b b' = m * (d b e' - d b' e) / 2 := by linear_combination (m : ℝ) / 2 * hθ
    rcases le_max_iff.1 (sub_le_iff_le_add'.2 hl') with H | H <;> linarith
  by_contra hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((K + d b b') / (d b e - (d b' e + d b e') / 2))
  rw [div_lt_iff₀ (by linarith)] at hm
  linarith [key m]

lemma w879582.v584265 (h : S Y d) {x y r c c'} (h1 : v445937 d x y r c)
    (h2 : v445937 d x y r c') : d c c' = 0 := by
  obtain ⟨Z, D, i, m, w512847, hi, hm, hl, -⟩ := I.sat h
  have hD := I.o153732 w512847
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - r) * d x y := ⟨_, rfl⟩
  have bound : ∀ M : ℕ, 0 < M → d c c' ^ 2 * M ≤ 2 * ρ ^ 2 := by
    intro M hM
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
    obtain ⟨q, hq⟩ : ∃ q, q = ρ / M := ⟨_, rfl⟩
    have hMq : M * q = ρ := by rw [hq]; field_simp
    have key : ∀ c, v445937 d x y r c → ∀ j : ℕ, j ≤ M → D (i y) (m y c (j / M)) = j * q ∧
        D (i x) (m y c (j / M)) = d x y - j * q ∧ D (m y c (j / M)) (i c) = ρ - j * q := by
      intro c hc j hj
      obtain ⟨e1, e2⟩ :=
        hm y c (j / M) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hM'.le⟩
      rw [hi, I.comm h y c, hc.2, ← hρ] at e1 e2
      have t := I.w881442 w512847 (i x) (i c) (m y c (j / M))
      have t' := I.w881442 w512847 (i x) (m y c (j / M)) (i y)
      rw [hi, hc.1, I.comm w512847 (i c)] at t
      rw [hi, I.comm w512847 _ (i y)] at t'
      have : (j : ℝ) / M * ρ = j * q := by rw [hq]; ring
      refine ⟨by rw [e1, this], le_antisymm (by linarith) (by linarith), by rw [e2]; linarith⟩
    have step : ∀ c, v445937 d x y r c → ∀ j : ℕ, j + 1 ≤ M →
        D (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) = q := by
      intro c hc j hj
      have a1 := (key c hc (j + 1) hj).1
      have a0 := (key c hc j (by omega)).1
      have t := I.w881442 w512847 (i y) (m y c (j / M)) (m y c ((j + 1 : ℕ) / M))
      have u := hl y c (((j + 1 : ℕ) : ℝ) / M)
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hM'.le⟩ (j / M)
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : j ≤ M)) hM'.le⟩
      rw [I.comm h y c, hc.2, ← hρ, show ((j + 1 : ℕ) : ℝ) / M - j / M = 1 / M by push_cast; ring,
        abs_of_pos (by positivity)] at u
      rw [I.comm w512847 (m y c (j / M))] at t
      have : 1 / (M : ℝ) * ρ = q := by rw [hq]; ring
      push_cast at a1 t u ⊢
      exact le_antisymm (by linarith) (by linarith)
    have edge : ∀ a b : ℕ, a ≤ M → b ≤ M → a = 0 ∨ b = 0 →
        D (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ q ^ 2 * (((a : ℝ) - b) ^ 2 + a + b) := by
      intro a b ha hb h0
      have w488808 := (key c h1 a ha).1
      have t := I.w881442 w512847 (m y c (a / M)) (i y) (m y c' (b / M))
      rw [I.comm w512847 _ (i y), w488808, (key c' h2 b hb).1] at t
      have h0 : (a : ℝ) * b * q ^ 2 = 0 := by rcases h0 with rfl | rfl <;> simp
      nlinarith [pow_le_pow_left₀ (hD _ _) t 2, hD (i y) (m y c (a / M)),
        mul_nonneg (sq_nonneg q) (add_nonneg a.cast_nonneg b.cast_nonneg)]
    have chain : ∀ n a b : ℕ, a + b ≤ n → a ≤ M → b ≤ M →
        D (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ q ^ 2 * (((a : ℝ) - b) ^ 2 + a + b) := by
      intro n
      induction n with
      | zero => exact fun a b hab ha hb => edge a b ha hb (by omega)
      | succ n ih =>
        intro a b hab ha hb
        by_cases h0 : a = 0 ∨ b = 0
        · exact edge a b ha hb h0
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have f1 := ih a (b + 1) (by omega) (by omega) hb
        have f2 := ih (a + 1) b (by omega) ha (by omega)
        obtain ⟨w799640, w255919, -⟩ := key c h1 (a + 1) ha
        obtain ⟨w400460, w327843, -⟩ := key c h1 a (by omega)
        obtain ⟨w767668, w869242, -⟩ := key c' h2 (b + 1) hb
        obtain ⟨w177186, w544793, -⟩ := key c' h2 b (by omega)
        have w537118 := step c h1 a ha
        have w582664 := step c' h2 b hb
        have w := I.w187560 w512847 (a := i x) (c := i y) (h1 := by
          rw [w255919, w537118, I.comm w512847 (m y c (a / M)) (i y), w400460, hi]; push_cast; ring) (h2 := by
          rw [w869242, w582664, I.comm w512847 (m y c' (b / M)) (i y), w177186, hi]; push_cast; ring)
          (w537118.trans w582664.symm)
        have hle : D (m y c ((a + 1 : ℕ) / M)) (m y c' ((b + 1 : ℕ) / M)) ≤
            (D (m y c (a / M)) (m y c' ((b + 1 : ℕ) / M)) +
              D (m y c ((a + 1 : ℕ) / M)) (m y c' (b / M))) / 2 := by linarith
        have := pow_le_pow_left₀ (hD _ _) hle 2
        push_cast at f1 f2 this ⊢
        nlinarith [sq_nonneg (D (m y c (a / M)) (m y c' (((b : ℝ) + 1) / M)) -
          D (m y c (((a : ℝ) + 1) / M)) (m y c' (b / M)))]
    have e := chain (M + M) M M le_rfl le_rfl le_rfl
    have w484959 := (key c h1 M le_rfl).2.2
    have w319362 := (key c' h2 M le_rfl).2.2
    rw [hMq, sub_self] at w484959 w319362
    have t := I.w881442 w512847 (i c) (m y c (M / M)) (i c')
    have t' := I.w881442 w512847 (m y c (M / M)) (m y c' (M / M)) (i c')
    rw [hi, I.comm w512847 (i c), w484959, zero_add] at t
    rw [w319362, add_zero] at t'
    have := pow_le_pow_left₀ (I.o153732 h c c') (t.trans t') 2
    rw [← hMq]
    nlinarith [mul_le_mul_of_nonneg_right (this.trans e) hM'.le]
  by_contra w713276
  have hpos : 0 < d c c' ^ 2 := pow_pos (lt_of_le_of_ne (I.o153732 h c c') (Ne.symm w713276)) 2
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ρ ^ 2 / d c c' ^ 2)
  have w646646 : 0 < M := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hM)
  rw [div_lt_iff₀ hpos] at hM
  linarith [bound M w646646]

lemma w879582.conv (h : S Y d) {x y x' y' r c c'} (hr : r ∈ Icc (0:ℝ) 1) (h1 : v445937 d x y r c)
    (h2 : v445937 d x' y' r c') : d c c' ≤ (1 - r) * d x x' + r * d y y' := by
  obtain ⟨Z, D, i, m, w512847, hi, hm, -, hc⟩ := I.sat h
  have tr : ∀ {a b c}, v445937 d a b r c → D (i c) (m a b r) = 0 := fun hd =>
    I.v584265 w512847 (by unfold v445937; rw [hi, hi, hi]; exact hd) (hm _ _ r hr)
  have t1 := I.w881442 w512847 (i c) (m x y r) (i c')
  have t2 := I.w881442 w512847 (m x y r) (m x' y' r) (i c')
  rw [hi, tr h1] at t1
  rw [I.comm w512847 (m x' y' r) (i c'), tr h2] at t2
  linarith [hc x y x' y' r hr]

lemma w879582.w821715 (h : S Y d) (x r) : v445937 d x x r x := by
  simp [v445937, I.self h]

omit I in
lemma w973788 {ι T : Type} (U : Ultrafilter ι) (f : ι → T → ℝ) (h : ∀ t, ∃ C, ∀ᶠ i in U, |f i t| ≤ C) :
    ∃ g : T → ℝ, ∀ t, Tendsto (fun i => f i t) U (𝓝 (g t)) := by
  choose C hC using h
  have : ∀ t, ∃ x, Tendsto (fun i => f i t) U (𝓝 x) := fun t => by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C t) (b := C t)).ultrafilter_le_nhds
      (U.map fun i => f i t) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact (hC t).mono fun i hi => abs_le.1 hi)
    exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩
  choose g hg using this
  exact ⟨g, hg⟩

end v921748.M

namespace v921748.M
open Filter Topology Set
variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : w879582 S) {Y : Type} {d : Y → Y → ℝ}

def w207321 (d : Y → Y → ℝ) (γ : ℝ → Y) : Prop :=
  ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s - t|
def w931289 (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (L : ℝ → ℝ) : Prop :=
  ∃ (Y : Type) (d : Y → Y → ℝ) (A : Y) (γ : ℝ → Y), S Y d ∧ w207321 d γ ∧ ∀ s, L s = d (γ s) A
def w536022 (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (N : ℝ × ℝ → ℝ) : Prop :=
  S (ℝ × ℝ) (fun u v => N (u - v)) ∧ (∀ r : ℝ, 0 ≤ r → ∀ v, N (r • v) = r * N v) ∧ N (1, 0) = 1

lemma w207321.v964276 {γ} (h : w207321 d γ) {s t r u} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hu : u = (1 - r) * s + r * t) : v445937 d (γ s) (γ t) r (γ u) := by
  subst hu
  have hu : (1 - r) * s + r * t ∈ Icc (-1 : ℝ) 2 := by
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
  unfold v445937
  constructor
  · rw [h _ hs _ hu, h _ hs _ ht, show s - ((1 - r) * s + r * t) = r * (s - t) by ring, abs_mul,
      abs_of_nonneg hr.1]
  · rw [h _ hu _ ht, h _ hs _ ht, show (1 - r) * s + r * t - t = (1 - r) * (s - t) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hr.2)]
include I

lemma w931289.w994276 {L} (h : w931289 S L) {s t} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) :
    L s ≤ L t + |s - t| := by
  obtain ⟨Y, d, A, γ, hY, hγ, hL⟩ := h
  rw [hL, hL, ← hγ s hs t ht, add_comm]
  exact I.w881442 hY _ _ _
lemma w931289.w026007 {L} (h : w931289 S L) : ConvexOn ℝ (Icc (-1) 2) L := by
  refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  obtain ⟨Y, d, A, γ, hY, hγ, hL⟩ := h
  simp only [smul_eq_mul, hL]
  exact I.conv hY ⟨hb, by linarith⟩ (hγ.v964276 hs ht ⟨hb, by linarith⟩ rfl) (I.w821715 hY A b)

lemma w931289.v187407 {L} (h : w931289 S L) : ∃ β, ∀ s, 0 ≤ s →
    Tendsto (fun e => (L (e * s) - L 0) / e) (𝓝[>] 0) (𝓝 (β * s)) := by
  have hd := (w931289.w026007 I h).hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0)
    (by rw [interior_Icc]; norm_num)
  replace hd := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))).1 hd
  refine ⟨derivWithin L (Ioi 0) 0, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simpa using tendsto_const_nhds
  have h0 := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0)).mul_const s
  rw [zero_mul] at h0
  have hm : Tendsto (fun e : ℝ => e * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (by filter_upwards [self_mem_nhdsWithin] with e he using mul_pos he hs)
  refine ((hd.comp hm).mul_const s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have : e ≠ 0 := ne_of_gt he
  have : s ≠ 0 := ne_of_gt hs
  simp only [Function.comp_apply, slope_def_field, sub_zero]
  field_simp

lemma w879582.w245231 (h : S Y d) (n : ℕ) : ∃ (Z : Type) (e : Z → Z → ℝ) (i : Y → Z) (P : ℕ → Z → Prop),
    S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k + 1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc (0:ℝ) 1 → ∃ c, P (k + 1) c ∧ v445937 e x y r c := by
  induction n with
  | zero => exact ⟨Y, d, id, fun _ _ => True, h, fun _ _ => rfl, fun _ _ => trivial,
      fun _ _ _ => trivial, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨Z, e, i, P, w512847, hi, h0, hP, hk⟩ := ih
    obtain ⟨W, e', j, m, hW, hj, hm, -⟩ := I.sat w512847
    refine ⟨W, e', j ∘ i, fun k z => k ≤ n → ∃ x, P k x ∧ j x = z, hW,
      fun u v => by simp only [Function.comp_apply, hj, hi], fun k x _ => ⟨_, h0 k x, rfl⟩,
      fun k z hz hk' => ?_, fun k hk' x y r hx hy hr => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hz (by omega)
      exact ⟨x, hP k x hx, rfl⟩
    · obtain ⟨x0, hx0, rfl⟩ := hx (by omega)
      obtain ⟨w253539, hy0, rfl⟩ := hy (by omega)
      rcases Nat.lt_or_ge k n with hlt | w112245
      · obtain ⟨c, hc, hd⟩ := hk k hlt x0 w253539 r hx0 hy0 hr
        refine ⟨j c, fun _ => ⟨c, hc, rfl⟩, ?_⟩
        unfold v445937 at hd ⊢
        rw [hj, hj, hj]
        exact hd
      · exact ⟨m x0 w253539 r, fun h' => absurd h' (by omega), hm x0 w253539 r hr⟩

def w488775 (d : Y → Y → ℝ) (o : Y) (z : ℝ → Y) : Prop := ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), d o (z e) ≤ e * C

lemma w488775.v376620 (h : S Y d) {o z z'} (hz : w488775 d o z) {g : ℝ → ℝ} {c} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (H : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z e) (z' e) ≤ e * g e) : w488775 d o z' := by
  obtain ⟨C, hC⟩ := hz
  refine ⟨C + (c + 1), ?_⟩
  filter_upwards [hC, H, hg.eventually (gt_mem_nhds (lt_add_one c)), self_mem_nhdsWithin]
    with e h1 h2 h3 h4
  have h4 : 0 < e := h4
  linarith [I.w881442 h o (z e) (z' e), mul_le_mul_of_nonneg_left h3.le h4.le]

lemma w879582.v439092 (h : S Y d) (o : Y) : ∃ w : {z // w488775 d o z} → {z // w488775 d o z} → ℝ, S _ w ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ e * g e) → w z z' ≤ c) ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), e * g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    ∀ z z' y y', (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y' ∧
      ∀ r, (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) = r * d (y.1 e) (y'.1 e)) →
        w z z' = r * w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hpos : ∀ᶠ e in (U : Filter ℝ), 0 < e := hU self_mem_nhdsWithin
  obtain ⟨g, hg⟩ := w973788 U (fun e (p : {z // w488775 d o z} × {z // w488775 d o z}) =>
    e⁻¹ * d (p.1.1 e) (p.2.1 e)) (by
      rintro ⟨⟨z, C, hC⟩, ⟨z', C', hC'⟩⟩
      refine ⟨C + C', hU ?_⟩
      filter_upwards [hC, hC', self_mem_nhdsWithin] with e h1 h2 h3
      have h3 : 0 < e := h3
      have := I.w881442 h (z e) o (z' e)
      rw [I.comm h (z e) o] at this
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 h3.le) (I.o153732 h _ _)), inv_mul_le_iff₀ h3]
      linarith)
  refine ⟨fun z z' => g (z, z'), ?_, fun z z' g' c hg' H => ?_, fun z z' g' c hg' H => ?_,
    fun z z' y y' H => ⟨?_, fun r H' => ?_⟩⟩
  · refine I.lim (U : Filter ℝ) (fun e => if 0 < e then fun a b => e⁻¹ * d (a.1 e) (b.1 e)
      else fun a b => d (a.1 e) (b.1 e)) (fun e => ?_) (fun a b => (hg (a, b)).congr' ?_)
    · split_ifs with he
      · exact I.scale (I.pull h fun a : {z // w488775 d o z} => a.1 e) _ (inv_pos.2 he)
      · exact I.pull h fun a : {z // w488775 d o z} => a.1 e
    · filter_upwards [hpos] with e he
      simp [he]
  · refine le_of_tendsto_of_tendsto (hg (z, z')) (hg'.mono_left hU) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    rw [inv_mul_le_iff₀ h2]
    exact h1
  · refine le_of_tendsto_of_tendsto (hg'.mono_left hU) (hg (z, z')) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    rw [le_inv_mul_iff₀ h2]
    exact h1
  · refine le_of_tendsto_of_tendsto (hg (z, z')) (hg (y, y')) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h2.le)
  · refine tendsto_nhds_unique_of_eventuallyEq (hg (z, z')) ((hg (y, y')).const_mul r) ?_
    filter_upwards [hU H'] with e h1
    simp only [h1]
    ring

lemma w931289.w098123 {L} (hL : w931289 S L) : ∃ w : ℝ × ℝ → ℝ × ℝ → ℝ, S _ w ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, v445937 w x y r ((1 - r) • x + r • y)) ∧
    (∀ s t t', 0 ≤ s → 0 ≤ t → t ≤ t' → w (s, t) (s, t') = (t' - t) * L 0) ∧
    (∀ s s' t, 0 ≤ s → 0 ≤ s' → 0 ≤ t → w (s, t) (s', t) ≤ |s - s'|) ∧
    (∀ s s', 0 ≤ s → 0 ≤ s' → |s - s'| ≤ w (s, 0) (s', 0)) ∧
    ∀ a ∈ Ico (-1:ℝ) 2, w (1 + a, 0) (1, 1) ≤ L a := by
  obtain ⟨β, hβ⟩ := w931289.v187407 I hL
  have w994276 : ∀ {s t : ℝ}, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → L s ≤ L t + |s - t| :=
    w931289.w994276 I hL
  obtain ⟨Y, d, A, γ, hY, hγ, w546845⟩ := hL
  obtain ⟨Z, D, i, P, w512847, hi, hP0, hPs, hk⟩ := I.w245231 hY 3
  haveI : Nonempty Z := ⟨i A⟩
  choose! m w780938 w413249 using hk
  have hD := I.o153732 w512847
  have hDA : ∀ s, D (i (γ s)) (i A) = L s := fun s => by rw [hi, w546845]
  have w207494 : ∀ s t, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → D (i (γ s)) (i (γ t)) = |s - t| :=
    fun s t hs ht => by rw [hi, hγ s hs t ht]
  have w929348 : ∀ {s t r u}, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → r ∈ Icc (0 : ℝ) 1 →
      u = (1 - r) * s + r * t → v445937 D (i (γ s)) (i (γ t)) r (i (γ u)) := fun hs ht hr hu => by
    have := hγ.v964276 hs ht hr hu
    unfold v445937 at this ⊢
    rwa [hi, hi, hi]
  have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have pos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have w942729 : ∀ c : ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ), e * c ≤ 1 := fun c =>
    (he0.mul_const c).eventually (ge_mem_nhds (by simp))
  have hLc : ∀ s, 0 ≤ s → Tendsto (fun e => L (e * s)) (𝓝[>] 0) (𝓝 (L 0)) := fun s hs => by
    have := ((hβ s hs).mul he0).const_add (L 0)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [pos] with e he
    rw [div_mul_cancel₀ _ he.ne']
    ring
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ → Z, ∀ s t e, G s t e = m 0 (i (γ (e * s))) (i A) (e * t) :=
    ⟨_, fun _ _ _ => rfl⟩
  have w341874 : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ᶠ e in 𝓝[>] (0 : ℝ), P 1 (G s t e) ∧
      v445937 D (i (γ (e * s))) (i A) (e * t) (G s t e) ∧
      D (i (γ (e * s))) (G s t e) = e * t * L (e * s) ∧
      D (G s t e) (i A) = (1 - e * t) * L (e * s) := fun s t hs ht => by
    filter_upwards [pos, w942729 t] with e he w368920
    have hr : e * t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, w368920⟩
    have hd := w413249 0 (by norm_num) _ _ _ (hP0 0 (γ (e * s))) (hP0 0 A) hr
    rw [← hG] at hd
    exact ⟨by rw [hG]; exact w780938 0 (by norm_num) _ _ _ (hP0 0 _) (hP0 0 A) hr, hd,
      by rw [hd.1, hDA], by rw [hd.2, hDA]⟩
  have w048333 : ∀ s, 0 ≤ s → w488775 D (i (γ 0)) fun e => i (γ (e * s)) := fun s hs => ⟨s, by
    filter_upwards [pos, w942729 s] with e he w410163
    rw [w207494 _ _ (by norm_num) ⟨by nlinarith, by linarith⟩, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]⟩
  have w075897 : ∀ s t, 0 ≤ s → 0 ≤ t → w488775 D (i (γ 0)) (G s t) := fun s t hs ht =>
    w488775.v376620 I w512847 (w048333 s hs) ((hLc s hs).const_mul t) (by
      filter_upwards [w341874 s t hs ht] with e h
      rw [h.2.2.1, mul_assoc])
  obtain ⟨w, hw, w974735, hlo, hmono⟩ := I.v439092 w512847 (i (γ 0))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → {z // w488775 D (i (γ 0)) z}, ∀ s t, 0 ≤ s → 0 ≤ t →
      (Φ (s, t)).1 = G s t :=
    ⟨fun p => ⟨_, w075897 (max p.1 0) (max p.2 0) (le_max_right _ _) (le_max_right _ _)⟩,
      fun s t hs ht => by simp only [max_eq_left hs, max_eq_left ht]⟩
  have mid : ∀ s t : ℝ, ∀ hs : 0 ≤ s, 0 ≤ t → ∀ (z : {z // w488775 D (i (γ 0)) z}) (g1 g2 : ℝ → ℝ),
      Tendsto g1 (𝓝[>] 0) (𝓝 (t * L 0)) → Tendsto g2 (𝓝[>] 0) (𝓝 (t * L 0)) →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), P 2 (z.1 e) ∧ D (i (γ (e * s))) (z.1 e) ≤ e * g1 e ∧
        D (z.1 e) (i A) ≤ L (e * s) - e * g2 e) →
      ∃ y : {z // w488775 D (i (γ 0)) z}, (∀ᶠ e in 𝓝[>] (0 : ℝ), y.1 e = m 2 (z.1 e) (i A) (e * t)) ∧
        v445937 w ⟨_, w048333 s hs⟩ y (1 / 2) z := by
    intro s t hs ht z g1 g2 hg1 hg2 H
    have l1 : Tendsto (fun e => L (e * s) - e * g1 e) (𝓝[>] 0) (𝓝 (L 0)) := by
      simpa using (hLc s hs).sub (he0.mul hg1)
    have w079641 : Tendsto (fun e => L (e * s) - e * g2 e) (𝓝[>] 0) (𝓝 (L 0)) := by
      simpa using (hLc s hs).sub (he0.mul hg2)
    have E : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e * t ≤ 1 ∧ D (i (γ (e * s))) (z.1 e) ≤ e * g1 e ∧
        D (z.1 e) (i A) ≤ L (e * s) - e * g2 e ∧
        D (z.1 e) (m 2 (z.1 e) (i A) (e * t)) = e * t * D (z.1 e) (i A) ∧
        D (m 2 (z.1 e) (i A) (e * t)) (i A) = (1 - e * t) * D (z.1 e) (i A) := by
      filter_upwards [H, pos, w942729 t] with e h he w368920
      obtain ⟨d1, d2⟩ := w413249 2 (by norm_num) (z.1 e) (i A) (e * t) h.1 (hP0 2 A) ⟨by positivity, w368920⟩
      exact ⟨he, w368920, h.2.1, h.2.2, d1, d2⟩
    have hy : w488775 D (i (γ 0)) fun e => m 2 (z.1 e) (i A) (e * t) :=
      w488775.v376620 I w512847 z.2 (w079641.const_mul t) (E.mono fun e h => by
        rw [h.2.2.2.2.1]
        linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (mul_nonneg h.1.le ht)])
    refine ⟨⟨_, hy⟩, Eventually.of_forall fun e => rfl, ?_⟩
    have w247127 := w974735 ⟨_, w048333 s hs⟩ z g1 _ hg1 (E.mono fun e h => h.2.2.1)
    have w570230 := hlo ⟨_, w048333 s hs⟩ z g2 _ hg2 (E.mono fun e h => by
      dsimp only
      have := I.w881442 w512847 (i (γ (e * s))) (z.1 e) (i A)
      rw [hDA] at this
      linarith [h.2.2.2.1])
    have w187560 := w974735 z ⟨_, hy⟩ _ _ (w079641.const_mul t) (E.mono fun e h => by
      dsimp only
      rw [h.2.2.2.2.1]
      linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (mul_nonneg h.1.le ht)])
    have w693508 := hlo z ⟨_, hy⟩ _ _ (l1.const_mul t) (E.mono fun e h => by
      dsimp only
      have := I.w881442 w512847 (i (γ (e * s))) (z.1 e) (i A)
      rw [hDA] at this
      rw [h.2.2.2.2.1]
      linarith [mul_le_mul_of_nonneg_left (show L (e * s) - e * g1 e ≤ D (z.1 e) (i A) by
        linarith [h.2.2.1]) (mul_nonneg h.1.le ht)])
    have w850106 := hlo ⟨_, w048333 s hs⟩ ⟨_, hy⟩ _ _
      (((hLc s hs).const_mul t).add (((he0.mul_const t).const_sub 1).mul hg2)) (E.mono fun e h => by
        dsimp only
        have := I.w881442 w512847 (i (γ (e * s))) (m 2 (z.1 e) (i A) (e * t)) (i A)
        rw [hDA, h.2.2.2.2.2] at this
        linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (show 0 ≤ 1 - e * t by linarith [h.2.1])])
    have tr := I.w881442 hw ⟨_, w048333 s hs⟩ z ⟨_, hy⟩
    unfold v445937
    constructor <;> linarith
  have w255389 : ∀ x y : ℝ × ℝ, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0 : ℝ) 1,
      v445937 (fun x y => w (Φ x) (Φ y)) x y r ((1 - r) • x + r • y) := by
    rintro ⟨x1, w838305⟩ ⟨w223984, y2⟩ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ r hr
    replace hx1 : 0 ≤ x1 := hx1
    replace hx2 : 0 ≤ w838305 := hx2
    replace hy1 : 0 ≤ w223984 := hy1
    replace hy2 : 0 ≤ y2 := hy2
    obtain ⟨v1, hv1⟩ : ∃ v, v = (1 - r) * x1 + r * w223984 := ⟨_, rfl⟩
    obtain ⟨v2, w291978⟩ : ∃ v, v = (1 - r) * w838305 + r * y2 := ⟨_, rfl⟩
    rw [show (1 - r) • ((x1, w838305) : ℝ × ℝ) + r • (w223984, y2) = (v1, v2) from
      Prod.ext (by simp [hv1]) (by simp [w291978])]
    have w796739 : 0 ≤ v1 := by rw [hv1]; nlinarith [hr.1, hr.2]
    have w195533 : 0 ≤ v2 := by rw [w291978]; nlinarith [hr.1, hr.2]
    have hg1 : Tendsto (fun e => (1 - r) * (w838305 * L (e * x1)) + r * (y2 * L (e * w223984))) (𝓝[>] 0)
        (𝓝 (v2 * L 0)) := by
      convert (((hLc x1 hx1).const_mul w838305).const_mul (1 - r)).add
        (((hLc w223984 hy1).const_mul y2).const_mul r) using 2
      rw [w291978]; ring
    have hg2 : Tendsto (fun e => (L (e * v1) - L 0) / e - (1 - r) * ((L (e * x1) - L 0) / e) -
        r * ((L (e * w223984) - L 0) / e) + ((1 - r) * (w838305 * L (e * x1)) + r * (y2 * L (e * w223984))))
        (𝓝[>] 0) (𝓝 (v2 * L 0)) := by
      convert (((hβ v1 w796739).sub ((hβ x1 hx1).const_mul (1 - r))).sub
        ((hβ w223984 hy1).const_mul r)).add hg1 using 2
      rw [hv1]; ring
    obtain ⟨u, hu⟩ : ∃ u : ℝ → Z, ∀ e, u e = m 1 (G x1 w838305 e) (G w223984 y2 e) r := ⟨_, fun _ => rfl⟩
    have w459039 : ∀ᶠ e in 𝓝[>] (0 : ℝ), P 2 (u e) ∧ v445937 D (G x1 w838305 e) (G w223984 y2 e) r (u e) ∧
        D (i (γ (e * v1))) (u e) ≤ e * ((1 - r) * (w838305 * L (e * x1)) + r * (y2 * L (e * w223984))) ∧
        D (u e) (i A) ≤ L (e * v1) - e * ((L (e * v1) - L 0) / e -
          (1 - r) * ((L (e * x1) - L 0) / e) - r * ((L (e * w223984) - L 0) / e) +
            ((1 - r) * (w838305 * L (e * x1)) + r * (y2 * L (e * w223984)))) := by
      filter_upwards [w341874 x1 w838305 hx1 hx2, w341874 w223984 y2 hy1 hy2, pos, w942729 x1, w942729 w223984] with e w507285 gy he ex w445233
      have du := w413249 1 (by norm_num) _ _ r w507285.1 gy.1 hr
      rw [← hu] at du
      have c1 := I.conv w512847 hr (w929348 (s := e * x1) (t := e * w223984) (u := e * v1)
        ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩ hr (by rw [hv1]; ring)) du
      have c2 := I.conv w512847 hr du (I.w821715 w512847 (i A) r)
      rw [w507285.2.2.1, gy.2.2.1] at c1
      rw [w507285.2.2.2, gy.2.2.2] at c2
      refine ⟨by rw [hu]; exact w780938 1 (by norm_num) _ _ r w507285.1 gy.1 hr, du, c1.trans_eq (by ring),
        c2.trans_eq ?_⟩
      linear_combination div_mul_cancel₀ (L (e * v1) - L 0) he.ne' -
        (1 - r) * div_mul_cancel₀ (L (e * x1) - L 0) he.ne' -
          r * div_mul_cancel₀ (L (e * w223984) - L 0) he.ne'
    have w108786 : w488775 D (i (γ 0)) u := w488775.v376620 I w512847 (w048333 v1 w796739) hg1 (w459039.mono fun e h => h.2.2.1)
    obtain ⟨w590009, w722820, w110546⟩ := mid v1 v2 w796739 w195533 ⟨u, w108786⟩ _ _ hg1 hg2
      (w459039.mono fun e h => ⟨h.1, h.2.2.1, h.2.2.2⟩)
    obtain ⟨w916073, w594193, w469865⟩ := mid v1 v2 w796739 w195533 (Φ (v1, v2)) _ _ ((hLc v1 w796739).const_mul v2)
      ((hLc v1 w796739).const_mul v2) (by
        filter_upwards [w341874 v1 v2 w796739 w195533] with e h
        rw [hΦ v1 v2 w796739 w195533]
        exact ⟨hPs 1 _ h.1, h.2.2.1.trans_le (le_of_eq (by ring)),
          h.2.2.2.trans_le (le_of_eq (by ring))⟩)
    have hm1 := (hmono w590009 w916073 ⟨u, w108786⟩ (Φ (v1, v2)) (by
      filter_upwards [w722820, w594193, w459039, w341874 v1 v2 w796739 w195533, pos, w942729 v2] with e h1 h2 h3 h4 he ev
      rw [h1, h2, hΦ v1 v2 w796739 w195533]
      have hr : e * v2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, ev⟩
      have c := I.conv w512847 hr (w413249 2 (by norm_num) _ (i A) _ h3.1 (hP0 2 A) hr)
        (w413249 2 (by norm_num) _ (i A) _ (hPs 1 _ h4.1) (hP0 2 A) hr)
      rw [I.self w512847, mul_zero, add_zero] at c
      nlinarith [mul_nonneg hr.1 (hD (u e) (G v1 v2 e))])).1
    have z0 : w ⟨u, w108786⟩ (Φ (v1, v2)) = 0 := by
      have hc := I.conv hw ⟨by norm_num, by norm_num⟩ w110546 w469865
      rw [I.self hw] at hc
      linarith [I.o153732 hw ⟨u, w108786⟩ (Φ (v1, v2))]
    have a1 := (hmono (Φ (x1, w838305)) ⟨u, w108786⟩ (Φ (x1, w838305)) (Φ (w223984, y2)) (by
      filter_upwards [w459039] with e h
      rw [hΦ x1 w838305 hx1 hx2, hΦ w223984 y2 hy1 hy2]
      exact h.2.1.1.trans_le (mul_le_of_le_one_left (hD _ _) hr.2))).2 r (by
        filter_upwards [w459039] with e h
        rw [hΦ x1 w838305 hx1 hx2, hΦ w223984 y2 hy1 hy2]
        exact h.2.1.1)
    have a2 := (hmono ⟨u, w108786⟩ (Φ (w223984, y2)) (Φ (x1, w838305)) (Φ (w223984, y2)) (by
      filter_upwards [w459039] with e h
      rw [hΦ x1 w838305 hx1 hx2, hΦ w223984 y2 hy1 hy2]
      exact h.2.1.2.trans_le (mul_le_of_le_one_left (hD _ _) (by linarith [hr.1])))).2 (1 - r) (by
        filter_upwards [w459039] with e h
        rw [hΦ x1 w838305 hx1 hx2, hΦ w223984 y2 hy1 hy2]
        exact h.2.1.2)
    have t1 := I.w881442 hw (Φ (x1, w838305)) ⟨u, w108786⟩ (Φ (v1, v2))
    have t2 := I.w881442 hw (Φ (x1, w838305)) (Φ (v1, v2)) ⟨u, w108786⟩
    have w823203 := I.w881442 hw (Φ (v1, v2)) ⟨u, w108786⟩ (Φ (w223984, y2))
    have w748634 := I.w881442 hw ⟨u, w108786⟩ (Φ (v1, v2)) (Φ (w223984, y2))
    have cm := I.comm hw ⟨u, w108786⟩ (Φ (v1, v2))
    dsimp only [v445937]
    constructor <;> linarith
  have w429349 : ∀ s t, 0 ≤ s → 0 ≤ t → w (Φ (s, 0)) (Φ (s, t)) = t * L 0 := by
    intro s t hs ht
    have H : ∀ᶠ e in 𝓝[>] (0 : ℝ), D ((Φ (s, 0)).1 e) ((Φ (s, t)).1 e) = e * (t * L (e * s)) := by
      filter_upwards [w341874 s 0 hs le_rfl, w341874 s t hs ht] with e h0 h1
      rw [hΦ s 0 hs le_rfl, hΦ s t hs ht]
      linarith [h0.2.2.1, h1.2.2.1, I.w881442 w512847 (G s 0 e) (i (γ (e * s))) (G s t e),
        I.w881442 w512847 (i (γ (e * s))) (G s 0 e) (G s t e), I.comm w512847 (G s 0 e) (i (γ (e * s)))]
    exact le_antisymm (w974735 _ _ _ _ ((hLc s hs).const_mul t) (H.mono fun e h => h.le))
      (hlo _ _ _ _ ((hLc s hs).const_mul t) (H.mono fun e h => h.ge))
  refine ⟨fun x y => w (Φ x) (Φ y), I.pull hw Φ, w255389, fun s t t' hs ht w654578 => ?_,
    fun s s' t hs hs' ht => ?_, fun s s' hs hs' => ?_, fun a ha => ?_⟩ <;> beta_reduce
  · rcases w654578.eq_or_lt with rfl | hlt
    · rw [sub_self, zero_mul]
      exact I.self hw _
    have ht' : 0 < t' := ht.trans_lt hlt
    have hd := w255389 (s, 0) (s, t') (Prod.le_def.2 ⟨hs, le_rfl⟩) (Prod.le_def.2 ⟨hs, ht'.le⟩) (t / t')
      ⟨by positivity, (div_le_one ht').2 w654578⟩
    rw [show (1 - t / t') • ((s, 0) : ℝ × ℝ) + (t / t') • (s, t') = (s, t) from
      Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
        (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
            exact div_mul_cancel₀ _ ht'.ne')] at hd
    have h2 : w (Φ (s, t)) (Φ (s, t')) = (1 - t / t') * w (Φ (s, 0)) (Φ (s, t')) := hd.2
    rw [h2, w429349 s t' hs ht'.le]
    linear_combination (-L 0) * div_mul_cancel₀ t ht'.ne'
  · refine w974735 _ _ (fun _ => |s - s'|) _ tendsto_const_nhds ?_
    filter_upwards [w341874 s t hs ht, w341874 s' t hs' ht, pos, w942729 s, w942729 s', w942729 t] with e h1 h2 he w410163 es' w368920
    simp only [hΦ s t hs ht, hΦ s' t hs' ht]
    have c := I.conv w512847 ⟨by positivity, w368920⟩ h1.2.1 h2.2.1
    rw [I.self w512847, w207494 _ _ ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩, ← mul_sub,
      abs_mul, abs_of_pos he] at c
    nlinarith [mul_nonneg (mul_nonneg he.le ht) (mul_nonneg he.le (abs_nonneg (s - s')))]
  · refine hlo _ _ (fun _ => |s - s'|) _ tendsto_const_nhds ?_
    filter_upwards [w341874 s 0 hs le_rfl, w341874 s' 0 hs' le_rfl, pos, w942729 s, w942729 s'] with e h1 h2 he w410163 es'
    simp only [hΦ s 0 hs le_rfl, hΦ s' 0 hs' le_rfl]
    have t1 := I.w881442 w512847 (i (γ (e * s))) (G s 0 e) (i (γ (e * s')))
    rw [w207494 _ _ ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩, ← mul_sub, abs_mul,
      abs_of_pos he] at t1
    linarith [h1.2.2.1, h2.2.2.1, I.w881442 w512847 (G s 0 e) (G s' 0 e) (i (γ (e * s'))),
      I.comm w512847 (G s' 0 e) (i (γ (e * s')))]
  · obtain ⟨w350689, w158765⟩ := ha
    have w984677 : 0 ≤ 1 + a := by linarith
    refine w974735 _ _ (fun e => L a + e) _ (by simpa using he0.const_add (L a)) ?_
    filter_upwards [w341874 (1 + a) 0 w984677 le_rfl, w341874 1 1 zero_le_one zero_le_one, pos, w942729 1,
      he0.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < 2 - a))] with e h1 h2 he e1 e2
    simp only [hΦ (1 + a) 0 w984677 le_rfl, hΦ 1 1 zero_le_one zero_le_one]
    have hr : e * 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, e1⟩
    have c := I.conv w512847 hr (w929348 (s := e * 1) (t := e + a) (u := e * (1 + a))
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr (by ring)) h2.2.1
    rw [I.self w512847, hDA] at c
    have lp := w994276 (show e + a ∈ Icc (-1 : ℝ) 2 from ⟨by linarith, by linarith⟩)
      (show a ∈ Icc (-1 : ℝ) 2 from ⟨w350689, w158765.le⟩)
    rw [add_sub_cancel_right, abs_of_pos he] at lp
    linarith [h1.2.2.1, mul_le_mul_of_nonneg_left lp he.le,
      I.w881442 w512847 (G (1 + a) 0 e) (i (γ (e * (1 + a)))) (G 1 1 e),
      I.comm w512847 (G (1 + a) 0 e) (i (γ (e * (1 + a))))]

lemma w931289.flat {L} (hL : w931289 S L) : ∃ N, w536022 S N ∧ N (0, -1) = L 0 ∧
    ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  obtain ⟨w, hw, w255389, w644741, w574403, w991505, last⟩ := w931289.w098123 I hL
  have mk : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → 0 ≤ q := fun q h1 h2 => Prod.le_def.2 ⟨h1, h2⟩
  have w236842 : ∀ p q : ℝ × ℝ, 0 ≤ p → 0 ≤ q → w p q ≤ |p.1 - q.1| + |p.2 - q.2| * L 0 := by
    rintro ⟨p1, p2⟩ ⟨w087246, w105579⟩ ⟨hp1, hp2⟩ ⟨w094685, w423175⟩
    have h2 : w (w087246, p2) (w087246, w105579) = |p2 - w105579| * L 0 := by
      rcases le_total p2 w105579 with h | h
      · rw [w644741 w087246 p2 w105579 w094685 hp2 h, abs_of_nonpos (sub_nonpos.2 h)]
        ring
      · rw [I.comm hw, w644741 w087246 w105579 p2 w094685 w423175 h, abs_of_nonneg (sub_nonneg.2 h)]
    show w (p1, p2) (w087246, w105579) ≤ |p1 - w087246| + |p2 - w105579| * L 0
    linarith [I.w881442 hw (p1, p2) (w087246, p2) (w087246, w105579), w574403 p1 w087246 p2 hp1 w094685 hp2]
  have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have mono : ∀ x y z : ℝ × ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → w (x + z) (y + z) ≤ w x y := by
    intro x y z hx hy hz
    have hT : Tendsto (fun r : ℝ => (1 - r) * w x y + r * (|x.1 - y.1| + |x.2 - y.2| * L 0))
        (𝓝[>] 0) (𝓝 (w x y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun r : ℝ =>
        (1 - r) * w x y + r * (|x.1 - y.1| + |x.2 - y.2| * L 0)).tendsto' 0 _ (by simp))
    refine ge_of_tendsto hT ?_
    filter_upwards [self_mem_nhdsWithin, he0.eventually (ge_mem_nhds one_pos)] with r hr hr1
    have hr : 0 < r := hr
    have pt : ∀ u : ℝ × ℝ, (1 - r) • u + r • (u + r⁻¹ • z) = u + z := fun u => by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]
      abel
    have hz' : 0 ≤ r⁻¹ • z := smul_nonneg (inv_nonneg.2 hr.le) hz
    have d1 := w255389 x (x + r⁻¹ • z) hx (add_nonneg hx hz') r ⟨hr.le, hr1⟩
    have d2 := w255389 y (y + r⁻¹ • z) hy (add_nonneg hy hz') r ⟨hr.le, hr1⟩
    rw [pt x] at d1
    rw [pt y] at d2
    have c := I.conv hw ⟨hr.le, hr1⟩ d1 d2
    have b := w236842 (x + r⁻¹ • z) (y + r⁻¹ • z) (add_nonneg hx hz') (add_nonneg hy hz')
    simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] at b
    nlinarith [mul_le_mul_of_nonneg_left b hr.le]
  have hom : ∀ (p x : ℝ × ℝ) (l : ℝ), 1 ≤ l → 0 ≤ x → 0 ≤ p + x →
      w (p + x) x ≤ w (p + l • x) (l • x) := by
    intro p x l hl hx hpx
    have w702372 : 0 < l := by linarith
    have hm : l⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 w702372.le, inv_le_one_of_one_le₀ hl⟩
    have pt : ∀ u : ℝ × ℝ, (1 - l⁻¹) • (0 : ℝ × ℝ) + l⁻¹ • (l • u) = u := fun u => by
      rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ w702372.ne', one_smul]
    have d1 := w255389 0 (l • (p + x)) le_rfl (smul_nonneg w702372.le hpx) _ hm
    have d2 := w255389 0 (l • x) le_rfl (smul_nonneg w702372.le hx) _ hm
    rw [pt] at d1
    rw [pt] at d2
    have c := I.conv hw hm d1 d2
    rw [I.self hw, mul_zero, zero_add] at c
    have d3 := w255389 (l • x) (l • (p + x)) (smul_nonneg w702372.le hx) (smul_nonneg w702372.le hpx) _ hm
    rw [show (1 - l⁻¹) • (l • x) + l⁻¹ • (l • (p + x)) = p + l • x by
      rw [smul_smul, smul_smul, sub_mul, one_mul, inv_mul_cancel₀ w702372.ne', one_smul, sub_smul,
        one_smul]
      abel] at d3
    have w694113 := d3.1
    rw [I.comm hw (l • x) (l • (p + x))] at w694113
    rw [I.comm hw (p + l • x) (l • x), w694113]
    exact c
  have T : ∀ p x z : ℝ × ℝ, 0 < x.1 → 0 < x.2 → 0 ≤ p + x → 0 ≤ z →
      w (p + (x + z)) (x + z) = w (p + x) x := by
    intro p x z h1 h2 hpx hz
    have hx : 0 ≤ x := mk x h1.le h2.le
    have w922698 : 0 ≤ z.1 := hz.1
    have hz2 : 0 ≤ z.2 := hz.2
    refine le_antisymm ?_ ?_
    · rw [← add_assoc]
      exact mono _ _ _ hpx hx hz
    have w087246 : z.1 / x.1 * x.1 = z.1 := div_mul_cancel₀ _ h1.ne'
    have w105579 : z.2 / x.2 * x.2 = z.2 := div_mul_cancel₀ _ h2.ne'
    have r1 := mul_nonneg (div_nonneg w922698 h1.le) h2.le
    have r2 := mul_nonneg (div_nonneg hz2 h2.le) h1.le
    have w475613 : 0 ≤ (1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z) := mk _
      (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith)
      (by simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith)
    have m := mono (p + (x + z)) (x + z) _ (by rw [← add_assoc]; exact add_nonneg hpx hz)
      (add_nonneg hx hz) w475613
    rw [show p + (x + z) + ((1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z)) =
        p + (1 + (z.1 / x.1 + z.2 / x.2)) • x by abel,
      show x + z + ((1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z)) =
        (1 + (z.1 / x.1 + z.2 / x.2)) • x by abel] at m
    exact (hom p x _ (by linarith [div_nonneg w922698 h1.le, div_nonneg hz2 h2.le]) hx hpx).trans m
  have ho : ∀ p : ℝ × ℝ, (0 : ℝ) < |p.1| + 1 ∧ (0 : ℝ) < |p.2| + 1 ∧
      0 ≤ p + (|p.1| + 1, |p.2| + 1) := fun p => ⟨by positivity, by positivity,
    mk _ (by show 0 ≤ p.1 + (|p.1| + 1); linarith [neg_abs_le p.1])
      (by show 0 ≤ p.2 + (|p.2| + 1); linarith [neg_abs_le p.2])⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ × ℝ → ℝ, ∀ p x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → 0 ≤ p + x →
      N p = w (p + x) x := by
    refine ⟨fun p => w (p + (|p.1| + 1, |p.2| + 1)) (|p.1| + 1, |p.2| + 1), fun p x h1 h2 hpx => ?_⟩
    obtain ⟨c1, c2, hpc⟩ := ho p
    show w (p + (|p.1| + 1, |p.2| + 1)) (|p.1| + 1, |p.2| + 1) = w (p + x) x
    rw [← T p (|p.1| + 1, |p.2| + 1) x c1 c2 hpc (mk x h1.le h2.le),
      ← T p x (|p.1| + 1, |p.2| + 1) h1 h2 hpx (mk _ c1.le c2.le), add_comm x]
  have key : ∀ r, 0 < r → r ≤ 1 → ∀ p, N (r • p) = r * N p := by
    intro r h0 h1 p
    obtain ⟨c1, c2, hpx⟩ := ho p
    set o : ℝ × ℝ := (|p.1| + 1, |p.2| + 1)
    have hx : 0 ≤ o := mk o c1.le c2.le
    have eq : (1 - r) • o + r • (p + o) = r • p + o := by
      rw [smul_add, sub_smul, one_smul]
      abel
    have d := w255389 _ _ hx hpx r ⟨h0.le, h1⟩
    rw [eq] at d
    have hrx : 0 ≤ (1 - r) • o + r • (p + o) :=
      add_nonneg (smul_nonneg (by linarith) hx) (smul_nonneg h0.le hpx)
    rw [eq] at hrx
    rw [hN (r • p) o c1 c2 hrx, hN p o c1 c2 hpx, I.comm hw (r • p + o), d.1, I.comm hw o]
  refine ⟨N, ⟨?_, fun r hr p => ?_, ?_⟩, ?_, ?_⟩
  · refine I.lim (Filter.atTop : Filter ℕ)
      (fun n u v => w (u + ((n : ℝ), (n : ℝ))) (v + ((n : ℝ), (n : ℝ))))
      (fun n => I.pull hw fun u => u + ((n : ℝ), (n : ℝ))) (fun u v => tendsto_const_nhds.congr' ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (|u.1| + |u.2| + |v.1| + |v.2|)] with n hn
    have a1 := neg_abs_le u.1
    have a2 := neg_abs_le u.2
    have a3 := neg_abs_le v.1
    have w560602 := neg_abs_le v.2
    have w747348 := abs_nonneg u.1
    have w583709 := abs_nonneg u.2
    have w462446 := abs_nonneg v.1
    have w810668 := abs_nonneg v.2
    have e : u - v + (v + ((n : ℝ), (n : ℝ))) = u + ((n : ℝ), (n : ℝ)) := by abel
    rw [hN (u - v) (v + ((n : ℝ), (n : ℝ))) (by show 0 < v.1 + n; linarith)
      (by show 0 < v.2 + n; linarith)
      (by rw [e]; exact mk _ (by show 0 ≤ u.1 + n; linarith) (by show 0 ≤ u.2 + n; linarith)), e]
  · rcases hr.eq_or_lt with rfl | hr
    · rw [zero_smul, zero_mul, hN 0 (1, 1) one_pos one_pos
        (by rw [zero_add]; exact mk _ zero_le_one zero_le_one), zero_add, I.self hw]
    rcases le_total r 1 with h1 | h1
    · exact key r hr h1 p
    have := key r⁻¹ (inv_pos.2 hr) (inv_le_one_of_one_le₀ h1) (r • p)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
    rw [this, mul_inv_cancel_left₀ hr.ne']
  · apply le_antisymm
    · rw [hN (1, 0) (1, 1) one_pos one_pos (mk _ (by norm_num) (by norm_num))]
      have := w236842 ((1, 0) + (1, 1)) (1, 1) (mk _ (by norm_num) (by norm_num))
        (mk _ zero_le_one zero_le_one)
      norm_num at this ⊢
      linarith
    have lt : Tendsto (fun t : ℝ => 1 - 2 * t * L 0) (𝓝[>] 0) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ => 1 - 2 * t * L 0).tendsto' 0 1 (by simp))
    refine le_of_tendsto lt ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    rw [hN (1, 0) (1, t) one_pos ht (mk _ (by norm_num) (by show (0 : ℝ) ≤ 0 + t; linarith)),
      show ((1 : ℝ), (0 : ℝ)) + (1, t) = (2, t) by rw [Prod.mk_add_mk]; norm_num]
    have h0 : (1 : ℝ) ≤ w (2, 0) (1, 0) := by
      have := w991505 2 1 (by norm_num) (by norm_num)
      norm_num at this
      exact this
    linarith [I.w881442 hw (2, 0) (2, t) (1, 0), I.w881442 hw (2, t) (1, t) (1, 0),
      w644741 2 0 t (by norm_num) le_rfl ht.le, w644741 1 0 t (by norm_num) le_rfl ht.le,
      I.comm hw (1, t) (1, 0)]
  · rw [hN (0, -1) (1, 1) one_pos one_pos (mk _ (by norm_num) (by norm_num)),
      show ((0 : ℝ), (-1 : ℝ)) + (1, 1) = (1, 0) by rw [Prod.mk_add_mk]; norm_num,
      w644741 1 0 1 zero_le_one le_rfl zero_le_one]
    ring
  · rintro a ⟨w350689, w158765⟩
    rw [hN (a, -1) (1, 1) one_pos one_pos (mk _ (by show 0 ≤ a + 1; linarith) (by norm_num)),
      show ((a, -1) + (1, 1) : ℝ × ℝ) = (1 + a, 0) from Prod.ext (add_comm a 1) (by norm_num)]
    exact last a ⟨w350689, w158765⟩
end v921748.M
