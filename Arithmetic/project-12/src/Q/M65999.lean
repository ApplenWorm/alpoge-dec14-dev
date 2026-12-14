module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope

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
  linarith [I.w881442 h x y x, I.comm h x y, I.self h x]

lemma w879582.w187560 (h : S Y d) {a c b b' e e'} (h1 : d a b + d b b' + d b' c = d a c)
    (h2 : d a e + d e e' + d e' c = d a c) (h3 : d b b' = d e e') : 2 * d b e ≤ d b' e + d b e' := by
  wlog hw : d b' e ≤ d b e' generalizing b b' e e'
  · have := this h2 h1 h3.symm (by rw [I.comm h e' b, I.comm h e b']; linarith)
    linarith [I.comm h e' b, I.comm h e b', I.comm h b e]
  have t1 := I.w881442 h b b' e; have t2 := I.w881442 h b e e'
  rcases (I.o153732 h b b').eq_or_lt with h0 | h0
  · linarith
  obtain ⟨K, hK⟩ := I.w345583 h a c b b' e e'
  rw [h1, h2, ← h3] at hK
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (d b e' - d b' e) / (2 * d b b') := ⟨_, rfl⟩
  have w010263 : 0 ≤ θ := hθ ▸ div_nonneg (by linarith) (by linarith)
  have w507880 : θ ≤ 1 := hθ ▸ (div_le_one (by linarith)).2 (by linarith)
  have w742904 : θ * (2 * d b b') = d b e' - d b' e := by rw [hθ]; field_simp
  by_contra hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * K + 2 * d b b') / (2 * d b e - (d b' e + d b e')))
  rw [div_lt_iff₀ (by linarith)] at hm
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨l, hl⟩ := hK m ⌊θ * m⌋₊ (Nat.floor_le_of_le (by nlinarith))
  have f1 := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg w010263 m0)) h0.le
  have f2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (θ * m)).le h0.le
  have w207706 := congrArg (· * (m:ℝ)) w742904
  rcases le_max_iff.1 (sub_le_iff_le_add'.2 hl) with k | k <;> nlinarith

lemma w879582.v584265 (h : S Y d) {x y r c c'} (h1 : v445937 d x y r c) (h2 : v445937 d x y r c') : d c c' = 0 := by
  obtain ⟨Z, e, i, m, w512847, hi, m1, w066881, -⟩ := I.sat h
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - r) * d x y := ⟨_, rfl⟩
  have key : ∀ M : ℕ, 0 < M → d c c' ^ 2 ≤ (ρ / M) ^ 2 * (2 * M) := by
    intro M hM
    have M0 : (0:ℝ) < M := by exact_mod_cast hM
    have w912599 : ∀ j : ℕ, j ≤ M → (j:ℝ) / M ∈ Icc (0:ℝ) 1 := fun j hj =>
      ⟨by positivity, (div_le_one M0).2 (by exact_mod_cast hj)⟩
    have A : ∀ c, v445937 d x y r c → ∀ j : ℕ, j ≤ M → e (i y) (m y c (j / M)) = j * (ρ / M) ∧
        e (m y c (j / M)) (i c) = ρ - j * (ρ / M) := fun c hc j hj => by
      have := m1 y c _ (w912599 j hj)
      rw [v445937, hi, I.comm h y c, hc.2, ← hρ] at this
      exact ⟨by rw [this.1]; ring, by rw [this.2]; ring⟩
    have B : ∀ c, v445937 d x y r c → ∀ j : ℕ, j + 1 ≤ M →
        e (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) = ρ / M ∧
        e (i x) (m y c ((j + 1 : ℕ) / M)) + e (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) +
          e (m y c (j / M)) (i y) = e (i x) (i y) := fun c hc j hj => by
      have a1 := A c hc j (by omega); have a2 := A c hc _ hj
      have a3 := w066881 y c _ (w912599 _ hj) _ (w912599 j (by omega))
      rw [I.comm h y c, hc.2, ← hρ, show ((j + 1 : ℕ) : ℝ) / M - j / M = 1 / M by push_cast; ring,
        abs_of_pos (by positivity), one_div_mul_eq_div] at a3
      generalize m y c ((j + 1 : ℕ) / M) = u at *
      generalize m y c (j / M) = v at *
      have := I.w881442 w512847 (i y) v u; have := I.comm w512847 u v; have := I.w881442 w512847 (i x) (i c) u
      have := I.comm w512847 u (i c); have := I.comm w512847 v (i y); have := I.w881442 w512847 (i x) u (i y)
      have := I.comm w512847 u (i y); have := hi x c; have := hi x y; have := hc.1
      push_cast at a2
      constructor <;> linarith
    have C : ∀ n a b : ℕ, a + b = n → a ≤ M → b ≤ M →
        e (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ (ρ / M) ^ 2 * ((a - b) ^ 2 + a + b) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro a b hn ha hb
      have n0 := I.o153732 w512847 (m y c (a / M)) (m y c' (b / M))
      have t := I.w881442 w512847 (m y c (a / M)) (i y) (m y c' (b / M))
      rw [I.comm w512847 _ (i y), (A c h1 a ha).1, (A c' h2 b hb).1] at t
      have t := pow_le_pow_left₀ n0 t 2
      rcases a with _ | a
      · refine t.trans ?_
        simp only [Nat.cast_zero]; nlinarith [mul_nonneg (sq_nonneg (ρ / M)) (Nat.cast_nonneg (α := ℝ) b)]
      rcases b with _ | b
      · refine t.trans ?_
        simp only [Nat.cast_zero]; nlinarith [mul_nonneg (sq_nonneg (ρ / M)) (Nat.cast_nonneg (α := ℝ) (a + 1))]
      have w := I.w187560 w512847 (B c h1 a ha).2 (B c' h2 b hb).2 ((B c h1 a ha).1.trans (B c' h2 b hb).1.symm)
      have w674330 := ih _ (by omega) a (b + 1) rfl (by omega) hb
      have w399631 := ih _ (by omega) (a + 1) b rfl ha (by omega)
      have w := pow_le_pow_left₀ (by linarith) w 2
      generalize e (m y c ((a + 1 : ℕ) / M)) (m y c' ((b + 1 : ℕ) / M)) = f at *
      generalize e (m y c (a / M)) (m y c' ((b + 1 : ℕ) / M)) = f1 at *
      generalize e (m y c ((a + 1 : ℕ) / M)) (m y c' (b / M)) = f2 at *
      push_cast at *
      nlinarith [sq_nonneg (f1 - f2)]
    have c1 := C _ M M rfl le_rfl le_rfl
    have a1 := (A c h1 M le_rfl).2; have a2 := (A c' h2 M le_rfl).2
    rw [mul_div_cancel₀ _ M0.ne'] at a1 a2
    refine (pow_le_pow_left₀ (I.o153732 h _ _) ?_ 2).trans (c1.trans_eq (by ring))
    generalize m y c (M / M) = u at *
    generalize m y c' (M / M) = v at *
    linarith [hi c c', I.w881442 w512847 (i c) u (i c'), I.w881442 w512847 u v (i c'), I.comm w512847 u (i c)]
  by_contra hc
  have p : 0 < d c c' ^ 2 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ρ ^ 2 / d c c' ^ 2)
  have M0 : (0:ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have := key M (by exact_mod_cast M0)
  rw [show (ρ / M) ^ 2 * (2 * M) = 2 * ρ ^ 2 / M by field_simp, le_div_iff₀ M0] at this
  rw [div_lt_iff₀ p] at hM
  linarith

lemma w879582.conv (h : S Y d) {x y x' y' r c c'} (hr : r ∈ Icc (0:ℝ) 1) (h1 : v445937 d x y r c)
    (h2 : v445937 d x' y' r c') : d c c' ≤ (1 - r) * d x x' + r * d y y' := by
  obtain ⟨Z, e, i, m, w512847, hi, m1, -, w894543⟩ := I.sat h
  have a1 := I.v584265 w512847 (c := i c) (by simpa only [v445937, hi] using h1) (m1 x y r hr)
  have a2 := I.v584265 w512847 (c' := i c') (m1 x' y' r hr) (by simpa only [v445937, hi] using h2)
  linarith [hi c c', I.w881442 w512847 (i c) (m x y r) (i c'), I.w881442 w512847 (m x y r) (m x' y' r) (i c'), w894543 x y x' y' r hr]

lemma w879582.w821715 (h : S Y d) (x r) : v445937 d x x r x := by simp [v445937, I.self h]

omit I in
lemma w973788 {ι T : Type} (U : Ultrafilter ι) (f : ι → T → ℝ) (h : ∀ t, ∃ C, ∀ᶠ i in U, |f i t| ≤ C) :
    ∃ g : T → ℝ, ∀ t, Tendsto (fun i => f i t) U (𝓝 (g t)) := by
  have : ∀ t, ∃ g, Tendsto (fun i => f i t) U (𝓝 g) := fun t => by
    obtain ⟨C, hC⟩ := h t
    obtain ⟨g, -, hg⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map fun i => f i t)
      (le_principal_iff.2 (hC.mono fun i hi => abs_le.1 hi))
    exact ⟨g, hg⟩
  exact Classical.axiomOfChoice this

end v921748.M

namespace v921748.M
open Filter Topology Set
variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : w879582 S) {Y : Type} {d : Y → Y → ℝ}

def w207321 (d : Y → Y → ℝ) (γ : ℝ → Y) : Prop := ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s - t|
def w931289 (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (L : ℝ → ℝ) : Prop :=
  ∃ (Y : Type) (d : Y → Y → ℝ) (A : Y) (γ : ℝ → Y), S Y d ∧ w207321 d γ ∧ ∀ s, L s = d (γ s) A
def w536022 (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (N : ℝ × ℝ → ℝ) : Prop :=
  S (ℝ × ℝ) (fun u v => N (u - v)) ∧ (∀ r : ℝ, 0 ≤ r → ∀ v, N (r • v) = r * N v) ∧ N (1, 0) = 1

lemma w207321.v964276 {γ} (h : w207321 d γ) {s t r u} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) (hr : r ∈ Icc (0:ℝ) 1)
    (hu : u = (1 - r) * s + r * t) : v445937 d (γ s) (γ t) r (γ u) := by
  have : u ∈ Icc (-1:ℝ) 2 := hu ▸ convex_Icc _ _ hs ht (sub_nonneg.2 hr.2) hr.1 (by ring)
  rw [v445937, h _ hs _ this, h _ this _ ht, h _ hs _ ht, show s - u = r * (s - t) by rw [hu]; ring,
    show u - t = (1 - r) * (s - t) by rw [hu]; ring, abs_mul, abs_mul, abs_of_nonneg hr.1,
    abs_of_nonneg (sub_nonneg.2 hr.2)]
  exact ⟨rfl, rfl⟩
include I

lemma w931289.w994276 {L} (h : w931289 S L) {s t} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) : L s ≤ L t + |s - t| := by
  obtain ⟨Y, d, A, γ, h, g, hL⟩ := h
  rw [hL, hL, ← g s hs t ht, add_comm]; exact I.w881442 h ..
lemma w931289.w026007 {L} (h : w931289 S L) : ConvexOn ℝ (Icc (-1) 2) L := by
  obtain ⟨Y, d, A, γ, h, g, hL⟩ := h
  refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  simp only [hL]
  exact I.conv h ⟨hb, by linarith⟩ (g.v964276 hs ht ⟨hb, by linarith⟩ rfl) (I.w821715 h A b)

lemma w931289.v187407 {L} (h : w931289 S L) : ∃ β, ∀ s, 0 ≤ s →
    Tendsto (fun e => (L (e * s) - L 0) / e) (𝓝[>] 0) (𝓝 (β * s)) := by
  have z : (0:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  have k := MonotoneOn.tendsto_nhdsWithin_Ioo_right (f := fun x => (L x - L 0) / (x - 0)) (x := 0) (y := 2)
    ⟨1, by norm_num⟩ (fun x hx y hy hxy => (h.w026007 I).secant_mono z ⟨by linarith [hx.1], hx.2.le⟩
      ⟨by linarith [hy.1], hy.2.le⟩ hx.1.ne' hy.1.ne' hxy) ⟨-1, by
      rintro _ ⟨x, hx, rfl⟩
      have := h.w994276 I z (t := x) ⟨by linarith [hx.1], hx.2.le⟩
      rw [zero_sub, abs_neg, abs_of_pos hx.1] at this
      beta_reduce; rw [sub_zero, le_div_iff₀ hx.1]; linarith⟩
  generalize sInf (_ : Set ℝ) = β at k
  refine ⟨β, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have : Tendsto (fun e : ℝ => e * s) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_id.mul_const s).mono_left (nhdsWithin_le_nhds (a := (0:ℝ))),
      eventually_mem_nhdsWithin.mono fun e he => mul_pos he hs⟩
  refine ((k.comp this).mul_const s).congr fun e => ?_
  simp only [Function.comp, sub_zero]
  rw [← div_div, div_mul_cancel₀ _ hs.ne']

lemma w879582.w245231 (h : S Y d) (n : ℕ) : ∃ (Z : Type) (e : Z → Z → ℝ) (i : Y → Z) (P : ℕ → Z → Prop), S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k + 1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc (0:ℝ) 1 → ∃ c, P (k + 1) c ∧ v445937 e x y r c := by
  induction n with
  | zero => exact ⟨Y, d, id, fun _ _ => True, h, by simp⟩
  | succ n ih =>
    obtain ⟨Z, e, i, P, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨Z', e', j, m, w456038, w475049, w303567, -⟩ := I.sat h1
    refine ⟨Z', e', j ∘ i, fun k z => k ≤ n → ∃ x, P k x ∧ j x = z, w456038, fun u v => (w475049 ..).trans (h2 ..),
      fun k x _ => ⟨_, h3 k x, rfl⟩, fun k z hz hk => (hz (by omega)).imp fun x hx => ⟨h4 _ _ hx.1, hx.2⟩,
      fun k hk x y r hx hy hr => ?_⟩
    obtain ⟨x, hx', rfl⟩ := hx (by omega)
    obtain ⟨y, hy', rfl⟩ := hy (by omega)
    by_cases hk : k < n
    · obtain ⟨c, c1, c2⟩ := h5 k hk x y r hx' hy' hr
      exact ⟨j c, fun _ => ⟨c, c1, rfl⟩, by simpa only [v445937, w475049] using c2⟩
    · exact ⟨_, fun _ => by omega, w303567 x y r hr⟩

def w488775 (d : Y → Y → ℝ) (o : Y) (z : ℝ → Y) : Prop := ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), d o (z e) ≤ e * C

lemma w488775.v376620 (h : S Y d) {o z z'} (hz : w488775 d o z) {g : ℝ → ℝ} {c} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (H : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z e) (z' e) ≤ e * g e) : w488775 d o z' := by
  obtain ⟨C, hC⟩ := hz
  refine ⟨C + (c + 1), ?_⟩
  filter_upwards [hC, H, hg.eventually (gt_mem_nhds (lt_add_one c)), self_mem_nhdsWithin] with e a b c d
  nlinarith [I.w881442 h o (z e) (z' e), mul_le_mul_of_nonneg_left c.le (le_of_lt d)]

lemma w879582.v439092 (h : S Y d) (o : Y) : ∃ w : {z // w488775 d o z} → {z // w488775 d o z} → ℝ, S _ w ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) → (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ e * g e) → w z z' ≤ c) ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) → (∀ᶠ e in 𝓝[>] (0:ℝ), e * g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    ∀ z z' y y', (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y' ∧
      ∀ r, (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) = r * d (y.1 e) (y'.1 e)) → w z z' = r * w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨w, hw⟩ := w973788 U (fun e (t : {z // w488775 d o z} × {z // w488775 d o z}) => d (t.1.1 e) (t.2.1 e) / e) fun t => by
    obtain ⟨C, hC⟩ := t.1.2; obtain ⟨C', hC'⟩ := t.2.2
    refine ⟨C + C', Eventually.filter_mono hU ?_⟩
    filter_upwards [hC, hC', self_mem_nhdsWithin] with e a b c
    rw [abs_of_nonneg (div_nonneg (I.o153732 h ..) (le_of_lt c)), div_le_iff₀ c]
    linarith [I.w881442 h (t.1.1 e) o (t.2.1 e), I.comm h o (t.1.1 e)]
  refine ⟨fun a b => w (a, b), I.lim U (fun e a b => (if 0 < e then e⁻¹ else 1) * d (a.1 e) (b.1 e))
    (fun e => I.scale (I.pull h fun a : {z // w488775 d o z} => a.1 e) _ (by split_ifs <;> positivity))
    fun a b => (hw (a, b)).congr' (Eventually.filter_mono hU ?_), fun z z' g c hg H => ?_, fun z z' g c hg H => ?_,
    fun z z' y y' H => ⟨?_, fun r H => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [if_pos (show 0 < e from he), div_eq_inv_mul]
  · refine le_of_tendsto_of_tendsto (hw _) (hg.mono_left hU) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact (div_le_iff₀' b).2 a
  · refine le_of_tendsto_of_tendsto (hg.mono_left hU) (hw _) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact (le_div_iff₀' b).2 a
  · refine le_of_tendsto_of_tendsto (hw _) (hw _) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact div_le_div_of_nonneg_right a (le_of_lt b)
  · refine tendsto_nhds_unique_of_eventuallyEq (hw _) ((hw _).const_mul r) (Eventually.filter_mono hU ?_)
    filter_upwards [H] with e a
    rw [a, mul_div_assoc]

lemma w931289.w098123 {L} (hL : w931289 S L) : ∃ w : ℝ × ℝ → ℝ × ℝ → ℝ, S _ w ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, v445937 w x y r ((1 - r) • x + r • y)) ∧
    (∀ s t t', 0 ≤ s → 0 ≤ t → t ≤ t' → w (s, t) (s, t') = (t' - t) * L 0) ∧
    (∀ s s' t, 0 ≤ s → 0 ≤ s' → 0 ≤ t → w (s, t) (s', t) ≤ |s - s'|) ∧
    (∀ s s', 0 ≤ s → 0 ≤ s' → |s - s'| ≤ w (s, 0) (s', 0)) ∧
    ∀ a ∈ Ico (-1:ℝ) 2, w (1 + a, 0) (1, 1) ≤ L a := by
  obtain ⟨β, hβ⟩ := hL.v187407 I
  have w994276 := fun s t => hL.w994276 I (s := s) (t := t)
  obtain ⟨w279962, d0, w160042, w331914, h0, w586492, hL⟩ := hL
  obtain ⟨Y, d, i, P, h, hi, p1, p2, w042049⟩ := I.w245231 h0 3
  obtain ⟨γ, A, g, hL, w096850, w191004⟩ : ∃ (γ : ℝ → Y) (A : Y), w207321 d γ ∧ (∀ s, d (γ s) A = L s) ∧ (∀ s, P 0 (γ s)) ∧ ∀ k, P k A :=
    ⟨i ∘ w331914, i w160042, fun s hs t ht => (hi ..).trans (w586492 s hs t ht), fun s => (hi ..).trans (hL s).symm,
      fun _ => p1 .., fun _ => p1 ..⟩
  have : Nonempty Y := ⟨A⟩
  choose! m m1 w066881 using w042049
  obtain ⟨w, hw, w247127, w187560, w850106⟩ := I.v439092 h (γ 0)
  have t0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have w942729 : ∀ s, 0 ≤ s → ∀ᶠ e in 𝓝[>] (0:ℝ), e * s ∈ Icc (0:ℝ) 1 := fun s hs => by
    filter_upwards [(t0.mul_const s).eventually (gt_mem_nhds (by simp : 0 * s < 1)), self_mem_nhdsWithin] with e a b
    exact ⟨mul_nonneg (le_of_lt b) hs, a.le⟩
  have w582664 : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 → x ∈ Icc (-1:ℝ) 2 := fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have w951282 : ∀ s, 0 ≤ s → Tendsto (fun e => L (e * s)) (𝓝[>] 0) (𝓝 (L 0)) := fun s hs => by
    have := (t0.mul (hβ s hs)).add_const (L 0)
    rw [zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [mul_div_cancel₀ _ (ne_of_gt he)]; ring
  have w517334 : ∀ s, 0 ≤ s → w488775 d (γ 0) fun e => γ (e * s) := fun s hs => ⟨s, (w942729 s hs).mono fun e he => by
    rw [g _ (by norm_num) _ (w582664 he), zero_sub, abs_neg, abs_of_nonneg he.1]⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → {z // w488775 d (γ 0) z}, ∀ x, 0 ≤ x → ∀ᶠ e in 𝓝[>] (0:ℝ),
      P 1 ((G x).1 e) ∧ v445937 d (γ (e * x.1)) A (e * x.2) ((G x).1 e) := by
    refine Classical.axiomOfChoice (r := fun (x : ℝ × ℝ) (z : {z // w488775 d (γ 0) z}) => 0 ≤ x → ∀ᶠ e in 𝓝[>] (0:ℝ),
      P 1 (z.1 e) ∧ v445937 d (γ (e * x.1)) A (e * x.2) (z.1 e)) fun x => ?_
    by_cases hx : 0 ≤ x
    · have k := (w942729 x.2 hx.2).mono fun e he => And.intro (m1 0 (by omega) _ _ _ (w096850 (e * x.1)) (w191004 0) he)
        (w066881 0 (by omega) _ _ _ (w096850 (e * x.1)) (w191004 0) he)
      exact ⟨⟨_, (w517334 x.1 hx.1).v376620 I h ((w951282 x.1 hx.1).const_mul x.2) (k.mono fun e he => by
        rw [he.2.1, hL, mul_assoc])⟩, fun _ => k⟩
    · exact ⟨⟨_, w517334 0 le_rfl⟩, fun h => absurd h hx⟩
  have mid : ∀ s t (hs : 0 ≤ s), 0 ≤ t → ∀ (z : {z // w488775 d (γ 0) z}) (g1 g2 : ℝ → ℝ),
      Tendsto g1 (𝓝[>] 0) (𝓝 (t * L 0)) → Tendsto g2 (𝓝[>] 0) (𝓝 (t * L 0)) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), P 2 (z.1 e) ∧ d (γ (e * s)) (z.1 e) ≤ e * g1 e ∧ d (z.1 e) A ≤ L (e * s) - e * g2 e) →
      ∃ y, v445937 w ⟨_, w517334 s hs⟩ y (1 / 2) z ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), v445937 d (z.1 e) A (e * t) (y.1 e) := by
    intro s t hs ht z g1 g2 a1 a2 H
    have k := (H.and (w942729 t ht)).mono fun e he => w066881 2 (by omega) _ _ _ he.1.1 (w191004 2) he.2
    have w456038 := ((w951282 s hs).sub (t0.mul a2)).const_mul t
    have w475049 : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (m 2 (z.1 e) A (e * t)) ≤ e * (t * (L (e * s) - e * g2 e)) := by
      filter_upwards [k, H, w942729 t ht] with e a b c
      rw [a.1, ← mul_assoc]; exact mul_le_mul_of_nonneg_left b.2.2 c.1
    refine ⟨⟨_, z.2.v376620 I h w456038 w475049⟩, ?_, k⟩
    have w747348 := w247127 ⟨_, w517334 s hs⟩ z _ _ a1 (H.mono fun _ h => h.2.1)
    have w583709 := w247127 z ⟨_, z.2.v376620 I h w456038 w475049⟩ _ _ w456038 w475049
    have w462446 := w187560 ⟨_, w517334 s hs⟩ ⟨_, z.2.v376620 I h w456038 w475049⟩ _ _ (((w951282 s hs).const_mul t).add
      (((t0.mul_const t).const_sub 1).mul a2)) (by
      filter_upwards [k, H, w942729 t ht] with e a b c
      have := I.w881442 h (γ (e * s)) (m 2 (z.1 e) A (e * t)) A
      rw [a.2, hL] at this
      nlinarith [mul_le_mul_of_nonneg_left b.2.2 (sub_nonneg.2 c.2)])
    have w810668 := I.w881442 hw ⟨_, w517334 s hs⟩ z ⟨_, z.2.v376620 I h w456038 w475049⟩
    constructor <;> linarith
  have w586492 : ∀ s, 0 ≤ s → ∀ᶠ e in 𝓝[>] (0:ℝ), d (γ (e * s)) ((G (s, 0)).1 e) = 0 := fun s hs =>
    (hG (s, 0) ⟨hs, le_rfl⟩).mono fun e he => by simpa using he.2.1
  have w255389 : ∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, v445937 w (G x) (G y) r (G ((1 - r) • x + r • y)) := by
    intro x y hx hy r hr
    obtain ⟨v, w573381⟩ : ∃ v, v = (1 - r) • x + r • y := ⟨_, rfl⟩
    have v0 : 0 ≤ v := w573381 ▸ ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hx.1) (mul_nonneg hr.1 hy.1),
      add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hx.2) (mul_nonneg hr.1 hy.2)⟩
    have v1 : v.1 = (1 - r) * x.1 + r * y.1 := by simp [w573381]
    have v2 : v.2 = (1 - r) * x.2 + r * y.2 := by simp [w573381]
    rw [← w573381]
    have k := ((hG x hx).and (hG y hy)).mono fun e he => And.intro (m1 1 (by omega) _ _ _ he.1.1 he.2.1 hr)
      (w066881 1 (by omega) _ _ _ he.1.1 he.2.1 hr)
    have w456038 := (((w951282 _ hx.1).const_mul x.2).const_mul (1 - r)).add (((w951282 _ hy.1).const_mul y.2).const_mul r)
    rw [show (1 - r) * (x.2 * L 0) + r * (y.2 * L 0) = v.2 * L 0 by rw [v2]; ring] at w456038
    have w475049 : ∀ᶠ e in 𝓝[>] (0:ℝ), d (γ (e * v.1)) (m 1 ((G x).1 e) ((G y).1 e) r) ≤
        e * ((1 - r) * (x.2 * L (e * x.1)) + r * (y.2 * L (e * y.1))) := by
      filter_upwards [k, hG x hx, hG y hy, w942729 _ hx.1, w942729 _ hy.1] with e a b c b' c'
      refine (I.conv h hr (g.v964276 (w582664 b') (w582664 c') hr (by rw [v1]; ring)) a.2).trans_eq ?_
      rw [b.2.1, c.2.1, hL, hL]; ring
    have w303567 := w456038.add ((hβ _ v0.1).sub (((hβ _ hx.1).const_mul (1 - r)).add ((hβ _ hy.1).const_mul r)))
    rw [show v.2 * L 0 + (β * v.1 - ((1 - r) * (β * x.1) + r * (β * y.1))) = v.2 * L 0 by rw [v1]; ring] at w303567
    obtain ⟨u, hu⟩ : ∃ u : {z // w488775 d (γ 0) z}, ∀ e, m 1 ((G x).1 e) ((G y).1 e) r = u.1 e :=
      ⟨⟨_, (w517334 _ v0.1).v376620 I h w456038 w475049⟩, fun _ => rfl⟩
    simp only [hu] at k w475049
    obtain ⟨w223984, a1, a2⟩ := mid _ _ v0.1 v0.2 u _ _ w456038 w303567 (by
      filter_upwards [k, w475049, hG x hx, hG y hy, self_mem_nhdsWithin] with e a a' b c e0
      refine ⟨a.1, a', (I.conv h hr a.2 (I.w821715 h A r)).trans_eq ?_⟩
      have : e ≠ 0 := ne_of_gt e0
      rw [b.2.2, c.2.2, hL, hL]; field_simp; ring)
    obtain ⟨y2, w747348, w583709⟩ := mid _ _ v0.1 v0.2 (G v) _ _ ((w951282 _ v0.1).const_mul v.2) ((w951282 _ v0.1).const_mul v.2)
      ((hG v v0).mono fun e he => ⟨p2 _ _ he.1, by rw [he.2.1, hL, mul_assoc], by rw [he.2.2, hL]; linarith⟩)
    have c1 := I.conv hw (by norm_num) a1 w747348
    have c2 := (w850106 w223984 y2 u (G v) (by
      filter_upwards [a2, w583709, w942729 _ v0.2] with e a b c
      have := I.conv h c a b
      rw [I.self h] at this
      nlinarith [mul_nonneg c.1 (I.o153732 h (u.1 e) ((G v).1 e))])).1
    rw [I.self hw] at c1
    have w915672 := (w850106 (G x) u (G x) (G y) (k.mono fun e he => he.2.1.trans_le
      (mul_le_of_le_one_left (I.o153732 h ..) hr.2))).2 _ (k.mono fun e he => he.2.1)
    have w905775 := (w850106 u (G y) (G x) (G y) (k.mono fun e he => he.2.2.trans_le
      (mul_le_of_le_one_left (I.o153732 h ..) (by linarith [hr.1])))).2 _ (k.mono fun e he => he.2.2)
    have := I.w881442 hw (G x) u (G v); have := I.w881442 hw (G v) u (G y); have := I.comm hw u (G v)
    have := I.w881442 hw (G x) (G v) (G y)
    constructor <;> linarith
  have w644741 : ∀ s t, 0 ≤ s → 0 ≤ t → w (G (s, 0)) (G (s, t)) = t * L 0 := fun s t hs ht => by
    have k : ∀ᶠ e in 𝓝[>] (0:ℝ), d ((G (s, 0)).1 e) ((G (s, t)).1 e) = e * (t * L (e * s)) := by
      filter_upwards [w586492 s hs, hG (s, t) ⟨hs, ht⟩] with e a b
      have := b.2.1
      rw [hL] at this
      linarith [I.w881442 h ((G (s, 0)).1 e) (γ (e * s)) ((G (s, t)).1 e), I.comm h (γ (e * s)) ((G (s, 0)).1 e),
        I.w881442 h (γ (e * s)) ((G (s, 0)).1 e) ((G (s, t)).1 e)]
    exact le_antisymm (w247127 _ _ _ _ ((w951282 s hs).const_mul t) (k.mono fun _ => le_of_eq))
      (w187560 _ _ _ _ ((w951282 s hs).const_mul t) (k.mono fun _ => ge_of_eq))
  refine ⟨_, I.pull hw G, w255389, fun s t t' hs ht ht' => ?_, fun s s' t hs hs' ht => ?_, fun s s' hs hs' => ?_,
    fun a ha => ?_⟩
  · rcases ht'.eq_or_lt with rfl | k
    · simp [I.self hw]
    have p : 0 < t' := by linarith
    have := (w255389 (s, 0) (s, t') ⟨hs, le_rfl⟩ ⟨hs, p.le⟩ (t / t') ⟨by positivity, (div_le_one p).2 ht'⟩).2
    rw [w644741 s t' hs p.le, show (1 - t / t') • (s, (0:ℝ)) + (t / t') • (s, t') = (s, t) by
      ext <;> simp [p.ne']; ring] at this
    rw [this]; field_simp
  · refine w247127 _ _ _ _ tendsto_const_nhds ?_
    filter_upwards [hG (s, t) ⟨hs, ht⟩, hG (s', t) ⟨hs', ht⟩, w942729 s hs, w942729 s' hs', w942729 t ht, self_mem_nhdsWithin]
      with e a b c c' k e0
    have := I.conv h k a.2 b.2
    rw [I.self h, g _ (w582664 c) _ (w582664 c'), ← mul_sub, abs_mul, abs_of_pos e0] at this
    nlinarith [mul_nonneg k.1 (mul_nonneg (le_of_lt e0) (abs_nonneg (s - s')))]
  · refine w187560 _ _ _ _ tendsto_const_nhds ?_
    filter_upwards [w586492 s hs, w586492 s' hs', w942729 s hs, w942729 s' hs', self_mem_nhdsWithin] with e a b c c' e0
    have := g _ (w582664 c) _ (w582664 c')
    rw [← mul_sub, abs_mul, abs_of_pos e0] at this
    linarith [I.w881442 h (γ (e * s)) ((G (s, 0)).1 e) (γ (e * s')), I.comm h (γ (e * s')) ((G (s', 0)).1 e),
      I.w881442 h ((G (s, 0)).1 e) ((G (s', 0)).1 e) (γ (e * s'))]
  · refine w247127 _ _ _ _ (by simpa using t0.const_add (L a)) ?_
    filter_upwards [w586492 (1 + a) (by linarith [ha.1]), hG (1, 1) ⟨zero_le_one, zero_le_one⟩, w942729 1 zero_le_one,
      t0.eventually (gt_mem_nhds (sub_pos.2 ha.2))] with e a1 b c k
    simp only [mul_one] at b c
    have m : e + a ∈ Icc (-1:ℝ) 2 := ⟨by linarith [c.1, ha.1], by linarith⟩
    have w456038 := I.conv h c (g.v964276 (u := e * (1 + a)) (w582664 c) m c (by ring)) b.2
    have w475049 := w994276 _ _ m ⟨ha.1, ha.2.le⟩
    rw [add_sub_cancel_right, abs_of_nonneg c.1] at w475049
    rw [I.self h, hL] at w456038
    linarith [I.w881442 h ((G (1 + a, 0)).1 e) (γ (e * (1 + a))) ((G (1, 1)).1 e),
      I.comm h (γ (e * (1 + a))) ((G (1 + a, 0)).1 e), mul_le_mul_of_nonneg_left w475049 c.1]

lemma w931289.flat {L} (hL : w931289 S L) : ∃ N, w536022 S N ∧ N (0, -1) = L 0 ∧ ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  obtain ⟨w, h, w255389, w644741, w574403, w991505, top⟩ := hL.w098123 I
  have w236842 : ∀ x y, 0 ≤ x → 0 ≤ y → w x y ≤ |x.1 - y.1| + |x.2 - y.2| * L 0 := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hx hy
    refine (I.w881442 h _ (s', t) _).trans (add_le_add (w574403 _ _ _ hx.1 hy.1 hx.2) (le_of_eq ?_))
    rcases le_total t t' with k | k
    · rw [w644741 _ _ _ hy.1 hx.2 k, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k)]
    · rw [I.comm h, w644741 _ _ _ hy.1 hy.2 k, abs_of_nonneg (sub_nonneg.2 k)]
  have t0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have w942729 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ∈ Icc (0:ℝ) 1 := by
    filter_upwards [t0.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with e a b
    exact ⟨b, le_of_lt b, a.le⟩
  have w278090 : ∀ x z : ℝ × ℝ, 0 ≤ x → 0 ≤ z → ∀ r : ℝ, 0 < r ∧ r ∈ Icc (0:ℝ) 1 →
      0 ≤ x + r⁻¹ • z ∧ v445937 w x (x + r⁻¹ • z) r (x + z) := fun x z hx hz r hr => by
    have k : 0 ≤ x + r⁻¹ • z := ⟨add_nonneg hx.1 (mul_nonneg (inv_pos.2 hr.1).le hz.1),
      add_nonneg hx.2 (mul_nonneg (inv_pos.2 hr.1).le hz.2)⟩
    have := w255389 _ _ hx k r hr.2
    rw [smul_add, smul_inv_smul₀ hr.1.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at this
    exact ⟨k, this⟩
  have mono : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → w (x + z) (y + z) ≤ w x y := fun x y z hx hy hz => by
    have := ((t0.const_sub 1).mul_const (w x y)).add (t0.mul_const (|x.1 - y.1| + |x.2 - y.2| * L 0))
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    refine ge_of_tendsto this (w942729.mono fun r hr => ?_)
    refine (I.conv h hr.2 (w278090 x z hx hz r hr).2 (w278090 y z hy hz r hr).2).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ?_ hr.1.le) _)
    simpa using w236842 _ _ (w278090 x z hx hz r hr).1 (w278090 y z hy hz r hr).1
  let N : ℝ × ℝ → ℝ := fun v => sInf {c | ∃ x, 0 ≤ x ∧ 0 ≤ v + x ∧ w (v + x) x = c}
  have w966260 : ∀ v x, 0 ≤ x → 0 ≤ v + x → N v ≤ w (v + x) x := fun v x a b =>
    csInf_le ⟨0, by rintro _ ⟨x, -, -, rfl⟩; exact I.o153732 h ..⟩ ⟨x, a, b, rfl⟩
  have ev : ∀ x : ℝ × ℝ, ∀ᶠ z in atTop, 0 ≤ x + z := fun x =>
    (eventually_ge_atTop (-x)).mono fun z hz => ⟨neg_le_iff_add_nonneg'.1 hz.1, neg_le_iff_add_nonneg'.1 hz.2⟩
  have N2 : ∀ u v, Tendsto (fun z => w (u + z) (v + z)) atTop (𝓝 (N (u - v))) := fun u v => by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [ev u, ev v] with z a b
      have := w966260 (u - v) (v + z) b
      rw [show u - v + (v + z) = u + z by abel] at this; linarith [this a]
    · obtain ⟨x, hx⟩ := ((ev 0).and (ev (u - v))).exists
      obtain ⟨_, ⟨x, a, b, rfl⟩, k⟩ := exists_lt_of_csInf_lt (by exact ⟨_, x, by simpa using hx.1, hx.2, rfl⟩) hc
      filter_upwards [ev (v - x)] with z hz
      have := mono _ _ _ b a hz
      rw [show u - v + x + (v - x + z) = u + z by abel, show x + (v - x + z) = v + z by abel] at this
      linarith
  have w447294 : ∀ v c, (∀ z, 0 ≤ z → 0 ≤ v + z → w (v + z) z = c) → N v = c := fun v c H => by
    have := N2 v 0
    rw [sub_zero] at this
    refine tendsto_nhds_unique_of_eventuallyEq this tendsto_const_nhds ?_
    filter_upwards [ev 0, ev v] with z a b
    rw [zero_add] at *; exact H z a b
  have w677466 : ∀ r ∈ Icc (0:ℝ) 1, ∀ v, N (r • v) = r * N v := fun r hr v => by
    have a := N2 (r • v) 0; have b := (N2 v 0).const_mul r
    rw [sub_zero] at a b
    refine tendsto_nhds_unique_of_eventuallyEq a b ?_
    filter_upwards [ev 0, ev v] with z a b
    rw [zero_add] at *
    rw [I.comm h, I.comm h (v + z), ← (w255389 _ _ a b r hr).1]
    congr 1; module
  refine ⟨N, ⟨I.lim atTop _ (fun z => I.pull h (· + z)) N2, fun r hr v => ?_, w447294 _ _ ?_⟩, w447294 _ _ ?_, fun a ha => ?_⟩
  · rcases le_total r 1 with k | k
    · exact w677466 r ⟨hr, k⟩ v
    · have p : 0 < r := by linarith
      have := w677466 r⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ k⟩ (r • v)
      rw [inv_smul_smul₀ p.ne'] at this
      rw [this]; field_simp
  · rintro ⟨s, t⟩ a b
    refine le_antisymm (by simpa using w236842 _ _ b a) ?_
    have := (t0.mul_const (2 * t * L 0)).const_sub 1
    rw [zero_mul, sub_zero] at this
    refine le_of_tendsto this (w942729.mono fun r hr => ?_)
    obtain ⟨w456038, w475049, -⟩ := w278090 (s, t) (1, 0) a ⟨zero_le_one, le_rfl⟩ r hr
    rw [I.comm h, add_comm, w475049]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at w456038 ⊢
    have e1 := w991505 s (s + r⁻¹) a.1 w456038.1
    rw [sub_add_cancel_left, abs_neg, abs_of_pos (inv_pos.2 hr.1)] at e1
    have : r⁻¹ - 2 * t * L 0 ≤ w (s, t) (s + r⁻¹, t) := by
      linarith [w644741 s 0 t a.1 le_rfl a.2, w644741 _ 0 t w456038.1 le_rfl a.2, I.w881442 h (s, 0) (s, t) (s + r⁻¹, 0),
        I.w881442 h (s, t) (s + r⁻¹, t) (s + r⁻¹, 0), I.comm h (s + r⁻¹, t) (s + r⁻¹, 0)]
    have := mul_le_mul_of_nonneg_left this hr.1.le
    rwa [mul_sub, mul_inv_cancel₀ hr.1.ne'] at this
  · rintro ⟨s, t⟩ a b
    simpa using w644741 s (-1 + t) t a.1 b.2 (by linarith)
  · refine (w966260 _ (1, 1) ⟨zero_le_one, zero_le_one⟩ ⟨by simp; linarith [ha.1], by simp⟩).trans ?_
    simpa [add_comm] using top a ha
end v921748.M
