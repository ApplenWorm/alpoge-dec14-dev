module
public import P.M19487
public import P.M30889
public import P.M05742
public import P.M01645
public import P.M62594
public import P.M90789
public import P.M29024
public import P.M88747
public import P.M94378
public import P.M62551
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w283786

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w080701.w063112 w357961.w560388 w903466 v767560 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w290086 {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : w304091 G y) : w304091 G' y := by
  induction hy with
  | pt hx => exact w304091.pt (h hx)
  | box _ _ ih₁ ih₂ => exact w304091.box ih₁ ih₂

theorem w387573 {J J' : Set ℝ} (h : J ⊆ J') : w943132 S n Z J ⊆ w943132 S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun w438895 => hμ (h w438895), rfl⟩

theorem w663937 {Γ : Type} {V : w131897 → Γ} {G : Set W.M.F} (hG : ∀ x ∈ G, v050344 V x) {y : W.M.F}
    (hy : w304091 G y) : v050344 V y := by
  induction hy with
  | pt hx => exact hG _ hx
  | box _ _ ih₁ ih₂ => exact w783751 ih₁ ih₂

theorem w012580 (w512847 : w369767 Z) {J : Set ℝ} {y : W.M.F} (hy : w304091 (w943132 S n Z J) y) :
    v050344 Z y :=
  w663937 (G := w943132 S n Z J) (fun _ ⟨_, u, ht, _, hx⟩ => hx ▸ w119199 S ht w512847 u) hy

theorem w070820 (w512847 : w369767 Z) {J : Set ℝ} {q : W.M.F} (hq : w610132 q) {y : W.M.F}
    (hy : w304091 (w943132 S n Z J ∪ {q}) y) : v050344 Z y := by
  refine w663937 (fun x hx => ?_) hy
  rcases hx with ⟨_, u, ht, _, hx⟩ | hx
  · exact hx ▸ w119199 S ht w512847 u
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hq.v062926 Z

theorem w612873 (w512847 : w369767 Z) {t : w228079 r} (ht : w192414 n t) (u : v617641) {Y : W.M.F}
    (hY : v050344 Z Y) : 0 ≤ w530770 (w497057 S n t Z u) Y :=
  w166807 S ht w512847 u (hY.w982659 w512847.1)

theorem w631858 {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    w849085 n (w398937 n (I.indicator fun _ => c)) :=
  w447364 (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem w807393 (hW : w356041) (w512847 : w369767 Z) :
    w851296 W Z = v896483 S n (fun _ => w398937 n 1) Z := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ α, w369767 fun ω => Z ω α := fun α => ((w834876 (E := fun α ω => Z ω α)).1 w512847).1 α
  rw [w845605 (e := fun α ω => Z ω α) w512847 Finset.univ fun ω ω' => by simp [funext_iff]]
  simp only [v896483]
  refine w660159 fun α _ => ?_
  rw [w206136 S hW le_rfl (hc α)]
  congr 1
  funext ω
  exact (ZMod.natCast_zmod_val _).symm

theorem w369707 (I : Set ℝ) :
    (fun _ : Fin (r + 1) => w398937 n (1 : ℝ → ℝ≥0)) =
      (fun _ => w398937 n (I.indicator fun _ => 1)) + fun _ => w398937 n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, w398937]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem w508349 {I : Set ℝ} {t : w228079 r} (ht : w038208 Iᶜ t) :
    w183652 p n (fun _ => w398937 n 1) t = w183652 p n (fun _ => w398937 n (Iᶜ.indicator fun _ => 1)) t := by
  unfold w183652 v376252
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < n := Finset.mem_range.1 hm
  unfold w025060
  congr 1
  funext μ
  simp only [w398937, if_pos hm', w883580.v036057, Set.indicator_apply]
  by_cases hμ : μ ∈ I
  · have h0 : t i m μ = 0 := ht i m μ (by simpa using hμ)
    simp [h0]
  · simp only [Set.indicator]
    split_ifs <;> simp_all

theorem w020516 {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : w530770 F Y ≤ w530770 b Y) : w530770 a Y ≤ 0 := by
  have h2 := w828581 Y a b
  rw [← hF, w044525 Y a, w044525 Y b, w044525 Y F] at h2
  linarith

theorem w667417 (hW : w356041) (w512847 : w369767 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {q : W.M.F} (hq : w610132 q) {Y : W.M.F} (hY : w304091 (w943132 S n Z Iᶜ ∪ {q}) Y) :
    w530770 (v896483 S n (fun _ : Fin (r + 1) => w398937 n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have w577920 := w631858 (n := n) hI 1
  have w532205 := w631858 (n := n) hI.compl 1
  have h1 : w849085 n (w398937 n (1 : ℝ → ℝ≥0)) :=
    w447364 measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have w952356 : w192414 n (fun _ : Fin (r + 1) => w398937 n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have w364377 : w192414 n (fun _ : Fin (r + 1) => w398937 n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => w532205
  have hF : w851296 W Z = v896483 S n (fun _ : Fin (r + 1) => w398937 n (I.indicator fun _ => 1)) Z ⊞₂
      v896483 S n (fun _ : Fin (r + 1) => w398937 n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [w807393 S hW w512847, w369707 I]
    exact w422331 S (fun _ => w577920) (fun _ => w532205) w512847
  have key : ∀ {y : W.M.F}, w304091 (w943132 S n Z Iᶜ ∪ {q}) y → v050344 Z y ∧
      w530770 (w851296 W Z) y ≤ w530770 (v896483 S n (fun _ : Fin (r + 1) => w398937 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      rcases hx with ⟨t, u, ht, w299284, rfl⟩ | hx
      · refine ⟨w119199 S ht w512847 u, le_of_eq ?_⟩
        rw [w807393 S hW w512847, ← w974247 S w952356 (fun _ => rfl) w512847 u,
          ← w974247 S w364377 (fun _ => rfl) w512847 u, w157749 S w952356 ht w512847 u, w157749 S w364377 ht w512847 u]
        exact w508349 w299284
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine ⟨hq.v062926 Z, ?_⟩
        have hN : w530770 (w851296 W Z) q ≤ 0 := by
          rw [w807393 S hW w512847, ← w974247 S w952356 (fun _ => rfl) w512847 none]
          exact w328026 S w952356 w512847 none q hq
        have hP : 0 ≤ w530770 (v896483 S n (fun _ : Fin (r + 1) => w398937 n (Iᶜ.indicator fun _ => 1)) Z) q := by
          rw [← w974247 S w364377 (fun _ => rfl) w512847 none]
          exact w612873 S w512847 w364377 none (hq.v062926 Z)
        linarith
    | box _ _ ih₁ ih₂ =>
      refine ⟨w783751 ih₁.1 ih₂.1, ?_⟩
      rw [w326123 w512847 ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (w828581 _ _ _)
  exact w020516 hF (key hY).2

theorem w755059 (hW : w356041) (w512847 : w369767 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {t : w228079 r} (ht : w192414 n t) (w299284 : w038208 I t) (u : v617641) {q : W.M.F} (hq : w610132 q) {Y : W.M.F}
    (hY : w304091 (w943132 S n Z Iᶜ ∪ {q}) Y) :
    w530770 (w497057 S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := w631858 (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ w398937 n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [w398937]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [w299284 i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have w319376 := w070820 S w512847 hq hY
  have h1 := w693728.w797204 S w512847 ht hη hle u w512847.1 w319376
  have w387345 : v896483 S n (fun _ : Fin (r + 1) => w398937 n (I.indicator fun _ => c)) Z =
      c • v896483 S n (fun _ : Fin (r + 1) => w398937 n (I.indicator fun _ => 1)) Z := by
    rw [← w273869 S (fun _ => w631858 hI 1) c w512847]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, w398937]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [w387345, w126598] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (w667417 S hW w512847 hI hq hY))

theorem w375226 {x y z : W.M.F} (h : w530770 x (y ⊞₂ z) ≤ w530770 x y + w530770 x z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hu : w225675 ((x ⊞₂ y) ⊞₂ z) ^ 2 =
      w225675 x ^ 2 + w225675 y ^ 2 + 2 * w530770 x y + w225675 z ^ 2 + 2 * w530770 (x ⊞₂ y) z := by
    rw [w909958, w909958]
  have w573381 : w225675 (x ⊞₂ (y ⊞₂ z)) ^ 2 =
      w225675 x ^ 2 + (w225675 y ^ 2 + w225675 z ^ 2 + 2 * w530770 y z) + 2 * w530770 x (y ⊞₂ z) := by
    rw [w909958, w909958]
  have w547274 : ∀ a : W.M.F, w530770 a a = w225675 a ^ 2 := fun a => by simp only [w903466.w530770, dist_self]; ring
  have h1 := w828581 ((x ⊞₂ y) ⊞₂ z) x (y ⊞₂ z)
  have h2 := w828581 ((x ⊞₂ y) ⊞₂ z) y z
  have h3 := w828581 x (x ⊞₂ y) z
  have w977972 := w828581 x x y
  have h4 := w828581 y (x ⊞₂ y) z
  have w110434 := w828581 y y x
  have h5 := w828581 z (x ⊞₂ y) z
  rw [w661912 y x] at w110434
  have hd : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = w225675 ((x ⊞₂ y) ⊞₂ z) ^ 2 +
      w225675 (x ⊞₂ (y ⊞₂ z)) ^ 2 - 2 * w530770 ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) := by
    simp only [w903466.w530770]; ring
  have hc1 := w044525 ((x ⊞₂ y) ⊞₂ z) x
  have w009678 := w044525 ((x ⊞₂ y) ⊞₂ z) y
  have hc3 := w044525 ((x ⊞₂ y) ⊞₂ z) z
  have w148024 := w044525 y x
  have w377287 := w044525 (x ⊞₂ y) z
  have hxx := w547274 x
  have w315725 := w547274 y
  have w808970 := w547274 z
  have hle : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 ≤ 0 := by linarith
  have h0 : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

theorem w146707 (hW : w356041) (w512847 : w369767 Z) {I : Set ℝ} (hI : MeasurableSet I) {x y : W.M.F}
    (hx : x ∈ w943132 S n Z I) (hy : y = 0 ∨ w304091 (w943132 S n Z Iᶜ) y) (w328037 : w521195 y) :
    w521195 (x ⊞₂ y) := by
  obtain ⟨t, u, ht, w299284, rfl⟩ := hx
  intro q hq
  have hw : w304091 (w943132 S n Z Iᶜ ∪ {q}) (y ⊞₂ q) := by
    rcases hy with rfl | hy
    · rw [w305512]
      exact w304091.pt (Set.mem_union_right _ (Set.mem_singleton q))
    · exact w304091.box (w290086 Set.subset_union_left hy)
        (w304091.pt (Set.mem_union_right _ (Set.mem_singleton q)))
  have h1 := w755059 S hW w512847 hI ht w299284 u hq hw
  have hxq := w612873 S w512847 ht u (hq.v062926 Z)
  have hxy : 0 ≤ w530770 (w497057 S n t Z u) y := by
    rcases hy with rfl | hy
    · simp
    · exact w612873 S w512847 ht u (w012580 S w512847 hy)
  have w415551 := w328037 q hq
  have w812489 := w375226 (x := w497057 S n t Z u) (y := y) (z := q) (by linarith)
  have e1 := w909958 (w497057 S n t Z u ⊞₂ y) q
  have e2 := w909958 (w497057 S n t Z u) (y ⊞₂ q)
  have w694113 := w909958 (w497057 S n t Z u) y
  have w033666 := w909958 y q
  rw [w812489] at e1
  linarith

theorem w008887 (a : ℝ) : MeasurableSet (w118222 a) := measurableSet_Ici

theorem w418294 (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (w861882 a B e) :=
  (hB.diff (w008887 a)).inter
    (measurableSet_lt (by fun_prop : Continuous fun μ : ℝ => |a - e * μ|).measurable
      (by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable)

theorem w235003 (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (w058728 a lo B) :=
  ((w008887 a).union
    (Finset.measurableSet_biUnion _ fun e _ => w418294 a hB e)).compl

theorem w600146 (a : ℝ) (B : Set ℝ) {e e' : ℕ} (h : e ≠ e') :
    Disjoint (w861882 a B e) (w861882 a B e') := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  obtain ⟨w984677, h1b⟩ := abs_lt.1 h1
  obtain ⟨w536068, h2b⟩ := abs_lt.1 h2
  have hμ : 0 < μ := by linarith
  rcases lt_or_gt_of_ne h with h' | h'
  · have h'' : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]
  · have h'' : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]

theorem w646176 {I I' : Set ℝ} (h : I ⊆ I') {t : w228079 r} (ht : w038208 I t) : w038208 I' t :=
  fun i j μ hμ => ht i j μ fun w590971 => hμ (h w590971)

theorem w461790 (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : w038208 (w118222 a) (w186447 r a b c) := by
  intro i j μ hμ
  simp [w186447, Set.indicator, hμ]

theorem w278098 (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (w675108 : ℕ) (B : Set ℝ) (e : ℕ) :
    w038208 (w861882 a B e) (w130026 r a c w675108 B e) := by
  intro i j μ hμ
  simp [w130026, Set.indicator, hμ]

theorem w911970 (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : w038208 (w058728 a lo B) (w552469 r a lo b c B) := by
  intro i j μ hμ
  simp [w552469, Set.indicator, hμ]

theorem w546263 {ι : Type} (t : ι → w228079 r) (ht : ∀ k, w192414 n (t k)) (u : ι → v617641) (J : Set ℝ)
    (l : List ι) (hl : ∀ k ∈ l, w038208 J (t k)) :
    (l.map fun k => w497057 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 = 0 ∨
      w304091 (w943132 S n Z J) ((l.map fun k => w497057 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons k l ih =>
    have hk : w497057 S n (t k) Z (u k) ∈ w943132 S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
    right
    simp only [List.map_cons, List.foldr_cons]
    rcases ih fun j hj => hl j (by simp [hj]) with h | h
    · rw [h, w360789]
      exact w304091.pt hk
    · exact w304091.box (w304091.pt hk) h

end w920300.w651662.w283786
