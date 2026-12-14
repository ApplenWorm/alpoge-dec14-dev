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

namespace w920300.w651662.w693728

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

theorem w012580 (w512847 : w369767 Z) {J : Set ℝ} {y : W.M.F} (hy : w304091 (w943132 S n Z J) y) :
    v050344 Z y := by
  induction hy with
  | pt hx =>
    obtain ⟨t, u, ht, -, rfl⟩ := hx
    exact w119199 S ht w512847 u
  | box _ _ ih₁ ih₂ => exact w783751 ih₁ ih₂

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
    {Y : W.M.F} (hY : w304091 (w943132 S n Z Iᶜ) Y) :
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
  have key : ∀ {y : W.M.F}, w304091 (w943132 S n Z Iᶜ) y → v050344 Z y ∧
      w530770 (w851296 W Z) y ≤ w530770 (v896483 S n (fun _ : Fin (r + 1) => w398937 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      obtain ⟨t, u, ht, w299284, rfl⟩ := hx
      refine ⟨w119199 S ht w512847 u, le_of_eq ?_⟩
      rw [w807393 S hW w512847, ← w974247 S w952356 (fun _ => rfl) w512847 u,
        ← w974247 S w364377 (fun _ => rfl) w512847 u, w157749 S w952356 ht w512847 u, w157749 S w364377 ht w512847 u]
      exact w508349 w299284
    | box _ _ ih₁ ih₂ =>
      refine ⟨w783751 ih₁.1 ih₂.1, ?_⟩
      rw [w326123 w512847 ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (w828581 _ _ _)
  exact w020516 hF (key hY).2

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

end w920300.w651662.w693728

namespace w920300.w651662

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w643557 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {I : Set ℝ}
    (hI : MeasurableSet I) {t : w228079 r} (ht : w192414 n t) (w299284 : w038208 I t) (u : v617641) {Y : W.M.F}
    (hY : w304091 (w943132 S n Z Iᶜ) Y) :
    w530770 (w497057 S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := w693728.w631858 (n := n) hI c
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
  have w319376 := w693728.w012580 S w512847 hY
  have h1 := w693728.w797204 S w512847 ht hη hle u w512847.1 w319376
  have w387345 : v896483 S n (fun _ : Fin (r + 1) => w398937 n (I.indicator fun _ => c)) Z =
      c • v896483 S n (fun _ : Fin (r + 1) => w398937 n (I.indicator fun _ => 1)) Z := by
    rw [← w273869 S (fun _ => w693728.w631858 hI 1) c w512847]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, w398937]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [w387345, w126598] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (w693728.w667417 S hW w512847 hI hY))

theorem w930320 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {κ : Type} (s : Finset κ)
    (I : κ → Set ℝ) (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I)
    (t : κ → w228079 r) (ht : ∀ k, w192414 n (t k)) (w299284 : ∀ k, w038208 (I k) (t k)) (u : κ → v617641) :
    w225675 (w381257 s fun k => w497057 S n (t k) Z (u k)) ^ 2 = ∑ k ∈ s, w225675 (w497057 S n (t k) Z (u k)) ^ 2 := by
  classical
  have w601594 : ∀ (l : List κ) (J : Set ℝ), l ≠ [] → (∀ k ∈ l, w038208 J (t k)) →
      w304091 (w943132 S n Z J) ((l.map fun k => w497057 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l J
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons k l ih =>
      intro _ hl
      have hk : w497057 S n (t k) Z (u k) ∈ w943132 S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
      by_cases w713276 : l = []
      · subst w713276
        simpa using w304091.pt hk
      · exact w304091.box (w304091.pt hk) (ih w713276 fun j hj => hl j (by simp [hj]))
  have w137697 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      w225675 ((l.map fun k => w497057 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => w225675 (w497057 S n (t k) Z (u k)) ^ 2).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp [w225675]
    | cons k l ih =>
      intro hnd hs
      have w005494 := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [w909958, ih w005494.2 fun j hj => hs j (by simp [hj])]
      have h0 : w530770 (w497057 S n (t k) Z (u k))
          ((l.map fun k => w497057 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) = 0 := by
        by_cases w713276 : l = []
        · subst w713276
          simp
        · have hon : ∀ j ∈ l, w038208 (I k)ᶜ (t j) := by
            intro j hj i m μ hμ
            have hjk : j ≠ k := fun h => w005494.1 (h ▸ hj)
            have hd : Disjoint (I j) (I k) :=
              hdis (Finset.mem_coe.2 (hs j (by simp [hj]))) (Finset.mem_coe.2 (hs k (by simp))) hjk
            exact w299284 j i m μ fun w257032 => Set.disjoint_left.1 hd w257032 (by simpa using hμ)
          have hw := w601594 l (I k)ᶜ w713276 hon
          exact le_antisymm (w643557 S hW hn w512847 (hI k) (ht k) (w299284 k) (u k) hw)
            (w693728.w612873 S w512847 (ht k) (u k) (w693728.w012580 S w512847 hw))
      rw [h0]
      ring
  rw [w381257, w137697 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk,
    Finset.sum_map_toList]

theorem w576181 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {I J K : Set ℝ}
    (hI : MeasurableSet I) (w513829 : MeasurableSet J) (hK : MeasurableSet K) (hIJ : Disjoint I J)
    (hIK : Disjoint I K) (hJK : Disjoint J K) {x y z : W.M.F} (hx : x ∈ w943132 S n Z I)
    (hy : w304091 (w943132 S n Z J) y) (hz : w304091 (w943132 S n Z K) z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨t, u, ht, w299284, rfl⟩ := hx
  have hyI := w693728.w290086 (w693728.w387573 S fun μ hμ => Set.disjoint_right.1 hIJ hμ) hy
  have hzI := w693728.w290086 (w693728.w387573 S fun μ hμ => Set.disjoint_right.1 hIK hμ) hz
  refine w693728.w375226 ?_
  have h1 := w643557 S hW hn w512847 hI ht w299284 u (w304091.box hyI hzI)
  have h2 := w693728.w612873 S w512847 ht u (w693728.w012580 S w512847 hy)
  have h3 := w693728.w612873 S w512847 ht u (w693728.w012580 S w512847 hz)
  linarith

theorem w546848 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {Δ : Type} {Z' : w131897 → Δ}
    (w517611 : Indep Z Z') {I J : Set ℝ} (hI : MeasurableSet I) (w513829 : MeasurableSet J) (hIJ : Disjoint I J)
    {x y w : W.M.F} (hx : w304091 (w943132 S n Z I) x) (hy : w304091 (w943132 S n Z J) y) (hw : v050344 Z' w)
    (w627839 : w521195 w) :
    (x ⊞₂ y) ⊞₂ w = x ⊞₂ (y ⊞₂ w) := by
  have e := (w408906 w517611.symm w627839 hw (w693728.w012580 S w512847 hy) (w693728.w012580 S w512847 hx)).2
  calc (x ⊞₂ y) ⊞₂ w = w ⊞₂ (y ⊞₂ x) := by rw [w661912, w661912 x y]
    _ = (w ⊞₂ y) ⊞₂ x := e
    _ = x ⊞₂ (y ⊞₂ w) := by rw [w661912, w661912 w y]

end w920300.w651662
