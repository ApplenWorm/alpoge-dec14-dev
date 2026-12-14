module

public import P.M91504
public import P.M09036
public import P.M11702
public import P.M22994
public import P.M02394
public import P.M23127
public import P.M80671
public import P.M48712
public import P.M82776
public import P.M33631
public import P.M69127
public import P.M12450
public import P.M75663
public import P.M42036
public import P.M33987
public import P.M88122
public import P.M19991
public import P.M12783
public import P.M40757
public import P.M37888
public import P.M07095
public import P.M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w139210

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w219536 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r₀ : ℕ) (v : w556548 L) (f : w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, f τ j ≤ m) → w354910.w662836 E.g m (E.w740982 v) → (∀ τ j μ, E.w740982 v τ j μ ≤ E.v500975 f τ j μ) →
      (∀ V, E.w454603 f V ≤ r₀) → E.w328791 m r₀ (E.Z ^ k)⁻¹ (E.w740982 v) := by
  intro k
  obtain ⟨k₁, c₁, hA⟩ := v169328 (L := L) k
  obtain ⟨c₂, hS⟩ := w481474.w489858 hH (k₁ + 3)
  obtain ⟨k₄, c₄, hL⟩ := w388227 (L := L) (k₁ + 3)
  obtain ⟨w319233, hC⟩ := w962152 hH k₄
  obtain ⟨c₆, w057948⟩ := w983074.w644046 (L := L)
  refine ⟨c₁ + c₂ + c₄ + w319233 + c₆, fun E hE m r₀ v f hm1 w677183 hmn hr hf w573381 hvf w082701 => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w934531 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 := by have := pow_pos w019127 3; linarith
  have w998640 : ∀ V, E.w328791 m r₀ (E.Z ^ (k₁ + 3))⁻¹ (E.w740982 (E.w336639 v V)) := by
    intro V
    have w672386 : ∀ τ j, w481474.w219555 E f V τ j ≤ m := fun τ j => (w417064 E f {V} τ j).trans (hf τ j)
    have hc0 : ∀ τ j, E.w646443 ≤ j → w481474.w219555 E f V τ j = 0 := fun τ j hj => w683339 E f {V} τ hj
    have w446516 : (E.v333875 (w481474.w219555 E f V) : ℝ) ≤ E.Z ^ 3 :=
      (w481474.w754256 E w677183 w672386).trans w934531
    have hch := hC E (hE.mono (by omega)) m _ _ hm1 w677183 hmn w446516 (w481474.w095615 E w672386 hc0)
    have hr' : E.w328791 m r₀ (E.Z ^ k₄)⁻¹ (E.v500975 (w481474.w219555 E f V)) :=
      hch.mono le_rfl (by rw [w481474.w050380]; exact w082701 V) le_rfl
    have hon : w354910.w662836 E.g m (E.w740982 (E.w336639 v V)) := by
      rw [← w481474.w648636]
      exact w481474.w457022 E w573381 _
    have hle : ∀ τ j μ, E.w740982 (E.w336639 v V) τ j μ ≤ E.v500975 (w481474.w219555 E f V) τ j μ := by
      intro τ j μ
      rw [← w481474.w648636]
      exact w481474.w072593 E hvf _ τ j μ
    exact hL E (hE.mono (by omega)) m r₀ _ _ hm1 w677183 hmn hon (w481474.w680212 E w672386) hr hle hr'
  refine hA E (hE.mono (by omega)) m r₀ (E.w740982 v) hm1 w677183 hmn w573381 hr ?_
  intro w930558 X H w311048
  obtain ⟨hX, -, -⟩ := w250976.1 (show w369767 (v908891 X H) from w311048)
  have hX' := w481474.w932677 E hr X H w311048
  have htf : (E.v333875 f : ℝ) ≤ E.Z ^ 3 := (w481474.w754256 E w677183 hf).trans w934531
  have hSt := w481474.w602048 E htf w930558.1
  have w223311 := w057948 E (hE.mono (by omega)) m (E.v333875 f) E.top hm1 w677183 hmn htf hSt
  have h1 := hS E (hE.mono (by omega)) m E.top v f X hm1 w677183 hmn hf w573381 hvf w223311 hSt hX
  have h2 := hS E (hE.mono (by omega)) m E.top v f (E.w815037 r₀ X H) hm1 w677183 hmn hf w573381 hvf w223311 hSt hX'
  have hres := w481474.w945020 E hr X H
  have h3 : dist (w381257 E.v908082 fun V => E.v153280 (E.w740982 (E.w336639 v V)) E.top X)
      (w381257 E.v908082 fun V => E.v153280 (E.w740982 (E.w336639 v V)) E.top (E.w815037 r₀ X H)) ≤
        E.v908082.card * (E.Z ^ (k₁ + 3))⁻¹ := by
    refine (w920300.w568902.w196889 _ _ _).trans ?_
    calc ∑ V ∈ E.v908082, dist (E.v153280 (E.w740982 (E.w336639 v V)) E.top X)
          (E.v153280 (E.w740982 (E.w336639 v V)) E.top (E.w815037 r₀ X H))
        ≤ ∑ _V ∈ E.v908082, (E.Z ^ (k₁ + 3))⁻¹ := by
          refine Finset.sum_le_sum fun V _ => w998640 V E.top E.top X (E.w815037 r₀ X H) w930558 w930558 hX hX' ?_
          rw [w063112.w030168 (fun o ho => ho (by rw [hres]))]
          have := E.sc.w282656
          positivity
      _ = E.v908082.card * (E.Z ^ (k₁ + 3))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := w481474.w461517 E
  have he : (E.Z ^ (k₁ + 3))⁻¹ = (E.Z ^ k₁)⁻¹ / E.Z ^ 3 := by
    rw [pow_add, mul_inv, div_eq_mul_inv]
  have hk : 0 < (E.Z ^ k₁)⁻¹ := by positivity
  have w984521 : 0 < E.Z ^ 3 := by positivity
  have hsum : (2 + (E.v908082.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ ≤ (E.Z ^ k₁)⁻¹ := by
    rw [he, ← mul_div_assoc, div_le_iff₀ w984521]
    have hZ2 : 2 + (E.v908082.card : ℝ) ≤ E.Z ^ 3 := by nlinarith
    nlinarith
  calc dist (E.v153280 (E.w740982 v) E.top X) (E.v153280 (E.w740982 v) E.top (E.w815037 r₀ X H))
      ≤ dist (E.v153280 (E.w740982 v) E.top X) (w381257 E.v908082 fun V => E.v153280 (E.w740982 (E.w336639 v V)) E.top X) +
          dist (w381257 E.v908082 fun V => E.v153280 (E.w740982 (E.w336639 v V)) E.top X)
            (w381257 E.v908082 fun V => E.v153280 (E.w740982 (E.w336639 v V)) E.top (E.w815037 r₀ X H)) +
          dist (w381257 E.v908082 fun V => E.v153280 (E.w740982 (E.w336639 v V)) E.top (E.w815037 r₀ X H))
            (E.v153280 (E.w740982 v) E.top (E.w815037 r₀ X H)) := dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k₁ + 3))⁻¹ + E.v908082.card * (E.Z ^ (k₁ + 3))⁻¹ + (E.Z ^ (k₁ + 3))⁻¹ := by
        rw [dist_comm _ (E.v153280 (E.w740982 v) E.top (E.w815037 r₀ X H))]
        gcongr
    _ = (2 + (E.v908082.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ := by ring
    _ ≤ (E.Z ^ k₁)⁻¹ := hsum

theorem w056500 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₀ : ℕ) (f f' : w263970 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.w431501 f f' →
      ((E.v333875 f + E.v333875 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.w454603 f V ≤ r₀) → (∀ V, E.w454603 f' V ≤ r₀) →
      (∀ i, w668408 E.w E.sc m (q i)) → (∀ i, E.v886155 m r₀ (q i)) → E.w295295 X →
      w530770 (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q X)) (E.S.v040221 (E.w158919 (fun _ => E.v500975 f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := w722392 (L := L) κ (k + κ + 4)
  obtain ⟨c₂, hR⟩ := w219536 hH k₂
  obtain ⟨c₃, hO⟩ := w775305 hH κ (k + κ + 4)
  obtain ⟨c₄, w922230⟩ := w481474.v377980 (L := L)
  obtain ⟨w319233, w057948⟩ := w983074.w644046 (L := L)
  obtain ⟨c₆, hN⟩ := w566013 (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233 + c₆, fun E hE ι _ _ m r₀ f f' q _ X hι hm1 w677183 hmn hf hf' hap w446516 w082701 hts'
    hadm w910240 hX => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w475648 : ((E.v333875 f + E.v333875 f' : ℕ) : ℝ) ≤ E.Z ^ 3 := w446516
  set r₁ := min r₀ (E.v333875 f + E.v333875 f') with w798269
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) w475648
  have w374473 : ∀ i, E.v886155 m r₁ (q i) := fun i => w163465 E (w910240 i) (min_le_left _ _)
  have w974027 : ∀ V, E.w454603 f V ≤ r₁ := fun V =>
    le_min (w082701 V) ((w008985 E f V).trans (Nat.le_add_right _ _))
  have w693150 : ∀ V, E.w454603 f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((w008985 E f' V).trans (Nat.le_add_left _ _))
  have w561876 : ∀ g : w263970 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.w454603 g V ≤ r₁) →
      E.w328791 m r₁ (E.Z ^ k₂)⁻¹ (E.v500975 g) := by
    intro g hg hgs
    have h := hR E (hE.mono (by omega)) m r₁ (w197837 g) g hm1 w677183 hmn hr₁ hg
      (by rw [w196028]; exact w481474.w680212 E hg) (by rw [w196028]; exact fun _ _ _ => le_rfl) hgs
    rwa [w196028] at h
  obtain ⟨w220291, hXs, w535100⟩ := w922230 E (hE.mono (by omega)) m r₁ q X hr₁ w374473 hX
  have w598021 : ∀ i, w369767 (X i) := (w834876.1 hX).1
  have w908779 : ∀ i, w369767 (w220291 i) := (w834876.1 hXs).1
  have hY : ∀ i, E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := fun i => (w910240 i).1.trans (w456043 E (w910240 i))
  have w653167 : ∀ i : ι, E.v886155 m r₁ E.top := fun i => w481474.w602048 E hr₁ (hY i)
  have w707875 : ∀ i : ι, E.v886155 m (E.v333875 f + E.v333875 f') E.top := fun i => w481474.w602048 E w475648 (hY i)
  have w061939 : ∀ i : ι, w668408 E.w E.sc m E.top := fun i =>
    w057948 E (hE.mono (by omega)) m r₁ E.top hm1 w677183 hmn hr₁ (w653167 i)
  have hpr : ∀ i, v780494 (fun o => E.v163401 r₁ (X i) o ≠ E.v163401 r₁ (w220291 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have := E.sc.w282656
    refine le_trans (le_of_eq ?_) ((w535100 i).trans (by linarith))
    exact w063112.w262259 fun o => ne_comm
  have w399197 : ∀ g : w263970 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.w454603 g V ≤ r₁) →
      dist (E.S.v040221 (E.w158919 (fun _ => E.v500975 g) q X)) (E.S.v040221 (E.w158919 (fun _ => E.v500975 g) (fun _ => E.top) w220291)) ≤
        (E.Z ^ (k + κ + 4))⁻¹ := fun g hg hgs =>
    hM E (hE.mono (by omega)) m r₁ (fun _ => E.v500975 g) q (fun _ => E.top) X w220291 hι
      (fun i => ⟨hm1, hmn, w677183, w481474.w680212 E hg, hadm i⟩)
      (fun i => ⟨hm1, hmn, w677183, w481474.w680212 E hg, w061939 i⟩) (fun _ => w561876 g hg hgs) w374473 w653167 hX hXs hpr
  have w110546 := w399197 f hf w974027
  have w469865 := w399197 f' hf' w693150
  have ho := hO E (hE.mono (by omega)) m f f' (fun _ => E.top) w220291 hι hm1 w677183 hmn hf hf' hap w446516 w061939 w707875 hXs
  have hn1 := hN E (hE.mono (by omega)) m (fun _ => E.v500975 f) q X
    (fun i => ⟨hm1, hmn, w677183, w481474.w680212 E hf, hadm i⟩) w598021
  have hn2 := hN E (hE.mono (by omega)) m (fun _ => E.v500975 f') (fun _ => E.top) w220291
    (fun i => ⟨hm1, hmn, w677183, w481474.w680212 E hf', w061939 i⟩) w908779
  exact w709674 E hι _ _ _ _ w110546 w469865 hn1 hn2 ho

theorem w862889 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r₀ : ℕ) (f f' : w263970 L) (a c : Option μ → w354910 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (W : ∀ i, w131897 → w778835 E.w.D (q' i)), G = 1 ∨ G = w818103 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.w431501 f f' →
      ((E.v333875 f + E.v333875 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.w454603 f V ≤ r₀) → (∀ V, E.w454603 f' V ≤ r₀) →
      (∀ i, E.w323743 m (a i) (q i)) → (∀ i, E.w323743 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.v500975 f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.v500975 f' τ j μ') →
      (∀ i, E.v886155 m r₀ (q i)) → (∀ i, E.v886155 m r₀ (q' i)) → E.w295295 X → E.w295295 W →
      (∀ i, v780494 (fun ω => E.v163401 r₀ (W i) ω ≠ E.w943211 G r₀ X i ω) ≤ E.sc.τ / 16) →
      w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 c q' W)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := w722392 (L := L) κ (k + κ + 4)
  obtain ⟨k₃, c₂, w649543⟩ := w388227 (L := L) k₂
  obtain ⟨c₃, hR⟩ := w219536 hH k₃
  obtain ⟨c₄, hO⟩ := w698996 hH κ (k + κ + 4)
  obtain ⟨w319233, w922230⟩ := w481474.v377980 (L := L)
  obtain ⟨c₆, w057948⟩ := w983074.w644046 (L := L)
  obtain ⟨w114470, hN⟩ := w566013 (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233 + c₆ + w114470, fun E hE μ _ _ m r₀ f f' a c G q q' _ _ X W hG hι hm1 w677183 hmn hf hf'
    hap w446516 w082701 hts' hFa hFc hale hcle w910240 w741999 hX hW hres => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w475648 : ((E.v333875 f + E.v333875 f' : ℕ) : ℝ) ≤ E.Z ^ 3 := w446516
  set r₁ := min r₀ (E.v333875 f + E.v333875 f') with w798269
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) w475648
  have w374473 : ∀ i, E.v886155 m r₁ (q i) := fun i => w163465 E (w910240 i) (min_le_left _ _)
  have w150800 : ∀ i, E.v886155 m r₁ (q' i) := fun i => w163465 E (w741999 i) (min_le_left _ _)
  have w974027 : ∀ V, E.w454603 f V ≤ r₁ := fun V =>
    le_min (w082701 V) ((w008985 E f V).trans (Nat.le_add_right _ _))
  have w693150 : ∀ V, E.w454603 f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((w008985 E f' V).trans (Nat.le_add_left _ _))
  have w561876 : ∀ g : w263970 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.w454603 g V ≤ r₁) →
      ∀ b : w354910 L, w354910.w662836 E.g m b → (∀ τ j μ', b τ j μ' ≤ E.v500975 g τ j μ') → E.w328791 m r₁ (E.Z ^ k₂)⁻¹ b := by
    intro g hg hgs b hb hbg
    have h := hR E (hE.mono (by omega)) m r₁ (w197837 g) g hm1 w677183 hmn hr₁ hg
      (by rw [w196028]; exact w481474.w680212 E hg) (by rw [w196028]; exact fun _ _ _ => le_rfl) hgs
    rw [w196028] at h
    exact w649543 E (hE.mono (by omega)) m r₁ b (E.v500975 g) hm1 w677183 hmn hb (w481474.w680212 E hg) hr₁ hbg h
  obtain ⟨w220291, hXs, w535100⟩ := w922230 E (hE.mono (by omega)) m r₁ q X hr₁ w374473 hX
  obtain ⟨hWs, w615213⟩ := w481474.w104478 E G w220291 hG hXs
  set w977970 : Option μ → w131897 → w778835 E.w.D E.top := fun i ω => ∑ j, G i j • w220291 j ω with w263826
  have w598021 : ∀ i, w369767 (X i) := (w834876.1 hX).1
  have w805217 : ∀ i, w369767 (w977970 i) := (w834876.1 hWs).1
  have hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := (w910240 none).1.trans (w456043 E (w910240 none))
  have w653167 : E.v886155 m r₁ E.top := w481474.w602048 E hr₁ hY
  have w707875 : E.v886155 m (E.v333875 f + E.v333875 f') E.top := w481474.w602048 E w475648 hY
  have w061939 : w668408 E.w E.sc m E.top := w057948 E (hE.mono (by omega)) m r₁ E.top hm1 w677183 hmn hr₁ w653167
  have hτ := E.sc.w282656
  have w587630 : ∀ i, v780494 (fun o => E.v163401 r₁ (X i) o ≠ E.v163401 r₁ (w220291 i) o) ≤ E.sc.τ / 32 := fun i =>
    le_trans (le_of_eq (w063112.w262259 fun o => ne_comm)) (w535100 i)
  have w876601 : ∀ i, v780494 (fun o => E.v163401 r₁ (W i) o ≠ E.v163401 r₁ (w977970 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have w800715 : v780494 (fun o => E.v163401 r₁ (W i) o ≠ E.w943211 G r₁ X i o) ≤ E.sc.τ / 16 :=
      le_trans (w357961.w080701.v724198.w344807 fun o ho h' =>
        ho (w804563 E G (r := r₀) (r' := r₁) (min_le_left _ _) (W i) X i o h')) (hres i)
    have w841431 : v780494 (fun o => E.w943211 G r₁ X i o ≠ E.w943211 G r₁ w220291 i o) ≤ E.sc.τ / 16 := by
      refine le_trans (w357961.w080701.v724198.w268309 (B := fun o => E.v163401 r₁ (X i) o ≠ E.v163401 r₁ (w220291 i) o)
        (C := fun o => E.v163401 r₁ (X none) o ≠ E.v163401 r₁ (w220291 none) o) fun o h1 h2 => ?_) ?_
      · push_neg at h1 h2
        refine not_not.2 (w802000 E G r₁ X w220291 i o fun j hj => ?_)
        rcases w507768 hG i j hj with rfl | rfl
        · exact h1
        · exact h2
      · linarith [w587630 i, w587630 none]
    have hWr : ∀ o, E.v163401 r₁ (w977970 i) o = E.w943211 G r₁ w220291 i o := fun o => by rw [w615213 r₁ hr₁ i]
    refine le_trans (w357961.w080701.v724198.w268309
      (B := fun o => E.v163401 r₁ (W i) o ≠ E.w943211 G r₁ X i o)
      (C := fun o => E.w943211 G r₁ X i o ≠ E.w943211 G r₁ w220291 i o) fun o h1 h2 => ?_) ?_
    · push_neg at h1 h2
      push_neg
      rw [hWr o, h1, h2]
    · linarith
  have w501096 : ∀ i, E.w323743 m (a i) E.top := fun i => ⟨hm1, hmn, w677183, (hFa i).2.2.2.1, w061939⟩
  have w922410 : ∀ i, E.w323743 m (c i) E.top := fun i => ⟨hm1, hmn, w677183, (hFc i).2.2.2.1, w061939⟩
  have w110546 := hM E (hE.mono (by omega)) m r₁ a q (fun _ => E.top) X w220291 hι hFa w501096
    (fun i => w561876 f hf w974027 (a i) (hFa i).2.2.2.1 (hale i)) w374473 (fun _ => w653167) hX hXs
    (fun i => le_trans (le_of_eq (w063112.w262259 fun o => Iff.rfl)) ((w587630 i).trans (by linarith)))
  have w469865 := hM E (hE.mono (by omega)) m r₁ c q' (fun _ => E.top) W w977970 hι hFc w922410
    (fun i => w561876 f' hf' w693150 (c i) (hFc i).2.2.2.1 (hcle i)) w150800 (fun _ => w653167) hW hWs w876601
  have ho := hO E (hE.mono (by omega)) m f f' a c G (fun _ => E.top) (fun _ => E.top) w220291 w977970 hG hι hm1 w677183 hmn hf hf'
    hap w446516 w501096 w922410 hale hcle (fun _ => w707875) (fun _ => w707875) hXs hWs (fun i => by
      rw [w063112.w030168 fun o h' => h' (by rw [w615213 _ w475648 i])]
      positivity)
  have hn1 := hN E (hE.mono (by omega)) m a q X hFa w598021
  have hn2 := hN E (hE.mono (by omega)) m c (fun _ => E.top) w977970 w922410 w805217
  exact w709674 E hι _ _ _ _ w110546 w469865 hn1 hn2 ho

theorem w825291 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r₀ q : ℕ) [NeZero q] (v : w556548 L) (f : w263970 L) (X : w131897 → w778835 E.w.D q) (n : E.S.X), 1 ≤ m →
      (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 → (∀ τ j, f τ j ≤ m) → w354910.w662836 E.g m (E.w740982 v) →
      (∀ τ j μ, E.w740982 v τ j μ ≤ E.v500975 f τ j μ) → (∀ V, E.w454603 f V ≤ r₀) → w668408 E.w E.sc m q →
      E.v886155 m r₀ q → w369767 X → E.S.w907786 n = 0 → dist n v887503.o ≤ E.A * E.Z ^ 2 →
      ∑ V ∈ E.v908082, E.S.b (E.ℛ.w293067 (E.w740982 (E.w336639 v V)) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.w740982 v) q X) n := by
  classical
  intro k
  obtain ⟨k', c₁, hG⟩ := w481474.w499764 (L := L) (k + 3)
  obtain ⟨c₂, hO⟩ := w862889 hH 0 k'
  refine ⟨c₁ + c₂ + k + 8, fun E hE m r₀ q _ v f X n hm1 w677183 hmn hr hf w573381 hvf w082701 hadm w910240 hX hn hdn => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have hcR : k + 8 ≤ E.w229224 := le_trans (by omega) hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + k + 8 ≠ 0)) hE.2.1
  have hβ : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  set δ := E.g.β * (E.Z ^ (k + 3))⁻¹ with hδ
  have w055743 : E.S.b 0 n = 0 := by
    have h := E.S.v485645.w110835 (0 : ℝ≥0) 0 (0 : E.w.W.M.F) n
    rw [w560912.w352774, w903466.v720974] at h
    simpa using h
  have w934531 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 / 2 := by have := pow_pos w019127 3; linarith
  have step : ∀ (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ A →
      E.S.b (E.ℛ.w293067 (E.w740982 (w481474.w418194 E v A)) q X) n +
          E.S.b (E.ℛ.w293067 (E.w740982 (E.w336639 v V)) q X) n - 2 * δ ≤
        E.S.b (E.ℛ.w293067 (E.w740982 (w481474.w418194 E v (insert V A))) q X) n := by
    intro A V hV
    have w404877 : w354910.w662836 E.g m (E.w740982 (E.w336639 v V)) := by
      rw [← w481474.w648636]; exact w481474.w457022 E w573381 _
    have w438496 : ∀ τ j μ', E.w740982 (E.w336639 v V) τ j μ' ≤ E.v500975 (w481474.w219555 E f V) τ j μ' :=
      fun τ j μ' => by
        rw [← w481474.w648636]; exact w481474.w072593 E hvf {V} τ j μ'
    have w880474 : w354910.w662836 E.g m (E.w740982 (w481474.w418194 E v A) + E.w740982 (E.w336639 v V)) := by
      rw [← w481474.w757709 E v hV]; exact w481474.w457022 E w573381 _
    rw [w481474.w757709 E v hV]
    set a := E.w740982 (w481474.w418194 E v A)
    set b := E.w740982 (E.w336639 v V)
    have w539438 : w354910.w662836 E.g m a := w481474.w457022 E w573381 A
    have w707003 : w354910.w662836 E.g m b := w404877
    have hFa : E.w323743 m a q := ⟨hm1, hmn, w677183, w539438, hadm⟩
    have w172889 : E.w323743 m b q := ⟨hm1, hmn, w677183, w707003, hadm⟩
    have w934791 : ∀ τ j, w481474.w273061 E f A τ j ≤ m := fun τ j => (w417064 E f A τ j).trans (hf τ j)
    have w455733 : ∀ τ j, w481474.w219555 E f V τ j ≤ m := fun τ j => (w417064 E f {V} τ j).trans (hf τ j)
    have htA := w481474.w754256 E w677183 w934791
    have htV := w481474.w754256 E w677183 w455733
    have w446516 : ((E.v333875 (w481474.w273061 E f A) + E.v333875 (w481474.w219555 E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      push_cast; linarith
    have w627430 : ∀ W, E.w454603 (w481474.w273061 E f A) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => w417064 E f A x.1 x.2) (w082701 W)
    have w058789 : ∀ W, E.w454603 (w481474.w219555 E f V) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => w417064 E f {V} x.1 x.2) (w082701 W)
    have w513829 : E.w295295 (fun _ : Option Empty => X) := by
      let e : w778835 E.w.D q ≃ (Option Empty → w778835 E.w.D q) :=
        { toFun := fun x _ => x, invFun := fun g => g none, left_inv := fun _ => rfl,
          right_inv := fun g => funext fun i => by cases i with | none => rfl | some e => exact e.elim }
      exact w063112.w523873 hX e
    have hs : ∀ c : w354910 L, E.w158919 (fun _ : Option Empty => c) (fun _ => q) (fun _ => X) = E.ℛ.w293067 c q X := by
      intro c
      simp [w158919, w381257]
    have w573418 := hO E (hE.mono (by omega)) (μ := Empty) m r₀ (w481474.w273061 E f A) (w481474.w219555 E f V)
      (fun _ => a) (fun _ => b) 1 (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp)
      hm1 w677183 hmn w934791 w455733 (w481474.w338441 E f f hV) w446516 w627430 w058789 (fun _ => hFa) (fun _ => w172889)
      (fun _ => w481474.w072593 E hvf A)
      (fun _ => w438496)
      (fun _ => w910240) (fun _ => w910240) w513829 w513829 (fun i => by
        rw [w063112.w030168 fun ω h' => h' (w654194 E r₀ X i ω).symm]
        have := E.sc.w282656
        positivity)
    rw [hs, hs] at w573418
    have w169087 := hG E (hE.mono (by omega)) m q a b X n hFa w172889 hX
      (w481474.w116781 E m v hV) w573418 hn hdn
    have w348573 : w733139 E.w E.sc E.w229224 E.B m a := ⟨hm1, hmn, E.g, E.w654594, E.w989337, w539438⟩
    have w425559 : w733139 E.w E.sc E.w229224 E.B m b := ⟨hm1, hmn, E.g, E.w654594, E.w989337, w707003⟩
    have w507208 : w733139 E.w E.sc E.w229224 E.B m (a + b) := by
      exact ⟨hm1, hmn, E.g, E.w654594, E.w989337, w880474⟩
    have hd := w920300.v476373.w830214 E.ℛ (by omega) w348573 w425559 w507208 hadm hX
    have hlip := w883580.w169977.w272206 E.S.v485645 (E.ℛ.w293067 (a + b) q X)
      (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X) hn
    have w829029 : dist (E.ℛ.w293067 (a + b) q X).w219048 (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X).w219048 ≤ E.sc.e * E.sc.T ^ 2 :=
      le_trans (w357961.w560912.w473092 E.S.v485645.w136977 _ _) hd
    have w719802 : dist n v887503.o ≤ E.g.β * E.Z ^ 3 := by
      rw [hA] at hdn; calc dist n v887503.o ≤ E.g.β * E.Z * E.Z ^ 2 := hdn
        _ = E.g.β * E.Z ^ 3 := by ring
    have w740289 : E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ δ := w008366 E k hcR hZT
    have w760735 : |E.S.b (E.ℛ.w293067 (a + b) q X) n - E.S.b (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X) n| ≤
        dist (E.ℛ.w293067 (a + b) q X).w219048 (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X).w219048 * dist n v887503.o := hlip
    have w667311 : E.S.b (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X) n - δ ≤ E.S.b (E.ℛ.w293067 (a + b) q X) n := by
      have h1 := (abs_le.1 w760735).1
      have h2 : dist (E.ℛ.w293067 (a + b) q X).w219048 (E.ℛ.w293067 a q X ⊞₂ E.ℛ.w293067 b q X).w219048 * dist n v887503.o ≤ δ :=
        le_trans (mul_le_mul w829029 w719802 dist_nonneg (mul_nonneg E.sc.w126749.le (by positivity))) w740289
      linarith
    linarith
  have key : ∀ A : Finset ((L ≃ₐ[ℚ] L) × ℕ),
      ∑ V ∈ A, E.S.b (E.ℛ.w293067 (E.w740982 (E.w336639 v V)) q X) n - A.card * (2 * δ) ≤
        E.S.b (E.ℛ.w293067 (E.w740982 (w481474.w418194 E v A)) q X) n := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h0 : E.w740982 (w481474.w418194 E v ∅) = 0 := by
        funext τ k μ
        simp [w740982, w481474.w418194]
      rw [h0, E.ℛ.zero, w055743]
      simp
    | insert V A hV ih =>
      rw [Finset.sum_insert hV, Finset.card_insert_of_notMem hV]
      have := step A V hV
      push_cast
      linarith
  have hk := key E.v908082
  rw [w481474.w751006] at hk
  have hfin : (E.v908082.card : ℝ) * (2 * δ) ≤ E.g.β * (E.Z ^ k)⁻¹ := w258166 E k w195375
  linarith

end w920300.w541013

end
