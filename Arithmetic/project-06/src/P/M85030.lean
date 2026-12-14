module
public import P.M30898
public import P.M51217
public import P.M15277
public import P.M69788

@[expose] public section

namespace w439130.v875870.w604267.w230808
open w667230 w439130.V.w052580 w439130.v875870 w439130.v875870.w230808

section Norms
variable {F : Type} [Field F] [NumberField F]

private theorem v830628 (hL : w110534) (w : w877358 F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have w462571 : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc w462571)

private theorem w280028 (hL : w110534) (w : w877358 F) {m n : ℕ} (N : Fin m → Fin n → ℕ+)
    (i : Fin m) (j : Fin n) : w.bound (N i j) ≤ w.bound (∏ i, ∏ j, N i j) :=
  (w317131 hL w (N i) j).trans (w317131 hL w (fun i => ∏ j, N i j) i)

private theorem w147586 (hL : w110534) (w : w877358 F) {n m : ℕ} (u : Fin n → F) (v : Fin m → F)
    (c : Fin n → Fin m → F) (B : ℕ+) (hc : ∀ i j, w.norm (c i j) ≤ w.bound B) (huv : ∀ i, u i = ∑ j, c i j * v j) :
    ⨆ i, w.norm (u i) ≤ w.bound (2 ^ m * B) * ⨆ j, w.norm (v j) := by
  have hS : 0 ≤ ⨆ j, w.norm (v j) := Real.iSup_nonneg fun j => ((hL F).1 w (v j) 0).2.2.1
  have hB : 0 ≤ w.bound B := zero_le_one.trans ((hL F).2.1 w B 1).1
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS)
  rw [huv i, ((hL F).2.1 w (2 ^ m) B).2.1, w312872 hL, mul_assoc]
  refine v830628 hL w _ _ (mul_nonneg hB hS) fun j => ?_
  rw [((hL F).1 w _ _).1]
  exact mul_le_mul (hc i j) (le_ciSup (Finite.bddAbove_range fun j => w.norm (v j)) j) ((hL F).1 w _ 0).2.2.1 hB

private theorem w662203 (hL : w110534) (w : w877358 F) {l S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    {A B B' : ℕ+} (hA : |l + Real.log S'| ≤ Real.log (w.bound A)) (h₁ : S ≤ w.bound B * S')
    (h₂ : S' ≤ w.bound B' * S) : |l + Real.log S| ≤ Real.log (w.bound (A * B * B')) := by
  have hb : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have w713276 : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hb N)).ne'
  rw [((hL F).2.1 w (A * B) B').2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (w713276 A) (w713276 B)) (w713276 B'),
    Real.log_mul (w713276 A) (w713276 B)]
  have w274833 := Real.log_nonneg (hb B)
  have w537747 := Real.log_nonneg (hb B')
  rcases hS.eq_or_lt with rfl | hpos
  · have h0 : S' = 0 := le_antisymm (by simpa using h₂) hS'
    subst h0
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]
  · have w842435 : 0 < S' := by
      refine lt_of_le_of_ne hS' fun h0 => ?_
      rw [← h0, mul_zero] at h₁
      linarith
    have l₁ : Real.log S ≤ Real.log (w.bound B) + Real.log S' := by
      rw [← Real.log_mul (w713276 B) w842435.ne']
      exact Real.log_le_log hpos h₁
    have l₂ : Real.log S' ≤ Real.log (w.bound B') + Real.log S := by
      rw [← Real.log_mul (w713276 B') hpos.ne']
      exact Real.log_le_log w842435 h₂
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]

end Norms

variable {k : Type} [Field k] {V : w667230 k}

private theorem w465244 {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : w085055 Y U h) {x : V.X} (hx : x ∈ U.1) (i : Fin n) : h i ∈ w943580 Y x := by
  classical
  refine (hh x hx (h i)).2 ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rw [Pi.single_apply]
  split_ifs
  exacts [(w461946 x).one_mem, (w461946 x).zero_mem]

private theorem w135050 {Y : V.X.IdealSheafData} {x : V.X} {f : V.K} (hf : f ∈ w943580 Y x) :
    w078076 x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

private theorem w752993 {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {n m : ℕ} {h : Fin n → V.K}
    {h' : Fin m → V.K} (hh : w085055 Y U h) (hh' : w085055 Y U' h') {x : V.X} (hx : x ∈ U.1)
    (hx' : x ∈ U'.1) : ∃ C : Fin n → Fin m → V.K, (∀ i j, w078076 x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * h' j := by
  choose C hC hsum using fun i => (hh' x hx' (h i)).1 (w465244 hh hx i)
  exact ⟨C, hC, hsum⟩

end w439130.v875870.w604267.w230808

namespace w439130.v875870.w604267
open w667230 w439130.V.w052580 w439130.v875870 w439130.v875870.w230808 w439130.v875870.w604267.w230808

theorem w295738 : w230808 := by
  intro hL hB _ k _ _ V Y l U n h s t hW hh ht N
  by_cases w713276 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ w713276⟩
  choose w094395 w733626 hx w986635 w370229 hxU hhx htx w374197 using hW
  have w639332 : ∀ x, ∃ (C : Fin n → Fin (w733626 x) → V.K) (D : Fin (w733626 x) → Fin n → V.K), x ∈ U.1 →
      ((∀ i j, w078076 x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * hx x j) ∧
      ((∀ j i, w078076 x (D j i)) ∧ ∀ j, hx x j = ∑ i, D j i * h i) := by
    intro x
    by_cases w181987 : x ∈ U.1
    · obtain ⟨C, hC⟩ := w752993 hh (hhx x) w181987 (hxU x)
      obtain ⟨D, hD⟩ := w752993 (hhx x) hh (hxU x) w181987
      exact ⟨C, D, fun _ => ⟨hC, hD⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' w181987⟩
  choose C D hCD using w639332
  have hO : ∀ x, ∃ O : V.X.Opens, x ∈ O ∧ O ≤ (w094395 x).1 ∧ (x ∈ U.1 → ∀ y ∈ O,
      (∀ i j, w078076 y (C x i j)) ∧ ∀ j i, w078076 y (D x j i)) := by
    intro x
    by_cases w181987 : x ∈ U.1
    · obtain ⟨O₁, h₁, w465270⟩ := w101437 (fun p : Fin n × Fin (w733626 x) => C x p.1 p.2)
        fun p => (hCD x w181987).1.1 p.1 p.2
      obtain ⟨O₂, h₂, w502098⟩ := w101437 (fun p : Fin (w733626 x) × Fin n => D x p.1 p.2)
        fun p => (hCD x w181987).2.1 p.1 p.2
      exact ⟨O₁ ⊓ O₂ ⊓ (w094395 x).1, ⟨⟨h₁, h₂⟩, hxU x⟩, inf_le_right,
        fun _ y hy => ⟨fun i j => w465270 y hy.1.1 (i, j), fun j i => w502098 y hy.1.2 (j, i)⟩⟩
    · exact ⟨(w094395 x).1, hxU x, le_rfl, fun h' => absurd h' w181987⟩
  choose O w538510 w535117 w242043 using hO
  obtain ⟨m, xa, g, c, hxa, hreg, hsum, w462571⟩ := w766747 U O w713276 fun x _ => w538510 x
  obtain ⟨M, hM⟩ := w057872 hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have w189907 : ∀ (a : Fin m) (f : V.K), (∀ y ∈ U.1, y ∈ O (xa a) → w078076 y f) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F), P.pt ∈ U.1 →
        w078076 P.pt f → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.v080867 (g a)) →
          w.norm (P.v080867 f) ≤ w.bound N' := by
    intro a f hf
    obtain ⟨e, he⟩ := w462571 a f hf
    exact w371360 hL hB ht (fun y hy => (hreg a y hy).1) he N M
  have w525770 : ∀ x (j : Fin (w986635 x)), ∀ y ∈ (w094395 x).1, w078076 y (w370229 x j) := fun x j =>
    (htx x (w370229 x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose NT w690640 using fun a (j : Fin (w986635 (xa a))) =>
    w189907 a (w370229 (xa a) j) fun y _ hy => w525770 _ j y (w535117 _ hy)
  choose w119097 w415848 using fun a (i : Fin n) (j : Fin (w733626 (xa a))) =>
    w189907 a (C (xa a) i j) fun y _ hy => (w242043 _ (hxa a) y hy).1 i j
  choose w278384 w393929 using fun a (j : Fin (w733626 (xa a))) (i : Fin n) =>
    w189907 a (D (xa a) j i) fun y _ hy => (w242043 _ (hxa a) y hy).2 j i
  choose w219913 w493987 using fun a => w374197 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, w219913 a * (2 ^ w733626 (xa a) * ∏ i, ∏ j, w119097 a i j) * (2 ^ n * ∏ j, ∏ i, w278384 a j i),
    fun F _ _ _ P w w654338 w768970 w462405 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w w654338 w462405
  have hga : w784698 P.pt (g a) := by
    refine P.w603097.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have w445687 : P.pt ∈ O (xa a) := (hreg a P.pt w654338).2.2 hga
  have hPx : P.pt ∈ (w094395 (xa a)).1 := w535117 _ w445687
  have w752705 := w493987 a F P w hPx w768970 fun j =>
    (w690640 a j F P w w654338 (w525770 _ j _ hPx) w462405 ha).trans (w317131 hL w (NT a) j)
  have w095606 := (w242043 _ (hxa a) _ w445687).1
  have w758293 := (w242043 _ (hxa a) _ w445687).2
  have w002306 : ∀ i, w078076 P.pt (h i) := fun i =>
    w135050 (w465244 hh w654338 i)
  have w064773 : ∀ j, w078076 P.pt (hx (xa a) j) := fun j =>
    w135050 (w465244 (hhx _) hPx j)
  have h₁ := w147586 hL w (fun i => P.v080867 (h i)) (fun j => P.v080867 (hx (xa a) j))
    (fun i j => P.v080867 (C (xa a) i j)) (∏ i, ∏ j, w119097 a i j)
    (fun i j => (w415848 a i j F P w w654338 (w095606 i j) w462405 ha).trans (w280028 hL w (w119097 a) i j))
    fun i => by
      rw [(hCD _ (hxa a)).1.2 i, w963184 P _ fun j => (w461946 P.pt).mul_mem (w095606 i j) (w064773 j)]
      exact Finset.sum_congr rfl fun j _ => P.w289981 (w095606 i j) (w064773 j)
  have h₂ := w147586 hL w (fun j => P.v080867 (hx (xa a) j)) (fun i => P.v080867 (h i))
    (fun j i => P.v080867 (D (xa a) j i)) (∏ j, ∏ i, w278384 a j i)
    (fun j i => (w393929 a j i F P w w654338 (w758293 j i) w462405 ha).trans (w280028 hL w (w278384 a) j i))
    fun j => by
      rw [(hCD _ (hxa a)).2.2 j, w963184 P _ fun i => (w461946 P.pt).mul_mem (w758293 j i) (w002306 i)]
      exact Finset.sum_congr rfl fun i _ => P.w289981 (w758293 j i) (w002306 i)
  have w313712 : 1 ≤ w.bound (w219913 a * (2 ^ w733626 (xa a) * ∏ i, ∏ j, w119097 a i j) * (2 ^ n * ∏ j, ∏ i, w278384 a j i)) :=
    ((hL F).2.1 w _ 1).1
  exact (w662203 hL w (Real.iSup_nonneg fun i => ((hL F).1 w _ 0).2.2.1)
    (Real.iSup_nonneg fun j => ((hL F).1 w _ 0).2.2.1) w752705 h₁ h₂).trans
    (Real.log_le_log (one_pos.trans_le w313712) (w317131 hL w
      (fun a => w219913 a * (2 ^ w733626 (xa a) * ∏ i, ∏ j, w119097 a i j) * (2 ^ n * ∏ j, ∏ i, w278384 a j i)) a))

end w439130.v875870.w604267
