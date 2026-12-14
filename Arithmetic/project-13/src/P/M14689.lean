import P.M01848
import P.M56778
import P.M24598

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w851963

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def w209535 (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def w028521 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * v376252 σ n κ x y * b y

def w944863 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem w426650 [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    w028521 κ a (b + b') = w028521 κ a b + w028521 κ a b' := by
  simp only [w028521, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem w922784 [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    w028521 κ (θ • b + r) e = θ * w028521 κ b e + w028521 κ r e := by
  simp only [w028521, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem w662290 [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    w028521 κ r (w209535 q) = κ * w944863 r q.1 q.2 := by
  simp only [w028521, w209535, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [w944863, w075803.v376252, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [w075803.v376252, hρ]
  · simp

omit [DecidableEq σ] in
theorem w800187 (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    w944863 r ρ 0 = (w499190 (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [w944863, w499190]

omit [DecidableEq σ] in
theorem w563572 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    w944863 r ρ (k + 1) = w944863 r ρ k + (w499190 (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [w944863, w499190, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem w707798 (α γ : σ) (h : 0 < n) :
    w646265 α γ (⟨0, h⟩ : Fin n) = w209535 (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [w646265, w209535, Fin.ext_iff]

theorem w153431 {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    w646265 α γ (⟨k + 1, h⟩ : Fin n) =
        w209535 (α, ⟨k + 1, h⟩) + w209535 (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [w646265, w209535, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [w646265, w209535, Fin.ext_iff, hl]
    · simp [w646265, w209535, hl, hl']

theorem w969253 [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : w499190 (fun i => r (α, i)) j = w499190 (fun i => r (γ, i)) j) :
    w028521 κ r (w646265 α γ j) = w028521 κ r (w646265 γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [w707798, w707798, w662290, w662290]
    simp only [w800187]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [w153431 hαγ, w153431 hαγ.symm, w426650, w426650,
      w662290, w662290, w662290, w662290]
    simp only [w563572]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem w993206 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    w499190 (fun i => w646265 α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold w499190
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [w646265, hαγ, hi]) (by simp)]
  simp [w646265]

theorem w448988 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    w499190 (fun i => w646265 α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold w499190
  cases k with
  | zero => simp [w646265, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [w646265, hαγ.symm]
      omega) (by simp)]
    simp [w646265, hαγ.symm]

theorem w216628 (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    w499190 (fun i => θ * f i + g i) m = θ * w499190 f m + w499190 g m := by
  simp only [w499190, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem w646664 (f : Fin n → ℝ≥0) (i : Fin n) : w499190 f i = f i + w499190 f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have w573381 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [w499190, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem w116170 {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : w004246 (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • w646265 X Y j + r ∧
      (∀ m, w499190 (fun i => r (Y, i)) m ≤ w499190 (fun i => r (X, i)) m) ∧
      w499190 (fun i => r (X, i)) j = w499190 (fun i => r (Y, i)) j := by
  set e := w646265 X Y j with he
  set θ : ℝ≥0 := w499190 (fun i => a (X, i)) j - w499190 (fun i => a (Y, i)) j with hθ
  have w262054 : (θ : ℝ) = w499190 (fun i => a (X, i)) j - w499190 (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, w646265]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := w646664 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have w911673 := NNReal.coe_le_coe.2 h4
      push_cast at h5 w911673 ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := w646664 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have w911673 := NNReal.coe_le_coe.2 h4
      push_cast at h5 w911673 ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have w378092 : ∀ ρ m, (w499190 (fun i => a (ρ, i)) m : ℝ) =
      θ * w499190 (fun i => e (ρ, i)) m + w499190 (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := w216628 θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := w378092 X m
    have h2 := w378092 Y m
    rw [he, w993206 hXY] at h1
    rw [he, w448988 hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases w242643 : m ≤ (j : ℕ)
      · have w369151 : m = j := by omega
        rw [ite_eq_left w242643] at h1
        subst w369151
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right w242643] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := w378092 X j
    have h2 := w378092 Y j
    rw [he, w993206 hXY, ite_eq_left le_rfl] at h1
    rw [he, w448988 hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights

section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
  {ξ : w672285 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → w131897 → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem w743485 {M : Matrix σ A (v608917 p)} (hM : w012146 M) (v : σ → v608917 p)
    (w573381 : ∀ α, IsUnit (v α)) :
    w012146 (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (w573381 α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold w012146
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem w121889 {M : Matrix σ A (v608917 p)} {X Y : σ} (hXY : X ≠ Y) (d : v608917 p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : v608917 p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : v608917 p)) Y d α * M α l) Y +
          ((p : v608917 p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : v608917 p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem w736842 {Y : σ} {d : v608917 p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : v608917 p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem w025927 {M : Matrix σ A (v608917 p)} (hM : w012146 M) {X Y : σ} (hXY : X ≠ Y)
    {d : v608917 p}
    (hd : IsUnit d) : w012146 (M.updateRow Y (d • M Y + M X)) := by
  rw [w121889 hXY d]
  exact w682013.w289083.w025927 (w743485 hM _ (w736842 hd)) (Ne.symm hXY) _

theorem w289701 (hr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω))
    {M : Matrix σ A (v608917 p)}
    (hM : w012146 M) {X Y : σ} (hXY : X ≠ Y) {d : v608917 p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, w499190 (fun i => b (Y, i)) m ≤ w499190 (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [w121889 hXY d, hr.w381272 Z _ b Y X 0 1 (Ne.symm hXY) w512847
      (w743485 hM _ (w736842 hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ w512847 hM (w736842 hd)

theorem w521753 (hr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω))
    {M : Matrix σ A (v608917 p)}
    (hM : w012146 M) {X Y : σ} (hXY : X ≠ Y) {d : v608917 p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, w499190 (fun i => b (Y, i)) m ≤ w499190 (fun i => b (X, i)) m) :
    ξ Z (w470101 X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : w012146 (w470101 X Y d M) :=
      w682013.w530675.w698487 (w361283.w353751 hXY) d hM
  rw [← w289701 hr w512847 hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ w512847 (w025927 hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, w470101, w771942, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, w470101, w771942, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, w470101, w771942, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp

theorem w981666 (hr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω))
    {M : Matrix σ A (v608917 p)}
    (hM : w012146 M) {X Y : σ} (hXY : X ≠ Y) {d : v608917 p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, w499190 (fun i => r (Y, i)) m ≤ w499190 (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : w499190 (fun i => r (X, i)) j = w499190 (fun i => r (Y, i)) j) :
    w530770 (ξ Z M r) (ξ Z (w470101 X Y d M) (w646265 X Y j)) =
             w028521 κ r (w646265 X Y j) := by
  have he : ∀ m, w499190 (fun i => w646265 X Y j (Y, i)) m ≤
      w499190 (fun i => w646265 X Y j (X, i)) m := by
    intro m
    rw [w993206 hXY, w448988 hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => w646265 X Y j (Equiv.swap X Y q.1, q.2)) =
      w646265 Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [w646265, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [w646265, hXY, Ne.symm hXY]
      · simp [w646265, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [w521753 hr w512847 hM hXY hd he, hswap, ← w289701 hr w512847 hM hXY hd hr₁,
    hr.gram Z _ r _ w512847 (w025927 hM hXY hd)]
  exact (w969253 κ r hXY j hr₂).symm

end Frames

end w851963

open Classical in
theorem w450835 : w851963 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c w512847 hw hinj hI hP
  obtain ⟨B₀, w842139, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, w012146 (w771942 top bot t w) :=
      fun t => w682013.w530675.w698487 hinj t hw
  have w640523 : ∀ (t : v608917 p) {M : Matrix σ A (v608917 p)}, w012146 M →
      w012146 (w470101 (top β) (bot β) t M) :=
    fun t _ hM => w682013.w530675.w698487 (w361283.w353751 hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := w646265 (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, w646265]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have w829438 : ∀ t, ξ Z (w771942 top bot t w) e = ξ Z (w470101 (top β) (bot β) t w) e :=
      fun t =>
    w361283.w620477 hr w512847 S (hframe t) (w640523 t hw)
        (w361283.w415501 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 w842139 h (Finset.mem_insert_self _ _)
  have w239453 : ∀ t, ξ Z (w771942 top bot t w) (θ • e) = θ • ξ Z (w771942 top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e w512847 (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [w904492.w628217.w407761, w239453]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (w829438 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra w371273
    apply ht
    rw [w904492.w628217.w407761, w239453]
    exact congrArg (θ • ·) ((hB t w371273 _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (w829438 _).symm)
  have w375690 : (θ • c).v201174 ≤ θ * (v296260 n κ (fun i => e (top β, i)) - v296260 n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).v201174 = θ * c.v201174 := by
      simp [w904492.w628217.v201174, w904492.w628217.w366098, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have w527694 : w202788 κ top bot (θ • e) =
      θ * (v296260 n κ (fun i => e (top β, i)) - v296260 n κ fun i => e (bot β, i)) := by
    unfold w202788
    rw [Finset.sum_eq_single β]
    · simp only [w075803.v296260, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ w713276
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact w713276 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact w713276 (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [w075803.v296260, h1, h2]
    · simp
  have w573381 : ∀ v, w530770 (ξ Z (w771942 top bot (N v : v608917 p) w) a)
      (ξ Z (w771942 top bot (N v : v608917 p) w) e) ≤
      c.v748064 (w910115 (N v : ZMod p)) (ξ Z (w771942 top bot (N v : v608917 p) w) a) := by
    intro v
    set u : v608917 p := (N v : v608917 p) with hu
    set M := w771942 top bot u w with hM
    obtain ⟨w930615, r, hθ₁, hsplit, hr₁, hr₂⟩ := w851963.w116170 hXY (hI β) j
    have w167635 : w910115 (N v : ZMod p) = ((u.coeff 0 : w080701.w702044 p) : OnePoint (w080701.w702044 p)) := by
      simp only [w910115, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 w842139 h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have w423081 := hB _ huB u rfl
    have w254702 : w225675 (ξ Z M e) ^ 2 = w851963.w028521 κ e e := by
      rw [← w206583]
      exact hr.gram Z M e e w512847 (hframe u)
    have w929615 : w225675 (ξ Z w e) ^ 2 = w851963.w028521 κ e e := by
      rw [← w206583]
      exact hr.gram Z w e e w512847 hw
    have w512893 : w225675 c = w225675 (ξ Z M e) := by
      rw [← w904492.w628217.w528274 c ((u.coeff 0 : w080701.w702044 p) : OnePoint (w080701.w702044 p)), w423081.1,
          hM, w829438]
    have hcon : w851963.w028521 κ e e ≤ c.v748064 (w910115 (N v : ZMod p)) (ξ Z M e) := by
      rw [← w929615, w167635, hM, w829438]
      exact w423081.2
    have hlip := w904492.w628217.w887848 c (w910115 (N v : ZMod p)) (ξ Z M e) (w930615 • ξ Z M e)
    have hdist : dist (ξ Z M e) (w930615 • ξ Z M e) = (1 - w930615) * w225675 (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - w930615 := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (w930615 • ξ Z M e) ^ 2 = ((1 - w930615) * w225675 (ξ Z M e)) ^ 2 := by
        rw [v758105, w889675, w659468, w206583]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (w603083 _)) two_ne_zero).1 h2
    have hcst : w530770 (w904492.w628217.w220534 (w904492.w143928.v254319 (w080701.w702044 p) p) (ξ Z M r)) c =
        w851963.w028521 κ r e := by
      refine tendsto_nhds_unique (w904492.w628217.w784594 _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : w080701.w702044 p => (t : OnePoint (w080701.w702044 p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra w371273
        apply hx
        have w425559 : t ∉ B₀ := fun h => w371273 (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => w371273 (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := w361283.w620477 hr w512847 S (w640523 (t' - u) (hframe u))
            (w640523 t' hw)
          (w361283.w273340 hinj β t' u w) he0
        beta_reduce
        rw [w904492.w628217.w714518, (hB t w425559 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (w851963.w981666 hr w512847 (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = w930615 • ξ Z M e ⊞₂ ξ Z M r := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r w512847 (hframe u), hr.smul Z _ w930615 e w512847 (hframe u)]
    have w046396 := w904492.w628217.w935685 c (w910115 (N v : ZMod p)) (w930615 • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at w046396
    have hip : w530770 (ξ Z M a) (ξ Z M e) = w930615 * w851963.w028521 κ e e + w851963.w028521 κ
        r e := by
      rw [hr.gram Z M a e w512847 (hframe u)]
      conv_lhs => rw [hsplit]
      exact w851963.w922784 κ w930615 e r e
    have hsq : (1 - (w930615 : ℝ)) * w225675 (ξ Z M e) * w225675 (ξ Z M e) =
        (1 - w930615) * w851963.w028521 κ e e := by
      rw [mul_assoc, ← sq, w254702]
    rw [hdist, w512893, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, w530770 (ξ Z (w771942 top bot (N v : v608917 p) w) a)
      (ξ Z (w771942 top bot (N v : v608917 p) w) (θ • e)) ≤
      (θ • c).v748064 (w910115 (N v : ZMod p)) (ξ Z (w771942 top bot (N v : v608917 p) w) a) := by
    intro v
    rw [w239453, w659468, w904492.w628217.w148742]
    exact mul_le_mul_of_nonneg_left (w573381 v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end w439130.w906888.w565755.w569116
