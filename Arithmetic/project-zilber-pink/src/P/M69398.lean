module

public import P.M86327

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w918413
variable {P V V' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def w509897 (y' : V' → P) (y : V → P) (p : P) (k : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∀ a a' b b', (∀ v, y' v = p → a v = a' v) → (∀ v, y v = p → b v = b' v) → k a b = k a' b'

def Loc (y' : V' → P) (y : V → P) (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), (∀ p, w509897 y' y p (k p)) ∧
    ∀ a b, K a b = ∏ p ∈ s, k p a b

def w142603 [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (K : (∀ v, X' v) → (∀ v, X v) → ℚ)
    (T : (∀ v, X v) → ℚ) (a : ∀ v, X' v) : ℚ :=
  ∑ b, K a b * T b

section closure
variable {y' : V' → P} {y : V → P} {K K' : (∀ v, X' v) → (∀ v, X v) → ℚ}

theorem Loc.v122109 : Loc y' y (fun (_ : ∀ v, X' v) (_ : ∀ v, X v) => (1 : ℚ)) :=
  ⟨∅, fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩

theorem w509897.v807956 {p : P} (h : w509897 y' y p K) : Loc y' y K := by
  classical
  refine ⟨{p}, fun q => if q = p then K else fun _ _ => 1, fun q => ?_, fun a b => by simp⟩
  dsimp only
  split_ifs with hq
  · exact hq ▸ h
  · exact fun _ _ _ _ _ _ => rfl

theorem Loc.v266326 (h : Loc y' y K) (t : Finset P) :
    ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), t ⊆ s ∧ (∀ p, w509897 y' y p (k p)) ∧
      ∀ u, s ⊆ u → ∀ a b, K a b = ∏ p ∈ u, k p a b := by
  classical
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨t ∪ s, fun p a b => if p ∈ s then k p a b else 1, subset_union_left,
    fun p a a' b b' ha hb => by simp only [hk p a a' b b' ha hb], fun u hu a b => ?_⟩
  simp only [hK, prod_ite_mem, inter_eq_right.2 (union_subset_right hu)]

theorem Loc.mul (h : Loc y' y K) (h' : Loc y' y K') : Loc y' y fun a b => K a b * K' a b := by
  obtain ⟨s, k, -, hk, hK⟩ := h.v266326 ∅
  obtain ⟨s', k', hs, hk', hK'⟩ := h'.v266326 s
  refine ⟨s', fun p a b => k p a b * k' p a b, fun p a a' b b' ha hb => ?_, fun a b => ?_⟩
  · simp only [hk p a a' b b' ha hb, hk' p a a' b b' ha hb]
  · simp only [hK s' hs, hK' s' subset_rfl, ← prod_mul_distrib]

theorem Loc.v227210 {ι : Type} (t : Finset ι) {L : ι → (∀ v, X' v) → (∀ v, X v) → ℚ}
    (h : ∀ i ∈ t, Loc y' y (L i)) :
    Loc y' y fun a b => ∏ i ∈ t, L i a b := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact Loc.v122109
  | insert i t hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self i t)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Loc.congr (h : Loc y' y K) (e : ∀ a b, K' a b = K a b) : Loc y' y K' :=
  let ⟨s, k, hk, hK⟩ := h
  ⟨s, k, hk, fun a b => (e a b).trans (hK a b)⟩

theorem Loc.w250658 [Fintype V] {Y : V → Type} (y : V → P) (L : ∀ v, Y v → X v → ℚ) :
    Loc y y fun (a : ∀ v, Y v) (b : ∀ v, X v) => ∏ v, L v (a v) (b v) :=
  Loc.v227210 univ fun v _ => w509897.v807956 (p := y v) fun a a' b b' ha hb => by
    simp only [ha v rfl, hb v rfl]

def w163708 (y' : V' → P) (y : V → P) (g : (∀ v, X' v) → ∀ v, X v) : Prop :=
  ∀ v a a', (∀ u, y' u = y v → a u = a' u) → g a v = g a' v

open Classical in
theorem Loc.subst [Fintype V] {g : (∀ v, X' v) → ∀ v, X v} (hg : w163708 y' y g) :
    Loc y' y fun a b => if b = g a then (1 : ℚ) else 0 := by
  refine (Loc.v227210 univ fun v _ =>
    w509897.v807956 (p := y v) (K := fun a b => if b v = g a v then (1 : ℚ) else 0)
      fun a a' b b' ha hb => by simp only [hb v rfl, hg v a a' ha]).congr fun a b => ?_
  show (if b = g a then (1 : ℚ) else 0) = ∏ v, if b v = g a v then (1 : ℚ) else 0
  split_ifs with hb
  · simp [hb]
  · obtain ⟨v, w573381⟩ := Function.ne_iff.1 hb
    exact (prod_eq_zero (mem_univ v) (if_neg w573381)).symm

theorem w163708.v074346 {h : V → V'} (hy : ∀ v, y' (h v) = y v) (r : ∀ v, X' (h v) → X v) :
    w163708 y' y fun (a : ∀ v, X' v) v => r v (a (h v)) :=
  fun v a a' ha => congrArg (r v) (ha (h v) (hy v))

theorem Loc.w303925 {U U' : Type} {Y : U → Type} {Y' : U' → Type} {w : U → P} {w' : U' → P}
    (h : Loc y' y K) {g : (∀ u, Y u) → ∀ v, X v} {g' : (∀ u, Y' u) → ∀ v, X' v}
    (hg : w163708 w y g) (hg' : w163708 w' y' g') :
    Loc w' w fun a b => K (g' a) (g b) :=
  let ⟨s, k, hk, hK⟩ := h
  ⟨s, fun p a b => k p (g' a) (g b), fun p a a' b b' ha hb =>
    hk p _ _ _ _ (fun v w573381 => hg' v a a' fun u hu => ha u (hu.trans w573381))
      (fun v w573381 => hg v b b' fun u hu => hb u (hu.trans w573381)), fun _ _ => hK _ _⟩

end closure

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

theorem w342840 (K : (∀ v, X' v) → (∀ v, X v) → ℚ) (S T : (∀ v, X v) → ℚ) :
    w142603 K (S + T) = w142603 K S + w142603 K T := by
  ext
  simp [w142603, mul_add, sum_add_distrib]

theorem w902425 (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : w142603 K (0 : (∀ v, X v) → ℚ) = 0 := by
  funext a
  simp [w142603]

open Classical in
theorem w148508 (c : (∀ v, X' v) → ℚ) (g : (∀ v, X' v) → ∀ v, X v) (T : (∀ v, X v) → ℚ)
    (a : ∀ v, X' v) :
    w142603 (fun a b => c a * if b = g a then (1 : ℚ) else 0) T a = c a * T (g a) := by
  simp [w142603]

def w946033 {ι : Type} [DecidableEq ι] (β : V → ι) (x₀ m : ∀ v, X v) (i : ι) (v : V) : X v :=
  if β v = i then m v else x₀ v

open Classical in
theorem w590658 {ι : Type} [Fintype ι] [DecidableEq ι] (β : V → ι) (x₀ : ∀ v, X v)
    (H : (ι → ∀ v, X v) → ℚ) :
    ∑ μ : ι → ∀ v, X v, (∏ i, if ∀ v, β v ≠ i → μ i v = x₀ v then (1 : ℚ) else 0) * H μ =
      ∑ m, H (w946033 β x₀ m) := by
  simp only [Fintype.prod_boole, boole_mul, ← sum_filter]
  refine (sum_nbij' (w946033 β x₀) (fun μ v => μ (β v) v)
    (fun m _ => mem_filter.2 ⟨mem_univ _, fun i v w573381 => if_neg w573381⟩) (fun _ _ => mem_univ _)
    (fun m _ => funext fun v => if_pos rfl) (fun μ h => funext fun i => funext fun v => ?_)
    fun _ _ => rfl).symm
  by_cases w573381 : β v = i
  · subst w573381
    exact if_pos rfl
  · exact (if_neg w573381).trans ((mem_filter.1 h).2 i v w573381).symm

theorem Loc.comp {y'' : V'' → P} {y : V → P} {y' : V' → P} {K : (∀ v, X'' v) → (∀ v, X v) → ℚ}
    {K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : Loc y'' y K) (h' : Loc y y' K') (x₀ : ∀ v, X v) :
    Loc y'' y' fun a c => ∑ b, K a b * K' b c := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.v266326 (univ.image y)
  obtain ⟨u, k', hu, hk', hK'⟩ := h'.v266326 s
  let β : V → u := fun v => ⟨y v, hu (hs (by simp))⟩
  refine ⟨u, fun p a c =>
      ∑ m, (if ∀ v, y v ≠ p → m v = x₀ v then 1 else 0) * (k p a m * k' p m c),
    fun p a a' c c' ha hc => sum_congr rfl fun m _ => by
      simp only [hk p a a' m m ha fun _ _ => rfl, hk' p m m c c' (fun _ _ => rfl) hc],
    fun a c => (sum_congr rfl fun m _ => ?_).trans
      ((w590658 β x₀ fun μ => ∏ i : u, k i a (μ i) * k' i (μ i) c).symm.trans ?_)⟩
  · rw [hK u hu, hK' u subset_rfl, ← prod_mul_distrib, ← prod_coe_sort (s := u)]
    exact prod_congr rfl fun i _ => congrArg₂ (· * ·)
      (hk i a a m _ (fun _ _ => rfl) fun v w573381 => (if_pos (Subtype.ext w573381)).symm)
      (hk' i m _ c c (fun v w573381 => (if_pos (Subtype.ext w573381)).symm) fun _ _ => rfl)
  · simp only [← prod_coe_sort (s := u), Fintype.prod_sum, ← prod_mul_distrib]
    exact sum_congr rfl fun μ _ => prod_congr rfl fun i _ => congrArg (· * _)
      (if_congr (forall_congr' fun v => imp_congr_left (not_congr Subtype.ext_iff)) rfl rfl)

theorem w185491 [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (K' : (∀ v, X v) → (∀ v, X' v) → ℚ)
    (T : (∀ v, X' v) → ℚ) :
    w142603 K (w142603 K' T) = w142603 (fun a c => ∑ b, K a b * K' b c) T := by
  funext a
  simp only [w142603, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem Loc.w300280 [Fintype V'] {y' : V' → P} {y : V → P}
    {K : (∀ v, X' v) → (∀ v, X v) → ℚ} (h : Loc y' y K) (x₀ : ∀ v, X v) :
    ∃ (s : Finset P) (α : V' → s) (β : V → s) (L : s → (∀ v, X' v) → (∀ v, X v) → ℚ),
      Subtype.val ∘ α = y' ∧ Subtype.val ∘ β = y ∧ open Classical in
      ∀ T x, push α (w142603 K T) x =
        w488702 (X := fun _ => ∀ v, X' v) (Y := fun _ => ∀ v, X v) L (push β T) x := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.v266326 (univ.image y ∪ univ.image y')
  let α : V' → s := fun v => ⟨y' v, hs (by simp)⟩
  let β : V → s := fun v => ⟨y v, hs (by simp)⟩
  refine ⟨s, α, β, fun i a m => (if ∀ v, β v ≠ i → m v = x₀ v then 1 else 0) * k i a m,
    rfl, rfl, fun T x => ?_⟩
  have e := w590658 β x₀ fun μ => (∏ i : s, k i (x i) (μ i)) * push β T μ
  simp only [w488702, push, w142603, mul_assoc, prod_mul_distrib] at e ⊢
  refine (sum_congr rfl fun m _ => ?_).trans e.symm
  rw [hK s subset_rfl, ← prod_coe_sort (s := s)]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i _ =>
    hk i _ _ _ _ (fun v w573381 => congrFun (congrArg x (Subtype.ext w573381)) v)
      fun v w573381 => (if_pos (Subtype.ext w573381)).symm)
    (congrArg T (funext fun v => (if_pos rfl).symm))

theorem w003257 [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (F : v412880 P)
    {y' : V' → P} {y : V → P} {K : (∀ v, X' v) → (∀ v, X v) → ℚ} (h : Loc y' y K)
    (T : (∀ v, X v) → ℚ) :
    F.val (w156992 (w142603 K T) y') ≤ F.val (w156992 T y) := by
  classical
  by_cases hT : T = 0
  · rw [hT, w902425, F.zero]
    exact F.v479103 _
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := h.w300280 x₀
  rw [← hα, ← F.push' α, ← hβ, ← F.push' β]
  exact F.v163401 ⟨L, hL T⟩ _

end w357961.v174784.w918413
