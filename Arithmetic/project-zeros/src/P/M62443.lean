module

public import P.M27089
import P.M13762

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

set_option linter.unusedSectionVars false

section w819932
variable (F : v412880 P) (y : V → P)

theorem w967585 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (w156992 (w595371 T (w472680 (A := M) S)) y) =
      F.val (w156992 T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (w842208 _), F.w463904]

def w819932 : w315049 V where
  val T := F.val (w156992 T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.v881741 _
  w131021 _ := F.w665324 (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.v163401 h0
  w227655 hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.v812981 T y h h0
  w954380 h _ := F.w954380 h y
  unit := w967585 F y

@[simp] theorem w250731 (T : (∀ v, X v) → ℚ) : (w819932 F y).val T = F.val (w156992 T y) := rfl
@[simp] theorem w649887 : (w819932 F y).G = F.g y := rfl
@[simp] theorem w281212 (S : Finset V) : (w819932 F y).g S = F.g fun v : S => y v := rfl
end w819932

namespace w315049
variable (φ : w315049 V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem w259158 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : v804236 c T n τ ≠ 0) :
    φ.val (v804236 c T n τ) + w287727 β τ ≤ n * φ.w167355 T fun v a => β v (c v a) :=
  φ.w101873 (w821299.v804236 c β (w821299.v419109 _ _)) h

theorem w345339 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.w167355 T 0 = φ.val T := by
  refine le_antisymm (φ.w182352 h0 fun n τ hp => by simpa [w287727] using φ.w952450 hp) ?_
  simpa using φ.w616904 (n := 1) (w := 0) (wt := 0) (fun v a _ => a) (fun _ _ => True)
    (fun x _ => by simp [w857491]) (fun x h => absurd (fun _ => trivial) h) (fun _ _ => by simp) h0

theorem w857242 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt w895879 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, w895879 v (x v) + c) : φ.w167355 T wt ≤ φ.w167355 T w895879 + c :=
        by
  refine φ.w182352 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have ht := w906849 hz
  have hT : ∀ i, T (fun v => z v i) ≠ 0 := fun i =>
    prod_ne_zero_iff.1 (w680411 hz) i (mem_univ _)
  have e1 : w287727 wt τ = ∑ v, ∑ i, wt v (z v i) := w401327 wt ht
  have e2 : w287727 w895879 τ = ∑ v, ∑ i, w895879 v (z v i) := w401327 w895879 ht
  have := φ.w259158 (fun _ a => a) w895879 T n τ hp
  have key : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ i, w895879 v (z v i) + n * c :=
    calc _ = ∑ i, ∑ v, wt v (z v i) := sum_comm
      _ ≤ ∑ i : Fin n, (∑ v, w895879 v (z v i) + c) := sum_le_sum fun i _ => h _ (hT i)
      _ = _ := by rw [sum_add_distrib, sum_comm]; simp
  rw [mul_add]; linarith

private theorem w754321 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : w821299 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.w167355 S ws ≤
        φ.w167355 T wt := by
  refine φ.w182352 h0 fun n τ hp => ?_
  obtain ⟨A, e, hl, hw⟩ := h.w857491 n
  have h' : w821299 (w857491 n S) (fun z => ∑ v, ∑ i, ws v (z v i)) (w857491 n T) fun z => ∑ v, ∑ i, wt v (z v i)
      :=
    ⟨A, e, hl, fun x z hz hA => (sum_comm.trans_le (hw x z hz hA)).trans_eq sum_comm⟩
  exact φ.w101873 (w821299.v804236 (fun _ a => a) ws h') hp

theorem w017735 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = w488702 (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.w167355 S ws ≤ φ.w167355 T wt :=
  φ.w754321 (w821299.w809748 A h hw) h0

theorem w180106 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : w871735 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.w167355 S ws ≤ φ.w167355 T wt :=
  φ.w754321 ⟨A, e, h, hw⟩ h0

theorem w471691 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.w167355 S ws ≤ φ.w167355 T wt :=
  φ.w754321 ((w821299.v419109 T _).v663963 f (fun _ _ => True) (fun x _ => h x) (fun _ hx => absurd
      (fun _ => trivial) hx)
    fun x _ => sum_le_sum fun v _ => hw v (x v)) h0

theorem w162459 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.w167355 (w595371 S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.w167355 S ws + φ.w167355 T
        wt := by
  refine φ.w182352 (w085598 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := w906849 hz
  set τ := fun v => w361913 Prod.fst (z v)
  set τ' := fun v => w361913 Prod.snd (z v)
  have heq : ∀ x : ∀ v, Fin n → X v × Y v, (∀ v, w361913 (fun a => a) (x v) = σ v) →
      v804236 (fun _ a => a) (w595371 S T) n σ x =
        v804236 (fun _ a => a) S n τ (fun v i => (x v i).1) * v804236 (fun _ a => a) T n τ' (fun v i => (x
            v i).2) := by
    intro x hx
    have h1 : ∀ v, w361913 (fun a => a) (fun i => (x v i).1) = τ v := fun v =>
      w752577 Prod.fst ((hx v).trans (hσ v).symm)
    have h2 : ∀ v, w361913 (fun a => a) (fun i => (x v i).2) = τ' v := fun v =>
      w752577 Prod.snd ((hx v).trans (hσ v).symm)
    rw [w073928 _ _ hx, w073928 _ _ h1, w073928 _ _ h2]
    simp only [w857491, w595371, prod_mul_distrib]
  have hR : w356815 (v804236 (fun _ a => a) (w595371 S T) n σ)
      (w595371 (v804236 (fun _ a => a) S n τ) (v804236 (fun _ a => a) T n τ')) :=
    w235441 (fun v a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => w361913 (fun a => a) a =
        σ v)
      heq fun x hx => w202643 _ _ hx
  have hS' : v804236 (fun _ a => a) S n τ ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have hT' : v804236 (fun _ a => a) T n τ' ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have t1 : w287727 ws τ = ∑ v, ∑ i, ws v (z v i).1 := w401327 (c := fun _ a => a) (z := fun v i =>
      (z v i).1) ws
    fun v => rfl
  have t2 : w287727 wt τ' = ∑ v, ∑ i, wt v (z v i).2 := w401327 (c := fun _ a => a) (z := fun v i
      => (z v i).2) wt
    fun v => rfl
  have w731930 : w287727 (fun v a => ws v a.1 + wt v a.2) σ = w287727 ws τ + w287727 wt τ' := by
    rw [w401327 _ hσ, t1, t2]; simp [sum_add_distrib]
  rw [w731930, mul_add]
  linarith [φ.mono hR hp, φ.w227655 hS' hT', φ.w259158 (fun _ a => a) ws S n τ hS',
    φ.w259158 (fun _ a => a) wt T n τ' hT']

private theorem w040402 {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.w167355 (w127807 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.w167355 (T (u i)) wt := by
  induction n with
  | zero =>
    have e1 : (w127807 fun i : Fin 0 => T (u i)) = w857491 0 (0 : (∀ v, X v) → ℚ) := by funext z; simp
        [w127807, w857491]
    have e2 : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [e2, φ.w345339 (w388647 hu), e1, φ.w051694]; simp
  | succ n ih =>
    have h1 : φ.w167355 (w127807 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
        φ.w167355 (w595371 (T (u 0)) (w127807 fun i : Fin n => T (u i.succ))) (fun v a => wt v a.1 + ∑ i, wt v
            (a.2 i)) :=
      φ.w471691 (fun v a => (a 0, fun i => a i.succ)) (fun x => by simp only [w127807, w595371,
          Fin.prod_univ_succ])
        (w388647 hu) fun v a => (Fin.sum_univ_succ _).le
    have h2 := φ.w162459 (hu 0) (w388647 fun i : Fin n => hu i.succ) wt fun v a => ∑ i, wt v
        (a i)
    have h3 := ih (fun i : Fin n => u i.succ) fun i : Fin n => hu i.succ
    rw [Fin.sum_univ_succ]; linarith

theorem w373042 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.w167355 (w857491 n T) (fun v a => ∑ i, wt v (a i)) = n * φ.w167355 T wt := by
  refine le_antisymm ?_ ?_
  · rw [w591188]; exact (φ.w040402 (fun _ : Unit => T) wt (fun _ => ()) fun _ =>
      h0).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [this, φ.w345339 (w825182 h0 0), φ.w051694]; simp
  rw [← le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < n)]
  refine φ.w182352 h0 fun m τ hp => ?_
  have := φ.w616904 (n := m) (T := w857491 n T) (wt := fun v a => ∑ i, wt v (a i)) (w := n *
      w287727 wt τ)
    (R := w857491 n (v804236 (fun _ a => a) T m τ)) (fun v a j i => a i j) (fun v a => ∀ i, w361913 (fun x => x)
        (a i) = τ v)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (w825182 hp n)
  · rw [φ.pow n hp] at this
    rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast hn)]; linarith
  · simp only [w857491, w073928 _ _ (fun v => hx v _)]; exact prod_comm
  · push Not at hx; obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (w202643 _ _ fun h => hi (h v))
  · have e : ∀ i, w287727 wt τ = ∑ v, ∑ j, wt v (x v i j) := fun i =>
      w401327 (c := fun _ a => a) (z := fun v => x v i) wt fun v => hx v i
    refine le_of_eq ?_
    calc (n : ℝ) * w287727 wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem w076350 (ψ : w315049 V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, v804236 (fun _ a => a) T n τ ≠ 0 →
      φ.val (v804236 (fun _ a => a) T n τ) ≤ ψ.val (v804236 (fun _ a => a) T n τ)) :
    φ.w167355 T wt ≤ ψ.w167355 T wt :=
  φ.w182352 h0 fun n τ hp => by linarith [h n τ hp, ψ.w259158 (fun _ a => a) wt T n τ hp]

private theorem w461666 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      v804236 (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + w287727 wt τ ≤ ∑ i, φ.w167355 (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, w361913 (fun a => a) (z v) = τ v then w127807 (fun i => T (u i)) z else 0, ?_,
      fun u hu => ?_⟩
  · funext z
    by_cases hz : ∀ v, w361913 (fun a => a) (z v) = τ v
    · simp [w073928 _ _ hz, Finset.sum_apply, hz, w857491, w127807, Fintype.prod_sum]
    · simp only [w202643 _ _ hz, Finset.sum_apply, hz, ↓reduceIte, sum_const_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hz' : ∀ v, w361913 (fun a => a) (z v) = τ v := by by_contra h; exact hz (by simp only [h,
      ↓reduceIte, Pi.zero_apply])
  have hT : ∀ i, T (u i) ≠ 0 := fun i h => hz (by
    simp only [hz', implies_true, ↓reduceIte, w127807]; exact prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.w040402 T wt u hT)⟩
  simpa using φ.w616904 (n := 1) (T := w127807 fun i => T (u i)) (wt := fun v a => ∑ i, wt v
      (a i))
    (fun v a _ => a) (fun v a => w361913 (fun a => a) a = τ v) (fun x hx => by simp [w857491, hx])
    (fun x hx => by simp only [hx, ↓reduceIte]) (fun x hx => by rw [w401327 wt hx]; simp) hu

theorem w597613 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.w167355 (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.w167355 (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  refine φ.w182352 hs fun n τ hp => ?_
  obtain ⟨W, hW, hb⟩ := φ.w461666 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - w287727 wt τ) (fun u hu => by
    obtain ⟨hT, hle⟩ := hb u hu
    have : ∑ i, φ.w167355 (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ (hT i)
    simp at this; linarith) hp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  nlinarith

private theorem w465716 {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U
    → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K)
        := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u /
      G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨⟨u₀, w407711⟩, -, w547309⟩ := exists_ne_zero_of_sum_ne_zero hk
  have w660186 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w) (fun u hu => by
    have := h u hu; rw [hs u u₀ (u.2.trans w407711.symm)] at this; linarith) hk
  have hc : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := Nat.one_le_cast.2 (Fintype.card_pos_iff.2
      ⟨⟨u₀, w407711⟩⟩)
  have e1 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) :=
    calc _ = ∑ u ∈ univ.filter (cl · = k), Real.exp (s u / G) := by
          rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun u hu => by rw [hs u u₀ ((mem_filter.1 hu).2.trans w407711.symm)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have e2 := Real.log_le_log (by positivity) e1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at e2
  have w694113 := mul_le_mul_of_nonneg_left e2 h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at w694113
  have w033666 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hc)
  linarith

private theorem w016229 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ)
    {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.w167355 (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.w167355 (T m) wt / G)) := by
  classical
  refine w627714.w182352 (C := G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hb⟩ := φ.w461666 T wt n τ
  rw [hW] at hp ⊢
  have := φ.w465716 W (fun u m => (⟨w361913 (fun a => a) u m, w805823 _ _ _⟩ : Fin (n + 1))) hG h0
    (s := fun u => ∑ i, φ.w167355 (T (u i)) wt) (w := w287727 wt τ) (fun u u' he => ?_) (fun u hu => (hb
        u hu).2) hp
  · have e : ∑ u : Fin n → M, Real.exp ((∑ i, φ.w167355 (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.w167355 (T m) wt / G)) ^ n := by
      rw [Fintype.sum_pow]; simp [sum_div, Real.exp_sum]
    rw [e, Real.log_pow, Fintype.card_fun, Fintype.card_fin] at this
    push_cast at this
    rw [Real.log_pow] at this
    have := mul_le_mul_of_nonneg_right hG
      (mul_nonneg (Nat.cast_nonneg (Fintype.card M)) (Real.log_nonneg (le_add_of_nonneg_left
          n.cast_nonneg)))
    linarith
  · have hc : w361913 (fun a => a) u = w361913 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun
      he m)
    exact (w508539 (fun a => a) u fun m => φ.w167355 (T m) wt).trans
      (by rw [hc]; exact (w508539 (fun a => a) u' fun m => φ.w167355 (T m) wt).symm)

theorem w541328 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.w167355 (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.w167355 (T m) wt / G) := by
  classical
  have e : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m :=
    (sum_filter_ne_zero _).symm.trans (sum_subtype _ (p := fun m => T m ≠ 0) (fun _ => by simp) _)
  have := φ.w016229 (fun m : {m // T m ≠ 0} => T m) wt hG h0 (e ▸ hs)
  rw [← e] at this
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hpos : 0 < ∑ m : {m // T m ≠ 0}, Real.exp (φ.w167355 (T m) wt / G) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩
  calc _ ≤ ∑ m : {m // T m ≠ 0}, Real.exp (φ.w167355 (T m) wt / G) := by
        rw [← Real.le_log_iff_exp_le hpos, div_le_iff₀' h0]; exact this
    _ = _ := by convert (sum_subtype (univ.filter fun m => T m ≠ 0) (p := fun m => T m ≠ 0) (fun _
        => by simp) _).symm; rfl

theorem v305056 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, v804236 c T n τ ≠ 0 ∧ n * (φ.w167355 T fun v a => β v (c v a)) ≤ φ.val (v804236 c T n τ) + w287727 β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), v804236 c T n (fun v l => τ v l) ≠ 0 := by
    rw [w538721]; exact w825182 h0 n
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) =>
    v804236 c T n (fun v l => τ v l) ≠ 0) (fun τ => φ.val (v804236 c T n (fun v l => τ v l)) + w287727 β
        (fun v l => τ v l))
    (by obtain ⟨τ, -, h⟩ := exists_ne_zero_of_sum_ne_zero hs; exact ⟨τ, by simpa⟩)
  refine ⟨fun v l => τ v l, (mem_filter.1 hτ).2, ?_⟩
  have hB := φ.w597613 (s := φ.val (v804236 c T n fun v l => τ v l) + w287727 β fun v l => τ v l) _
    (fun v a => ∑ i, β v (c v (a i))) (fun τ' hτ' => ?_) hs
  · rw [w538721, w277941, φ.w373042 h0 (fun v a => β v (c v a))] at hB
    linarith
  refine (φ.w857242 hτ' (w895879 := 0) (c := w287727 β fun v l => τ' v l) fun x hx => ?_).trans
      ?_
  · simp [w401327 β (w906849 hx)]
  · rw [φ.w345339 hτ']; exact hmax τ' (mem_filter.2 ⟨mem_univ _, hτ'⟩)

end w315049
end w357961.v174784
