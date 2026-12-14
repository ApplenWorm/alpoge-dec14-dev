module

public import P.M27089
import P.M13762

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section w819932
variable (F : v412880 P) (y : V → P)

theorem w967585 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (w156992 (w595371 T (w472680 (A := M) S)) y) =
      F.val (w156992 T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (w842208 S), F.w463904]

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

theorem w259158 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : v804236 c T n τ ≠ 0) :
    φ.val (v804236 c T n τ) + w287727 β τ ≤ n * φ.w167355 T fun v a => β v (c v a) :=
  φ.w101873 ((w821299.v419109 _ _).v804236 c β) h

theorem w345339 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.w167355 T 0 = φ.val T := by
  refine le_antisymm (φ.w182352 h0 fun n τ h => by simpa [w287727] using φ.w952450 h) ?_
  simpa using φ.w616904 (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [w857491]) (by simp) (by simp) h0

theorem w857242 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt w895879 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, w895879 v (x v) + c) : φ.w167355 T wt ≤ φ.w167355 T w895879 + c := by
  refine φ.w182352 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : w287727 wt τ ≤ w287727 w895879 τ + n * c := by
    rw [w401327 wt (w906849 hz), w401327 w895879 (w906849 hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => w895879 v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (w680411 hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.w259158 (fun _ a => a) w895879 T n τ hp]

private theorem w754321 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : w821299 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.w167355 S ws ≤ φ.w167355 T wt := by
  refine φ.w182352 h0 fun n τ hp => φ.w101873 (w821299.v804236 (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.w857491 n

theorem w017735 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = w488702 (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.w167355 S ws ≤ φ.w167355 T wt :=
  φ.w754321 (.w809748 A h hw) h0

theorem w180106 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : w871735 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.w167355 S ws ≤ φ.w167355 T wt :=
  φ.w754321 ⟨A, e, h, hw⟩ h0

theorem w471691 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.w167355 S ws ≤ φ.w167355 T wt :=
  φ.w754321 ((w821299.v419109 _ _).v663963 f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem w162459 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.w167355 (w595371 S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.w167355 S ws + φ.w167355 T wt := by
  refine φ.w182352 (w085598 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := w906849 hz
  set τ : ∀ v, X v → ℕ := fun v => w361913 Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => w361913 Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, w361913 (fun a => a) (x v) = σ v) :
      v804236 (fun _ a => a) (w595371 S T) n σ x =
        v804236 (fun _ a => a) S n τ (fun v i => (x v i).1) * v804236 (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [w073928 _ _ hx, w073928, w073928]
    · exact prod_mul_distrib
    · exact fun v => w752577 Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => w752577 Prod.fst ((hx v).trans (hσ v).symm)
  have w713276 := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : v804236 (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, w713276.1⟩
  have h2 : v804236 (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, w713276.2⟩
  have hres : w356815 (v804236 (fun _ a => a) (w595371 S T) n σ)
      (w595371 (v804236 (fun _ a => a) S n τ) (v804236 (fun _ a => a) T n τ')) :=
    w235441 (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => w361913 (fun a => a) a = σ v) hsplit
      fun _ => w202643 _ _
  have w573381 := (φ.mono hres hp).trans (φ.w227655 h1 h2)
  have hw : w287727 (fun v a => ws v a.1 + wt v a.2) σ = w287727 ws τ + w287727 wt τ' := by
    rw [w401327 _ hσ, w401327 ws (w906849 w713276.1), w401327 wt (w906849 w713276.2)]
    simp only [sum_add_distrib]
  linarith [φ.w259158 (fun _ a => a) ws S n τ h1, φ.w259158 (fun _ a => a) wt T n τ' h2]

theorem w373042 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.w167355 (w857491 n T) (fun v a => ∑ i, wt v (a i)) = n * φ.w167355 T wt := by
  refine le_antisymm (φ.w182352 (w825182 h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.w101873 (w821299.v804236 (fun _ a => a) _ ?_) hp
    exact (w821299.v419109 _ _).v663963 (fun v => v431274 (X v) m n) (fun _ _ => True) (fun z _ => (w444307 T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (v274935 (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.w345339 (w825182 h0 0)
      rw [φ.w051694] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.w182352 h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.w616904 (fun _ a j i => a i j) (fun v a => ∀ i, w361913 (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (w825182 hp n)
    · exact (prod_congr rfl fun i _ => w073928 _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (w202643 _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * w287727 wt τ = ∑ _i : Fin n, w287727 wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => w401327 wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem w076350 (ψ : w315049 V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, v804236 (fun _ a => a) T n τ ≠ 0 →
      φ.val (v804236 (fun _ a => a) T n τ) ≤ ψ.val (v804236 (fun _ a => a) T n τ)) :
    φ.w167355 T wt ≤ ψ.w167355 T wt :=
  φ.w182352 h0 fun n τ hp => by linarith [h n τ hp, ψ.w259158 (fun _ a => a) wt T n τ hp]

private theorem w040402 {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.w167355 (w127807 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.w167355 (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (w127807 fun i => T (u i)) ≠ 0 := w388647 hu
    have h1 : (w127807 fun i => T (u i)) = w857491 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [w127807, w857491]
    have h2 := φ.w345339 h0
    rw [h1, φ.w051694] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.w162459 (hu 0) (w388647 ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.w471691 (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (w388647 hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem w461666 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      v804236 (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + w287727 wt τ ≤ ∑ i, φ.w167355 (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, w361913 (fun a => a) (z v) = τ v then w127807 (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [w073928 _ _ hz, w857491, w127807, Finset.sum_apply, Fintype.prod_sum]
    · simp [w202643 _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [w127807, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.w040402 T wt u hT)⟩
    rw [← one_mul (φ.w167355 _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.w616904 (fun _ a _ => a) (fun v a => w361913 (fun a => a) a = τ v)
      (fun x hx => by simp [w857491, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [w401327 wt hx]) hu

theorem w597613 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.w167355 (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.w167355 (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.w182352 hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.w461666 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - w287727 wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.w167355 (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem w465716 {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem w016229 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.w167355 (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.w167355 (T m) wt / G)) := by
  classical
  refine w627714.w182352 (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.w461666 T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.w465716 W (K := M → Fin (n + 1)) (fun u m => ⟨w361913 (fun a => a) u m, w805823 ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.w167355 (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.w167355 (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : w361913 (fun a => a) u = w361913 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [w508539 (fun a => a) u fun m => φ.w167355 (T m) wt,
      w508539 (fun a => a) u' fun m => φ.w167355 (T m) wt, hc]

theorem w541328 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.w167355 (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.w167355 (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.w016229 (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.w167355 (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem v305056 (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, v804236 c T n τ ≠ 0 ∧ n * (φ.w167355 T fun v a => β v (c v a)) ≤ φ.val (v804236 c T n τ) + w287727 β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), v804236 c T n (fun v l => τ v l) ≠ 0 := w538721 c T n ▸ w825182 h0 n
  obtain ⟨τ₀, -, w242663⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => v804236 c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (v804236 c T n fun v l => τ v l) + w287727 β fun v l => τ v l) ⟨τ₀, by simpa using w242663⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.w373042 h0, ← w277941, ← w538721 c T n]
  refine φ.w597613 _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.w345339 hσ]
  exact φ.w857242 hσ fun z hz => by simp [w401327 β (w906849 hz)]

end w315049
end w357961.v174784
