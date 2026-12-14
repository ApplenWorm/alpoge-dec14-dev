import P.M35072
import P.M83859

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w581521.LT.A
open w692049 (w555103)
open v011509 (v157470 w150603 w112899)
variable {n N l l₀ : ℕ}

section
variable {L : w148367 n} {π : w427199 n ℂ} {x : w295602 n ℂ}
def w688233 (L : w148367 n) (π : w427199 n ℂ) : Prop := ∀ y, Commute π (ad L ℂ y)
def w415322 (L : w148367 n) (W : Submodule ℂ (w295602 n ℂ)) : Prop := ∀ x, ∀ y ∈ W, B L x y ∈ W
theorem w688233.r (h : w688233 L π) (x y) : π *ᵥ B L x y = B L x (π *ᵥ y) := by rw [w532108, w532108, mulVec_mulVec, mulVec_mulVec, (h x).eq]
theorem w688233.w384715 (h : w688233 L π) (x y) : π *ᵥ B L x y = B L (π *ᵥ x) y := by rw [v365672 x, mulVec_neg, h.r, ← v365672]
variable (k : (w825663 L ℂ).det ≠ 0)
include k
theorem w015397 (h : ∀ z, z ⬝ᵥ w825663 L ℂ *ᵥ x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero k (funext fun i => (single_one_dotProduct i _).symm.trans (h _))
theorem w658416 (h : ∀ z y, B L x (B L z (B L x y)) = 0) : x = 0 := w015397 k fun z => (w891079 _ _).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun y => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact (congrArg (B L z) (h z y)).trans (map_zero _)⟩).eq_zero
theorem w688233.v665726 (h : w688233 L π) (e : π * π = 0) : π = 0 := ext_iff_mulVec.2 fun x => (w658416 k fun z y => by
  rw [← h.w384715 x y, ← h.r, ← h.r, ← h.w384715, mulVec_mulVec, e, zero_mulVec]).trans (zero_mulVec x).symm
theorem w314679 {W : Submodule ℂ (w295602 n ℂ)} (w : w415322 L W) : ∃ π, w688233 L π ∧ (∀ x, π *ᵥ x ∈ W) ∧ (∀ y ∈ W, π *ᵥ y = y) ∧
    ∀ y, (∀ z ∈ W, B L y z = 0) → π *ᵥ y = 0 := by
  have o : ∀ {y}, y ∈ (toBilin' (w825663 L ℂ)).orthogonal W ↔ ∀ z ∈ W, z ⬝ᵥ w825663 L ℂ *ᵥ y = 0 := by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply', implies_true]
  have w538570 : w415322 L ((toBilin' (w825663 L ℂ)).orthogonal W) := fun x y m => o.2 fun z u => by
    rw [w532108, ← neg_eq_zero, ← w519622]; exact o.1 m _ (w x z u)
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (w825663 L ℂ)) (W := W) fun a b e => by
    rwa [toBilin'_apply', w198395, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun x a b => w658416 k fun z y => w015397 k fun v => by
      rw [v365672 x, mulVec_neg, dotProduct_neg, w532108, ← w519622, ← w532108, v365672 _ v]
      exact o.1 b _ (neg_mem (w _ _ (w _ _ (v365672 x y ▸ neg_mem (w y x a))))))
  have p : ∀ x, LinearMap.toMatrix' (W.projection _ c) *ᵥ x = W.projection _ c x := fun x => LinearMap.toMatrix'_mulVec _ _
  have p1 : ∀ y ∈ W, W.projection _ c y = y := fun y m => Submodule.projection_apply_left c ⟨y, m⟩
  have p2 : ∀ y ∈ (toBilin' (w825663 L ℂ)).orthogonal W, W.projection _ c y = 0 := fun y m => Submodule.projection_apply_right c ⟨y, m⟩
  have d : w688233 L (LinearMap.toMatrix' (W.projection _ c)) := fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl c y
    rw [← mulVec_mulVec, ← mulVec_mulVec, p, p, ← w532108, ← w532108, map_add, map_add, map_add, p1 _ u.2, p2 _ v.2, p1 _ (w _ _ u.2),
      p2 _ (w538570 _ _ v.2), add_zero, add_zero]
  refine ⟨_, d, fun x => p x ▸ Submodule.projection_apply_mem c x, fun y m => (p y).trans (p1 y m), fun y e => w658416 k fun z v => ?_⟩
  rw [← d.w384715, d.r, e _ (p _ ▸ Submodule.projection_apply_mem c _)]
end

variable {H : w555103 N l} {H₀ : w555103 n l₀} {x x' : w295602 N ℂ} {i i' : Fin N} {j j' : Fin n}
abbrev w779527 (i : Fin N) : w295602 N ℂ := Pi.single i 1
abbrev w757551 (H : w555103 N l) := w617979 H ℂ {0}
def v599770 (H : w555103 N l) (i : Fin N) : w295602 N ℂ →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i i).comp (w447472 H.L ℂ)
def v405338 (H : w555103 N l) (ν : Fin l → ℤ) (h : w295602 N ℂ) : Prop := h ∈ w757551 H ∧ ∀ i, v599770 H i h = (H.wt i ⬝ᵥ ν : ℤ)
theorem w951696 : v599770 H i x = ad H.L ℂ x i i := rfl
theorem w243598 : w779527 i ≠ 0 := fun e => by simpa using congrFun e i
theorem w654254 (h : x ∈ w757551 H) : ad H.L ℂ x = diagonal (v599770 H · x) := Matrix.ext fun a b => by
  by_cases e : a = b
  · rw [e, diagonal_apply_eq, w951696]
  · rw [diagonal_apply_ne _ e, w880445 h, diagonal_apply_ne _ e]
theorem w002704 (h : x ∈ w757551 H) (v i) : B H.L x v i = v599770 H i x * v i := by rw [w532108, w654254 h, mulVec_diagonal]
theorem w440546 (h : x ∈ w757551 H) (i) : B H.L x (w779527 i) = v599770 H i x • w779527 i := by rw [w532108, w654254 h, v011509.w665387]
theorem w886156 {R : Type} [CommRing R] (u : Fin l₀ → Rˣ) (V : Matrix (Fin l) (Fin l₀) ℤ) (w) : v157470 (fun k => v157470 u (V k)) w = v157470 u (w ᵥ* V) := by
  simp only [v157470, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun k _ => v011509.w232163 (fun a => V a k) w (u k))
section
variable (σ : Std H)
include σ
theorem w507285 : w753623 H ℂ ∧ w112899 H ℂ := let ⟨c, _, h⟩ := σ.w858857; h c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
theorem w451517 : (w825663 H.L ℂ).det ≠ 0 := (w507285 σ).1.w825663.ne_zero
theorem w327260 (h : x ∈ w757551 H) : ∃ t : Fin l → ℂ, ∀ i, v599770 H i x = ∑ k, H.wt i k * t k :=
  (σ.w605435 h).imp fun t e i => by rw [w951696, e, v201174, diagonal_apply_eq]; rfl
theorem w917792 (h : x ∈ w757551 H) (e : H.wt i = 0) : v599770 H i x = 0 := by obtain ⟨t, u⟩ := w327260 σ h; simp [u, e]
theorem w119687 (h : x ∈ w757551 H) (e : H.wt i = H.wt i') : v599770 H i x = v599770 H i' x := by obtain ⟨t, u⟩ := w327260 σ h; simp [u, e]
theorem w721448 (h : x ∈ w757551 H) (e : H.wt i + H.wt i' = 0) : v599770 H i' x = -v599770 H i x := by
  obtain ⟨t, u⟩ := w327260 σ h; simp [u, eq_neg_of_add_eq_zero_right e]
theorem v819051 (ν) : ∃ h, v405338 H ν h := by
  obtain ⟨y, e⟩ := (w507285 σ).1.v668078 (w390409 (fun k => (ν k : ℂ)))
  exact ⟨y, fun _ => (w507285 σ).1.v928440 (e ▸ w512823 _), fun i => by simp [w951696, ← e, v201174, dotProduct]⟩
theorem v675756 : ∃ h ∈ w757551 H, (∀ a, H.wt a ≠ 0 → v599770 H a h ≠ 0) ∧ ∀ a b, v599770 H a h = v599770 H b h → H.wt a = H.wt b := by
  obtain ⟨h, d, e, m, a, b⟩ := (w507285 σ).1.v675756
  have : ∀ a, v599770 H a h = d a := fun a => by rw [w951696, e, diagonal_apply_eq]
  exact ⟨h, m, fun i u => this i ▸ (a i u).ne_zero, fun i j u => by_contra fun f => (b i j f).ne_zero (by rw [← this, ← this, u, sub_self])⟩
theorem w640391 (h : x ∈ w757551 H) (e : ∀ i k, H.wt i = Pi.single k 1 → v599770 H i x = 0) : x = 0 := by
  obtain ⟨t, u⟩ := w327260 σ h
  have : ∀ k, t k = 0 := fun k => by obtain ⟨i, f⟩ := σ.base.1 k; simpa [u, f, Pi.single_apply] using e i k f
  exact (w507285 σ).1.inj (by simp [w654254 h, u, this])
theorem w071410 (h : x ∈ w757551 H) (h' : x' ∈ w757551 H) : B H.L x x' = 0 := funext fun i => (w002704 h _ _).trans
  ((em (H.wt i = 0)).elim (fun e => mul_eq_zero_of_left (w917792 σ h e) _) fun e => mul_eq_zero_of_right _ (h' i e))
theorem w606223 (e : ∀ h ∈ w757551 H, B H.L h x = 0) : x ∈ w757551 H := fun i f => by
  obtain ⟨h, m, a, -⟩ := v675756 σ
  exact (mul_eq_zero.1 ((w002704 m _ _).symm.trans (congrFun (e h m) i))).resolve_left (a i f)
theorem w925706 (h : x ∈ w757551 H) (e : ∀ i, ∃ z : ℤ, v599770 H i x = z) : ∃ ν, ∀ i, v599770 H i x = (H.wt i ⬝ᵥ ν : ℤ) := by
  obtain ⟨t, u⟩ := w327260 σ h
  choose s f using σ.base.1
  choose z g using e
  have : ∀ k, t k = z (s k) := fun k => by simpa [u, f, Pi.single_apply] using g (s k)
  exact ⟨z ∘ s, fun i => by simp [u, this, dotProduct]⟩
theorem w719078 {ν ν'} (e : ∀ i, H.wt i ⬝ᵥ ν = H.wt i ⬝ᵥ ν') : ν = ν' := funext fun k => by
  obtain ⟨i, f⟩ := σ.base.1 k; simpa [f] using e i
theorem w273013 {W : Submodule ℂ (w295602 N ℂ)} (w : ∀ h ∈ w757551 H, ∀ y ∈ W, B H.L h y ∈ W) (m : x ∈ W) (e : x i ≠ 0) (r : H.wt i ≠ 0) :
    w779527 i ∈ W := by
  obtain ⟨h, c, -, a⟩ := v675756 σ
  have k : ∀ s : Finset (Fin N), (fun a => (∏ b ∈ s, (v599770 H a h - v599770 H b h)) * x a) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using m
    | insert b s u ih =>
      convert sub_mem (w h c _ ih) (W.smul_mem (v599770 H b h) ih) using 1
      exact funext fun a => by simp only [Finset.prod_insert u, Pi.sub_apply, w002704 c, Pi.smul_apply, smul_eq_mul]; ring
  refine (W.smul_mem_iff (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b u => sub_ne_zero.2 fun f =>
    (Finset.mem_erase.1 u).1 (H.one _ _ (a i b f) r).symm : ∏ b ∈ Finset.univ.erase i, (v599770 H i h - v599770 H b h) ≠ 0) e)).1 ?_
  convert k (Finset.univ.erase i) using 1
  refine funext fun b => (em (b = i)).elim (fun f => by simp [f]) fun f => ?_
  rw [Finset.prod_eq_zero (f := fun c => v599770 H b h - v599770 H c h) (i := b) (by simpa using f) (sub_self _)]; simp [f]
variable {π : w427199 N ℂ}
theorem w688233.v852754 (h : w688233 H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ w779527 i = 0) : π = 0 := Matrix.ext fun a b => by
  have : π *ᵥ w779527 b = 0 := (em (H.wt b = 0)).elim (fun f => by
    have c : π *ᵥ w779527 b ∈ w757551 H := w606223 σ fun y m => by rw [← h.r, w071410 σ m (w127874 (S := {0}) f), mulVec_zero]
    refine w640391 σ c fun i k g => (smul_eq_zero.1 ?_).resolve_right (w243598 (i := i))
    rw [← w440546 c, ← h.w384715, h.r, e i (g ▸ fun z => by simpa using congrFun z k), map_zero]) (e b)
  simpa using congrFun this a
theorem w688233.v345744 (h : w688233 H.L π) (e : H.wt i ≠ 0) : π *ᵥ w779527 i = π i i • w779527 i := v011509.v345744 fun a f => by_contra fun g => by
  obtain ⟨y, m, -, u⟩ := v675756 σ
  have := congrFun₂ (h y).eq a i
  rw [w654254 m, mul_diagonal, diagonal_mul, mul_comm] at this
  exact f (H.one _ _ (u _ _ (mul_right_cancel₀ g this)) e).symm
theorem w558299 {m ν} (c : w129986 H i i' m ν) (a : v405338 H ν x) : B H.L (w779527 i) (w779527 i') = ((m : ℂ) / 2) • x :=
  sub_eq_zero.1 ((w507285 σ).1.inj (Matrix.ext fun b d => by
    have := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ c.w059037 b d)
    rw [w550753, w532108, w343292, w758509, w654254 a.1, w689330, w689330]
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, diagonal_apply, smul_eq_mul, map_apply, a.2, Matrix.zero_apply] at this ⊢
    push_cast at this
    linear_combination this / 2))
theorem w358043 {d : Fin N → ℂ} (h : w954675 H.L (diagonal d)) (e : ∀ i, d i ≠ 0) : ∃ u, diagonal d = w150603 H u :=
  (v011509.w468405.1 ((w507285 σ).2.tor (A := ⊤) h (g' := diagonal fun i => (d i)⁻¹) (by simp [e]) (w310763 (S := {0}) rfl d) fun _ => trivial)).imp fun _ a => a.2
end

variable (H H₀) in
structure w125289 (Q : Matrix (Fin N) (Fin n) ℂ) : Prop where
  σ : Std H
  σ₀ : Std H₀
  hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q
  w020667 : Function.Surjective Q.mulVec
  w133764 : ∀ x ∈ w757551 H₀, Q *ᵥ x ∈ w757551 H
variable (H H₀) in
def w847231 (Q : Matrix (Fin N) (Fin n) ℂ) (V : Matrix (Fin l) (Fin l₀) ℤ) : Prop := ∀ i j, Q i j ≠ 0 → H₀.wt j = H.wt i ᵥ* V
variable {Q Q' : Matrix (Fin N) (Fin n) ℂ} {V : Matrix (Fin l) (Fin l₀) ℤ} {y : w295602 n ℂ}
theorem w847231.v580090 (w : w847231 H H₀ Q V) (e : Q i j ≠ 0) (ν) : H₀.wt j ⬝ᵥ ν = H.wt i ⬝ᵥ V *ᵥ ν := by rw [w i j e, dotProduct_mulVec]
theorem w748279 {d : Fin N → ℂ} {d₀ : Fin n → ℂ} : Q * diagonal d₀ = diagonal d * Q ↔ ∀ i j, Q i j ≠ 0 → d₀ j = d i :=
  ⟨fun h i j e => mul_left_cancel₀ e (by simpa [mul_comm] using congrFun₂ h i j), fun h => Matrix.ext fun i j => by
    by_cases e : Q i j = 0
    · simp [e]
    · simp [h i j e, mul_comm]⟩
theorem w957621 (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (w020667 : Function.Surjective Q.mulVec) (m : y ∈ w757551 H₀) (σ₀ : Std H₀)
    (r : ∀ a, H₀.wt a ≠ 0 → v599770 H₀ a y ≠ 0) {d} (e : ad H.L ℂ (Q *ᵥ y) = diagonal d) (z : ∀ i, H.wt i = 0 → d i = 0) (h : x ∈ w757551 H) :
    ∃ y ∈ w757551 H₀, Q *ᵥ y = x := by
  have k := (w748279 (Q := Q) (d₀ := (v599770 H₀ · y)) (d := d)).1 (by rw [← e, ← w654254 m, hm])
  obtain ⟨v, rfl⟩ := w020667 x
  refine ⟨fun j => if H₀.wt j = 0 then v j else 0, fun j f => if_neg f, funext fun i => ?_⟩
  by_cases f : d i = 0
  · simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_pos (by_contra fun u => r j u ((k i j g).trans f))]
  · rw [h i (mt (z i) f)]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_neg fun u => f ((k i j g).symm.trans (w917792 σ₀ m u)), mul_zero]
theorem w001372 (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (w020667 : Function.Surjective Q.mulVec) {g : w427199 N ℂ} (a : Lie.v298013 H.L g) :
    (∀ x, g * Q * ad H₀.L ℂ x = ad H.L ℂ ((g * Q) *ᵥ x) * (g * Q)) ∧ Function.Surjective (g * Q).mulVec :=
  ⟨fun x => by rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, a.2, mulVec_mulVec, Matrix.mul_assoc], fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := w020667 w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩⟩
theorem w847231.w150603 (w : w847231 H H₀ Q V) (u : Fin l₀ → ℂˣ) : Q * w150603 H₀ u = w150603 H (fun k => v157470 u (V k)) * Q :=
  w748279.2 fun i j e => by rw [w886156, w i j e]
namespace w125289
variable (q : w125289 H H₀ Q)
include q
theorem w059037 (x y) : Q *ᵥ B H₀.L x y = B H.L (Q *ᵥ x) (Q *ᵥ y) := by rw [w532108, w532108, mulVec_mulVec, q.hm, ← mulVec_mulVec]
theorem w536605 (m : y ∈ w757551 H₀) (e : Q i j ≠ 0) : v599770 H₀ j y = v599770 H i (Q *ᵥ y) :=
  (w748279 (d₀ := (v599770 H₀ · y)) (d := (v599770 H · (Q *ᵥ y)))).1 (by rw [← w654254 m, ← w654254 (q.w133764 y m), q.hm]) i j e
theorem w351313 (h : x ∈ w757551 H) : ∃ y ∈ w757551 H₀, Q *ᵥ y = x :=
  let ⟨y, m, r, _⟩ := v675756 q.σ₀
  w957621 q.hm q.w020667 m q.σ₀ r (w654254 (q.w133764 y m)) (fun _ => w917792 q.σ (q.w133764 y m)) h
theorem row (i) : ∃ j, Q i j ≠ 0 := by
  obtain ⟨v, e⟩ := q.w020667 (w779527 i)
  by_contra! f
  simpa [mulVec, dotProduct, f] using congrFun e i
theorem w303202 (e : Q i j ≠ 0) (e' : Q i' j' ≠ 0) (f : H₀.wt j = H₀.wt j') : H.wt i = H.wt i' := by
  obtain ⟨x, m, -, r⟩ := v675756 q.σ
  obtain ⟨y, u, rfl⟩ := q.w351313 m
  exact r _ _ (by rw [← q.w536605 u e, ← q.w536605 u e', w119687 q.σ₀ u f])
theorem w369883 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : H₀.wt j ≠ 0 := fun g => e (by simpa using q.w133764 _ (w127874 (S := {0}) g) i f)
theorem w846750 {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1) (g : ∀ k, Q (s k) (t k) ≠ 0) :
    w847231 H H₀ Q (of fun k => H₀.wt (t k)) := fun i j e => funext fun a => Int.cast_injective (α := ℂ) (by
  obtain ⟨y, m, u⟩ := v819051 q.σ₀ (Pi.single a 1)
  obtain ⟨c, v⟩ := w327260 q.σ (q.w133764 y m)
  have : ∀ k, c k = H₀.wt (t k) a := fun k => by simpa [u, v, f, Pi.single_apply, eq_comm] using q.w536605 m (g k)
  simpa [u, v, this, vecMul, dotProduct, Pi.single_apply] using q.w536605 m e)
theorem w454046 : ∃ V, w847231 H H₀ Q V := by
  choose s f using q.σ.base.1
  choose t g using q.row
  exact ⟨_, q.w846750 f fun k => g (s k)⟩
theorem w312908 (e : Q i j ≠ 0) (f : H₀.wt j ≠ 0) : H.wt i ≠ 0 := fun g => let ⟨_, w⟩ := q.w454046; f (by rw [w i j e, g, zero_vecMul])
theorem v345744 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : Q *ᵥ w779527 j = Q i j • w779527 i := funext fun a => by
  by_cases g : a = i
  · simp [g]
  · simpa [g] using not_not.1 fun u : Q a j ≠ 0 => g (H.one _ _ (q.w303202 e u rfl) f).symm
theorem w224517 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) (a : H.wt i + H.wt i' = 0) (b : H₀.wt j + H₀.wt j' = 0) : Q i' j' ≠ 0 := by
  obtain ⟨V, w⟩ := q.w454046
  obtain ⟨c, u⟩ := q.row i'
  rwa [H₀.one j' c (by rw [w _ _ u, eq_neg_of_add_eq_zero_right a, eq_neg_of_add_eq_zero_right b, w _ _ e, neg_vecMul])
    (v011509.w885192 b (q.w369883 e f))]
theorem w008801 {Ψ g} (h : g ∈ U H₀ (⊤ : Subring ℂ) Ψ) : ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q := by
  refine v011509.w378753 (P := fun g => ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q) ⟨1, one_mem _, by simp⟩ (fun j a _ c _ => ?_)
    (fun g g' ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨_, mul_mem b e, by rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, f, Matrix.mul_assoc]⟩) h
  by_cases! e : ∀ i, Q i j = 0
  · have : Q * ad H₀.L ℂ (w779527 j) = 0 := by rw [q.hm, show Q *ᵥ w779527 j = 0 from funext fun i => by simp [e], w611040, Matrix.zero_mul]
    exact ⟨1, one_mem _, by simp [w476069.x, Matrix.mul_add, sq, ← Matrix.mul_assoc, this]⟩
  obtain ⟨i, e⟩ := e
  have := q.hm (w779527 j)
  rw [q.v345744 e (q.w312908 e a), w758509, Matrix.smul_mul] at this
  refine ⟨_, w808477 (q.w312908 e a) (AddSubgroup.mem_top _) (a := Q i j * c) (Subring.mem_top _), ?_⟩
  simp only [w476069.x, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, ← Matrix.mul_assoc, this, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc _ Q, this, Matrix.mul_smul, ← Matrix.mul_assoc]
  module
theorem v762676 : ∃ S : Matrix (Fin n) (Fin N) ℂ, Q * S = 1 ∧ w688233 H₀.L (S * Q) := by
  obtain ⟨π, a, b, c, -⟩ := w314679 (w451517 q.σ₀) (W := LinearMap.ker Q.mulVecLin) fun x y m => show Q *ᵥ _ = 0 by
    rw [q.w059037, show Q *ᵥ y = 0 from m, map_zero]
  obtain ⟨S, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 q.w020667
  have z : Q * π = 0 := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact b x
  have z' : π * (1 - S * Q) = 1 - S * Q := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec]
    exact c _ (show Q *ᵥ _ = 0 by rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp)
  refine ⟨(1 - π) * S, by rw [← Matrix.mul_assoc, Matrix.mul_sub, z, sub_zero, Matrix.mul_one, e], ?_⟩
  rw [show (1 - π) * S * Q = 1 - π by rw [Matrix.mul_assoc]; linear_combination (norm := noncomm_ring) z']
  exact fun y => (Commute.one_left _).sub_left (a y)
theorem lift (w : w847231 H H₀ Q V) (ν) : ∃ w366876, V *ᵥ w366876 = ν ∧ (∀ j, Q *ᵥ w779527 j = 0 → H₀.wt j ⬝ᵥ w366876 = 0) ∧
    ∃ y, v405338 H₀ w366876 y ∧ ∀ z, Q *ᵥ z = 0 → B H₀.L y z = 0 := by
  obtain ⟨S, e, c⟩ := q.v762676
  obtain ⟨h, m, u⟩ := v819051 q.σ ν
  obtain ⟨y, m', rfl⟩ := q.w351313 m
  have w066881 : (S * Q) *ᵥ y ∈ w757551 H₀ := w606223 q.σ₀ fun z a => by rw [← c.r, w071410 q.σ₀ a m', mulVec_zero]
  have z : ∀ z, Q *ᵥ z = 0 → B H₀.L ((S * Q) *ᵥ y) z = 0 := fun z a => by rw [← c.w384715, c.r, ← mulVec_mulVec, a, mulVec_zero, map_zero]
  have w617143 : ∀ j, Q *ᵥ w779527 j = 0 → v599770 H₀ j ((S * Q) *ᵥ y) = 0 := fun j a =>
    (smul_eq_zero.1 ((w440546 w066881 j).symm.trans (z _ a))).resolve_right w243598
  have w020316 : ∀ i j, Q i j ≠ 0 → v599770 H₀ j ((S * Q) *ᵥ y) = (H.wt i ⬝ᵥ ν : ℤ) := fun i j a => by
    rw [q.w536605 w066881 a, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, u]
  obtain ⟨w366876, f⟩ := w925706 q.σ₀ w066881 fun j => (em (∃ i, Q i j ≠ 0)).elim (fun ⟨i, a⟩ => ⟨_, w020316 i j a⟩) fun a =>
    ⟨0, (w617143 j (funext fun i => by simpa using not_exists.1 a i)).trans Int.cast_zero.symm⟩
  refine ⟨w366876, w719078 q.σ fun i => ?_, fun j a => Int.cast_eq_zero.1 ((f j).symm.trans (w617143 j a)), _, ⟨w066881, f⟩, z⟩
  obtain ⟨j, a⟩ := q.row i
  exact (w.v580090 a _).symm.trans (Int.cast_injective ((f j).symm.trans (w020316 i j a)))
theorem v584265 (q' : w125289 H H₀ Q') {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1)
    (g : ∀ k, Q (s k) (t k) = 1) (g' : ∀ k, Q' (s k) (t k) = 1) : Q = Q' := by
  have w := q.w846750 f fun k => g k ▸ one_ne_zero
  have w' := q'.w846750 f fun k => g' k ▸ one_ne_zero
  have c : ∀ y ∈ w757551 H₀, Q *ᵥ y = Q' *ᵥ y := fun y m => sub_eq_zero.1 (w640391 q.σ (sub_mem (q.w133764 y m) (q'.w133764 y m)) fun i k a => by
    rw [H.one i (s k) (a.trans (f k).symm) (a ▸ fun z => by simpa using congrFun z k), map_sub, ← q.w536605 m (g k ▸ one_ne_zero),
      ← q'.w536605 m (g' k ▸ one_ne_zero), sub_self])
  choose r u using q.row
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 ∨ Q' i j ≠ 0 → r i = j := fun i j a b =>
    H₀.one _ _ ((w _ _ (u i)).trans (b.elim (w i j) (w' i j)).symm) (q.w369883 (u i) a)
  have e : diagonal (fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) * Q = Q' := Matrix.ext fun i j => by
    rw [diagonal_mul]
    split_ifs with a
    · by_cases b : H₀.wt j = 0
      · simpa using congrFun (c _ (w127874 (S := {0}) b)) i
      · rw [not_not.1 fun z => q.w312908 z b a, not_not.1 fun z => q'.w312908 z b a, mul_zero]
    · by_cases b : r i = j
      · rw [← b, div_mul_cancel₀ _ (u i)]
      · rw [not_not.1 fun z => b (k i j a (.inl z)), not_not.1 fun z => b (k i j a (.inr z)), mul_zero]
  obtain ⟨v, a⟩ := w358043 q.σ (d := fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) (fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨x, rfl⟩ := q.w020667 x
    obtain ⟨y, rfl⟩ := q.w020667 y
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← w532108, ← w532108, ← q.w059037, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, e, q'.w059037]) fun i z => by
      obtain ⟨j, b⟩ := q'.row i
      exact b (by rw [← e, diagonal_mul, z, zero_mul])
  obtain rfl : v = 1 := funext fun k => Units.ext (by
    have := congrFun₂ e (s k) (t k)
    rwa [a, w150603, diagonal_mul, g, g', mul_one, f, v011509.w408466] at this)
  rw [← e, a, v011509.w241829, Matrix.one_mul]
theorem mul {g : w427199 N ℂ} (a : Lie.v298013 H.L g) (b : g ∈ w646443 H ℂ {0}) : w125289 H H₀ (g * Q) :=
  ⟨q.σ, q.σ₀, (w001372 q.hm q.w020667 a).1, (w001372 q.hm q.w020667 a).2, fun x m => mulVec_mulVec x g Q ▸ b _ (q.w133764 x m)⟩
theorem v851782 {m m₀ ν w366876 h h₀} (e : Q i j ≠ 0) (c : w129986 H i i' m ν) (c₀ : w129986 H₀ j j' m₀ w366876) (a : v405338 H ν h) (a₀ : v405338 H₀ w366876 h₀) :
    Q *ᵥ h₀ = h := by
  have k := q.w059037 (w779527 j) (w779527 j')
  rw [q.v345744 e c.v579514, q.v345744 (q.w224517 e c.v579514 c.w224517 c₀.w224517) c.v314753, w558299 q.σ₀ c₀ a₀, map_smul, map_smul, LinearMap.smul_apply, w558299 q.σ c a,
    mulVec_smul, smul_smul, smul_smul] at k
  have w475049 := congrArg (v599770 H i) k
  rw [map_smul, map_smul, ← q.w536605 a₀.1 e, a.2, a₀.2, c.two, c₀.two] at w475049
  rw [← smul_left_injective ℂ (by norm_num) w475049] at k
  exact smul_right_injective _ (div_ne_zero (Int.cast_ne_zero.2 c₀.ne) two_ne_zero) k
theorem w511153 {m m₀ ν w366876} (w : w847231 H H₀ Q V) (e : Q i j ≠ 0) (c : w129986 H i i' m ν) (c₀ : w129986 H₀ j j' m₀ w366876) : V *ᵥ w366876 = ν :=
  w719078 q.σ fun a => Int.cast_injective (α := ℂ) (by
    obtain ⟨h, u⟩ := v819051 q.σ ν
    obtain ⟨h₀, u₀⟩ := v819051 q.σ₀ w366876
    obtain ⟨b, f⟩ := q.row a
    rw [← w.v580090 f, ← u₀.2, q.w536605 u₀.1 f, q.v851782 e c c₀ u u₀, u.2])
end w125289
theorem w827912 (nil : w968118) (σ : Std H) (σ₀ : Std H₀) (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q)
    (w020667 : Function.Surjective Q.mulVec) : ∃ k ∈ G H ⊤ (⊤ : Subring ℂ), w125289 H H₀ (k * Q) := by
  obtain ⟨y, m, u⟩ := v819051 σ₀ 1
  obtain ⟨k, a, ν, e⟩ := (nil N l H σ).choose_spec.2 ⊤ ℂ (Q *ᵥ y) (eq_top_iff.2 fun v _ => by
    obtain ⟨w, rfl⟩ := w020667 v
    rw [pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (H₀.wt j ⬝ᵥ 1) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [toLin'_apply, mulVec_mulVec, ← hm, ← mulVec_mulVec, ← w532108, map_smul, w440546 m, u, smul_comm, mulVec_smul])
  rw [w749008 (w507285 σ).1.two] at a
  obtain ⟨h1, h2⟩ := w001372 hm w020667 ((w507285 σ).1.w667625 a)
  rw [mulVec_mulVec] at e
  refine ⟨k, a, σ, σ₀, h1, h2, fun x b => w606223 σ fun h c => ?_⟩
  obtain ⟨z, d, rfl⟩ := w957621 h1 h2 m σ₀ (fun a f => u a ▸ Int.cast_ne_zero.2 (v011509.w546576 (Λ := ⊤) σ₀ a f trivial)) e (fun i f => by simp [f]) c
  rw [w532108, mulVec_mulVec x, ← h1, ← mulVec_mulVec, ← w532108, w071410 σ₀ d b, mulVec_zero]

theorem w481354 (i) (a : ℂ) (v) : w476069.x H i a *ᵥ v = v + a • B H.L (w779527 i) v + (a ^ 2 / 2) • B H.L (w779527 i) (B H.L (w779527 i) v) := by
  simp [w476069.x, add_mulVec, smul_mulVec, w532108, sq, div_eq_inv_mul]
variable (H) in
structure w929075 (s : Finset (Fin N)) (op : Fin N → Fin N) (m : Fin N → ℤ) (ν : Fin N → Fin l → ℤ) (h : Fin N → w295602 N ℂ) : Prop where
  σ : Std H
  w255345 : ∀ o, H.wt o ≠ 0 → w129986 H o (op o) (m o) (ν o)
  co : ∀ o, v405338 H (ν o) (h o)
  w022064 : ∀ o ∈ s, H.wt o ≠ 0
  w358304 : ∀ o ∈ s, ∀ o' ∈ s, o ≠ o' → ∀ a b v, a = o ∨ a = op o → b = o' ∨ b = op o' → B H.L (w779527 a) (B H.L (w779527 b) v) = 0
namespace w929075
variable {s op m ν h o o' a} (r : w929075 H s op m ν h) (u : o ∈ s) (u' : o' ∈ s) (d : o ≠ o')
include r u
theorem v674970 : (m o : ℂ) / 2 ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (r.w255345 o (r.w022064 o u)).ne) two_ne_zero
theorem w160708 : B H.L (w779527 o) (w779527 (op o)) = ((m o : ℂ) / 2) • h o := w558299 r.σ (r.w255345 o (r.w022064 o u)) (r.co o)
theorem w766643 : B H.L (w779527 o) (h o) = -(2 : ℂ) • w779527 o := by rw [v365672, w440546 (r.co o).1, (r.co o).2, (r.w255345 o (r.w022064 o u)).two]; simp
theorem w941228 : B H.L (w779527 (op o)) (h o) = (2 : ℂ) • w779527 (op o) := by rw [v365672, w440546 (r.co o).1, (r.co o).2, (r.w255345 o (r.w022064 o u)).w367541]; simp
include u' d
theorem w303567 (e : a = o ∨ a = op o) : B H.L (w779527 a) (h o') = 0 ∧ B H.L (w779527 a) (w779527 o') = 0 ∧ B H.L (w779527 a) (w779527 (op o')) = 0 := by
  have h1 := r.w358304 o u o' u' d a _ (w779527 (op o')) e (.inl rfl)
  have h2 := r.w358304 o u o' u' d a _ (h o') e (.inl rfl)
  have h3 := r.w358304 o u o' u' d a _ (h o') e (.inr rfl)
  rw [r.w160708 u', map_smul] at h1
  rw [r.w766643 u', map_smul] at h2
  rw [r.w941228 u', map_smul] at h3
  exact ⟨(smul_eq_zero.1 h1).resolve_left (r.v674970 u'), (smul_eq_zero.1 h2).resolve_left (by norm_num), (smul_eq_zero.1 h3).resolve_left two_ne_zero⟩
theorem v580090 : H.wt o ⬝ᵥ ν o' = 0 := by
  have := (r.w303567 u u' d (.inl rfl)).1
  rw [v365672, w440546 (r.co _).1, (r.co _).2, neg_eq_zero] at this
  exact Int.cast_eq_zero.1 ((smul_eq_zero.1 this).resolve_right w243598)
theorem v122109 (b) : H.wt b ⬝ᵥ ν o = 0 ∨ H.wt b ⬝ᵥ ν o' = 0 := by
  have k : ∀ a, a = o ∨ a = op o → B H.L (w779527 a) (B H.L (B H.L (w779527 o') (w779527 (op o'))) (w779527 b)) = 0 := fun a e => by
    rw [← sub_eq_iff_eq_add.2 (w707046 _ _ _), map_sub, r.w358304 o u o' u' d a _ _ e (.inl rfl), r.w358304 o u o' u' d a _ _ e (.inr rfl), sub_self]
  have := w707046 (L := H.L) (w779527 o) (w779527 (op o)) (B H.L (B H.L (w779527 o') (w779527 (op o'))) (w779527 b))
  rw [k _ (.inl rfl), k _ (.inr rfl), r.w160708 u, r.w160708 u'] at this
  simpa [w440546 (r.co _).1, (r.co _).2, (r.w255345 o (r.w022064 o u)).ne, (r.w255345 o' (r.w022064 o' u')).ne, or_comm] using this.symm
omit u u' d in
theorem w645499 {A : Subring ℂ} {Ψ} (x y z : Fin N → ℂ) (p : ∀ o ∈ s, H.wt o ∈ Ψ ∧ H.wt (op o) ∈ Ψ ∧ z o ≠ 0 ∧ z o + x o ≠ 0 ∧
    z o ^ 2 = x o ^ 2 + m o / 2 * y o * y (op o) ∧ -y o / (2 * z o) ∈ A ∧ y (op o) / (z o + x o) ∈ A) : ∃ g ∈ U H A Ψ, ∀ v ∈ w757551 H,
      g *ᵥ v = v + ∑ o ∈ s, (v599770 H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • w779527 o + y (op o) • w779527 (op o)) - h o) := by
  suffices ∀ t ⊆ s, ∃ g ∈ U H A Ψ, ∀ v ∈ w757551 H,
      g *ᵥ v = v + ∑ o ∈ t, (v599770 H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • w779527 o + y (op o) • w779527 (op o)) - h o) from this s le_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
  | insert o t b ih =>
    intro le
    obtain ⟨u, le⟩ := Finset.insert_subset_iff.1 le
    obtain ⟨g, g1, g2⟩ := ih le
    obtain ⟨p1, p2, w042049, w182631, w682313, w734003, w868376⟩ := p o u
    have c := r.w255345 o (r.w022064 o u)
    have f : ∀ v, B H.L (w779527 o) v = 0 → B H.L (w779527 (op o)) v = 0 →
        w476069.x H (op o) (y (op o) / (z o + x o)) *ᵥ w476069.x H o (-y o / (2 * z o)) *ᵥ v = v := fun v a b => by simp [w481354, a, b]
    refine ⟨_, mul_mem (w676317 c.v314753 p2 w868376) (mul_mem (w676317 c.v579514 p1 w734003) g1), fun v w => ?_⟩
    have f1 := f (v - (v599770 H o v / 2) • h o) (by rw [map_sub, map_smul, r.w766643 u, v365672, w440546 w]; module)
      (by rw [map_sub, map_smul, r.w941228 u, v365672, w440546 w, w721448 r.σ w c.w224517]; module)
    have k : ∀ a, a = o ∨ a = op o → B H.L (w779527 a) (∑ o ∈ t, (v599770 H o v / 2) •
        ((z o)⁻¹ • (x o • h o + y o • w779527 o + y (op o) • w779527 (op o)) - h o)) = 0 := fun a e => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun o' w => by
        obtain ⟨w456038, w475049, w303567⟩ := r.w303567 u (le w) (fun q => b (q ▸ w)) e
        simp [w456038, w475049, w303567]
    have w207706 : w476069.x H (op o) (y (op o) / (z o + x o)) *ᵥ w476069.x H o (-y o / (2 * z o)) *ᵥ h o =
        (z o)⁻¹ • (x o • h o + y o • w779527 o + y (op o) • w779527 (op o)) := by
      simp only [w481354, r.w766643 u, r.w941228 u, v365672 (w779527 (op o)) (w779527 o), r.w160708 u, map_add, map_smul, map_neg, w346350, smul_zero, add_zero]
      match_scalars
      · field_simp; linear_combination 2 * w682313
      · field_simp
      · field_simp; linear_combination 2 * y (op o) * w682313
    rw [← mulVec_mulVec, ← mulVec_mulVec, g2 v w, mulVec_add, mulVec_add, f _ (k _ (.inl rfl)) (k _ (.inr rfl)), Finset.sum_insert b, ← w207706]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul] at f1
    linear_combination (norm := module) f1
end w929075

end w581521.w556393.w786757
