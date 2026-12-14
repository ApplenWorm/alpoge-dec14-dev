module

public import P.M45919
public import P.M79521
public import P.M73698
public import P.M32082
public import P.M16208
public import P.M17767
public import P.M78089

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

variable {A : v746865} {k : ℕ} (node : Fin k → ℤ)

def w540493 (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * (2 * b)) × Fin k) :=
  w477984 fun v (m : Fin (2 * (2 * b))) =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤

namespace w226289

open w842477

def w083957 {N : ℕ} (c s : ℕ) (h : c + s = N) : (Fin c × Fin k) ⊕ (Fin s × Fin k) ≃ Fin N × Fin k where
  toFun := Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
    (fun p => (⟨p.1.val + c, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < c then .inl (⟨q.1.val, hq⟩, q.2)
    else .inr (⟨q.1.val - c, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro (⟨j, i⟩ | ⟨j, i⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < c
    · simp [hq]
    · simp [hq]
      omega

def w066216 (b : ℕ) :
    ((Fin b × Fin k) ⊕ (Fin (2 * b) × Fin k)) ⊕ (Fin b × Fin k) ≃ Fin (2 * (2 * b)) × Fin k where
  toFun := Sum.elim (Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
      (fun p => (⟨p.1.val + b, by have := p.1.isLt; omega⟩, p.2)))
    (fun p => (⟨p.1.val + 3 * b, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < b then .inl (.inl (⟨q.1.val, hq⟩, q.2))
    else if hq' : q.1.val < 3 * b then .inl (.inr (⟨q.1.val - b, by omega⟩, q.2))
    else .inr (⟨q.1.val - 3 * b, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro ((⟨j, i⟩ | ⟨j, i⟩) | ⟨j, i⟩)
    · simp
    · have := j.isLt
      simp [show ¬ (j.val + b < b) by omega, show j.val + b < 3 * b by omega]
    · have := j.isLt
      simp [show ¬ (j.val + 3 * b < b) by omega, show ¬ (j.val + 3 * b < 3 * b) by omega]
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < b
    · simp [hq]
    · by_cases hq' : j < 3 * b
      · simp [hq, hq']
        omega
      · simp [hq, hq']
        omega

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

def w752195 {N : ℕ} (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) : W :=
  ∑ p, (w525304 node n v p.1 p.2 : ℚ) • x p

theorem w390678 {N : ℕ} (n : ℕ) (v : Fin k) : w752195 node (0 : Fin N × Fin k → W) n v = 0 := by
  simp [w752195]

theorem w042268 (b : ℕ) (x : Fin (2 * b) × Fin k → W) (m : Fin (2 * b)) (v : Fin k) :
    v089970 W (w837720 ℚ (w229600 node b)) x (m, v) = w752195 node x m v := by
  rw [w830422]
  rfl

theorem w681648 {N c s : ℕ} (h : c + s = N) (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) :
    w752195 node x n v = w752195 node (x ∘ w083957 c s h ∘ Sum.inl) n v +
      ∑ p : Fin s × Fin k, (w525304 node n v (p.1 + c) p.2 : ℚ) • x (w083957 c s h (.inr p)) := by
  unfold w752195
  rw [← (w083957 (k := k) c s h).sum_comp, Fintype.sum_sum_type]
  rfl

theorem w715855 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) (n : ℕ) (v : Fin k) :
    w752195 node x n v = w752195 node (x ∘ w066216 b ∘ Sum.inl ∘ Sum.inl) n v +
      ∑ p : Fin (2 * b) × Fin k, (w525304 node n v (p.1 + b) p.2 : ℚ) • x (w066216 b (.inl (.inr p))) +
      ∑ p : Fin b × Fin k, (w525304 node n v (p.1 + 3 * b) p.2 : ℚ) • x (w066216 b (.inr p)) := by
  unfold w752195
  rw [← (w066216 (k := k) b).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem w013564 {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (w525304 node n v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (v958648 node s q v : ℚ) • w752195 node y (n - q) v := by
  simp_rw [w741419 node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold w752195
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem w492474 {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (w525304 node (n + s) v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (v958648 node s (s + q) v : ℚ) • w752195 node y (n - q) v := by
  simp_rw [w154848 node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold w752195
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem w155228 (hinj : Function.Injective node) (b c s : ℕ) (h : c + s = 2 * b)
    (y : Fin s × Fin k → A.M.W) (hy : ∀ n < s, ∀ v, w752195 node y n v = 0) : y = 0 := by
  let x : Fin (2 * b) × Fin k → A.M.W := Sum.elim 0 y ∘ (w083957 c s h).symm
  have hx : v089970 A.M.W (w837720 ℚ (w229600 node b)) x = v089970 A.M.W (w837720 ℚ (w229600 node b)) 0 := by
    rw [map_zero]
    funext mv
    rw [w042268, w681648 node h, Pi.zero_apply]
    have hl : x ∘ w083957 c s h ∘ Sum.inl = 0 := by
      funext p
      simp [x]
    have hr : ∀ p, x (w083957 c s h (.inr p)) = y p := fun p => by simp [x]
    simp only [hl, hr, w390678, zero_add]
    rw [w013564]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    by_cases hqc : q < c
    · rw [w966341 node _ hqc, Int.cast_zero, zero_smul]
    · have := mv.1.isLt
      rw [hy _ (by omega), _root_.smul_zero]
  have h0 : x = 0 := w674267.w125135 (w534267 node hinj b) hx
  funext p
  have := congrFun h0 (w083957 c s h (.inr p))
  simpa [x] using this

def w860858 (z : A.M.F) (b m : ℕ) : A.M.Sub Unit :=
  if m < b then ⊥ else if m < 3 * b then z.step (2 * (b : ℝ) - m) else ⊤

theorem w872980 (z : A.M.F) {b m : ℕ} (h : m < b) : w860858 z b m = ⊥ := by
  simp [w860858, h]

theorem w133251 (z : A.M.F) {b n : ℕ} (h : n < 2 * b) : w860858 z b (n + b) = z.step ((b : ℝ) - n) := by
  rw [w860858, if_neg (by omega), if_pos (by omega)]
  congr 1
  push_cast
  ring

theorem w593303 (z : A.M.F) {b m : ℕ} (h : 3 * b ≤ m) : w860858 z b m = ⊤ := by
  rw [w860858, if_neg (by omega), if_neg (by omega)]

theorem w111159 (z : A.M.F) (hz : A.w152852 z) (b m : ℕ) : A.v968609 (w860858 z b m) := by
  unfold w860858
  split_ifs
  · exact w870049
  · exact hz.2 _
  · exact w515103

theorem w648654 (b : ℕ) (U : Fin k → Fin (2 * b) → A.M.Sub Unit)
    (x : Fin (2 * b) × Fin k → A.M.W) :
    x ∈ (pull node b (w477984 U)).1 ↔
      ∀ v (m : Fin (2 * b)), (fun _ : Unit => w752195 node x m v) ∈ (U v m).1 := by
  unfold pull w477984
  simp only [v747052.Sub.v205885, v747052.Sub.v089462, w901829.w380618, w042268]

def w237135 (z : A.M.F) (b n : ℕ) : Submodule ℚ A.M.W :=
  (z.step ((b : ℝ) - n)).1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)

theorem w074691 (z : A.M.F) (b n : ℕ) (y : A.M.W) :
    y ∈ w237135 z b n ↔ (fun _ : Unit => y) ∈ (z.step ((b : ℝ) - n)).1 := Iff.rfl

theorem w440408 (z : A.M.F) (b : ℕ) : Monotone (w237135 z b) := fun n n' h =>
  Submodule.comap_mono (v747052.Sub.v186788.mp (z.anti (by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith)))

theorem w645265 (b : ℕ) (z : Fin k → A.M.F) (y : Fin (2 * b) × Fin k → A.M.W) :
    y ∈ (pull node b (w239560 z b)).1 ↔ ∀ v, ∀ n < 2 * b, w752195 node y n v ∈ w237135 (z v) b n := by
  rw [show w239560 z b = w477984 fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) from rfl,
    w648654]
  simp only [w074691]
  exact forall_congr' fun v => Fin.forall_iff

theorem w242590 (b : ℕ) (z : Fin k → A.M.F) (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (w540493 z b)).1 ↔
      ∀ v, ∀ m < 2 * (2 * b), (fun _ : Unit => w752195 node x m v) ∈ (w860858 (z v) b m).1 := by
  rw [w540493, w648654]
  exact forall_congr' fun v => Fin.forall_iff

theorem w382623 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) {n : ℕ} (hn : n < b) (v : Fin k) :
    w752195 node x n v = w752195 node (x ∘ w066216 b ∘ Sum.inl ∘ Sum.inl) n v := by
  have hm : ∑ p : Fin (2 * b) × Fin k, (w525304 node n v (p.1 + b) p.2 : ℚ) •
      x (w066216 b (.inl (.inr p))) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [w915981 node v _ (by omega), Int.cast_zero, zero_smul]
  have hh : ∑ p : Fin b × Fin k, (w525304 node n v (p.1 + 3 * b) p.2 : ℚ) • x (w066216 b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [w915981 node v _ (by omega), Int.cast_zero, zero_smul]
  rw [w715855, hm, hh, add_zero, add_zero]

theorem w293242 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W)
    (hL : x ∘ w066216 b ∘ Sum.inl ∘ Sum.inl = 0) {n : ℕ} (hn : n < 2 * b) (v : Fin k) :
    w752195 node x (n + b) v = ∑ q ∈ Finset.range (n + 1),
      (v958648 node b (b + q) v : ℚ) • w752195 node (x ∘ w066216 b ∘ Sum.inl ∘ Sum.inr) (n - q) v := by
  have hh : ∑ p : Fin b × Fin k, (w525304 node (n + b) v (p.1 + 3 * b) p.2 : ℚ) •
      x (w066216 b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [w915981 node v _ (by omega), Int.cast_zero, zero_smul]
  rw [w715855, hL, w390678, hh, zero_add, add_zero]
  exact w492474 node (x ∘ w066216 b ∘ Sum.inl ∘ Sum.inr) n b v

theorem w576772 (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F)
    (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (w540493 z b)).1 ↔
      x ∘ w066216 b ∘ Sum.inl ∘ Sum.inl = 0 ∧
        x ∘ w066216 b ∘ Sum.inl ∘ Sum.inr ∈ (pull node b (w239560 z b)).1 := by
  have hc : ∀ v, ((fun q => (v958648 node b (b + q) v : ℚ)) 0) ≠ 0 := fun v => by
    simpa using w672808 node hinj v b
  rw [w242590, w645265]
  constructor
  · intro hx
    have w800715 : ∀ n < b, ∀ v, w752195 node (x ∘ w066216 b ∘ Sum.inl ∘ Sum.inl) n v = 0 := by
      intro n hn v
      have := hx v n (by omega)
      rw [w872980 _ hn, w901829.v860310] at this
      rw [← w382623 node b x hn]
      exact congrFun this ()
    have hL := w155228 node hinj b b b (by ring) _ w800715
    refine ⟨hL, fun v => ?_⟩
    refine (w446652.w618853 (w237135 (z v) b) (w440408 (z v) b)
      (fun q => (v958648 node b (b + q) v : ℚ)) (hc v) _ _).mp ?_
    intro n hn
    have := hx v (n + b) (by omega)
    rw [w133251 _ hn, w293242 node b x hL hn] at this
    exact this
  · rintro ⟨hL, hM⟩ v m hm
    rcases lt_or_ge m b with h1 | h1
    · rw [w872980 _ h1, w901829.v860310, w382623 node b x h1, hL, w390678]
      rfl
    · rcases lt_or_ge m (3 * b) with h2 | h2
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + b := ⟨m - b, by omega⟩
        rw [w133251 _ (by omega), w293242 node b x hL (by omega)]
        exact (w446652.w618853 (w237135 (z v) b) (w440408 (z v) b)
      (fun q => (v958648 node b (b + q) v : ℚ)) (hc v) _ _).mpr
          (hM v) n (by omega)
      · rw [w593303 _ h2]
        exact Submodule.mem_top

theorem w875616 (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F) :
    pull node (2 * b) (w540493 z b) =
      v639631 (w066216 b) (w550236 (w550236 (⊥ : A.M.Sub (Fin b × Fin k)) (pull node b (w239560 z b))) ⊤) := by
  refine (w674267.w884040 _ fun x => ?_).symm
  rw [w576772 node hinj, w901829.w081799, w901829.w081799, w901829.v860310]
  simp only [v747052.Sub.v909321, Submodule.mem_top, and_true]
  rfl

theorem w144715 (b : ℕ) {z : Fin k → A.M.F} (hz : ∀ v, A.w152852 (z v)) :
    A.v968609 (pull node b (w239560 z b)) :=
  w258868 _ (w929122 fun v => w739496 fun m => (hz v).2 _)

theorem w339547 (d : v622112 A) (b : ℕ) (z : A.M.F) :
    ∑ m : Fin (2 * (2 * b)), d.deg (w860858 z b m) = ∑ n : Fin (2 * b), d.deg (z.step ((b : ℝ) - n)) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => d.deg (w860858 z b m)),
    Fin.sum_univ_eq_sum_range (fun n => d.deg (z.step ((b : ℝ) - n))),
    show 2 * (2 * b) = b + (2 * b + b) by ring]
  simp only [Finset.sum_range_add]
  have h1 : ∑ m ∈ Finset.range b, d.deg (w860858 z b m) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [w872980 _ (Finset.mem_range.mp hm), d.w978364]
  have h3 : ∑ m ∈ Finset.range b, d.deg (w860858 z b (b + (2 * b + m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [w593303 _ (by omega), d.w379882]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [add_comm b n, w133251 _ (Finset.mem_range.mp hn)]

end w226289

open w226289 w842477

theorem w590995 (d : v622112 A) (hinj : Function.Injective node) {b : ℕ} (hb : 1 ≤ b)
    {z : Fin k → A.M.F} (hz : ∀ v, A.w152852 (z v)) :
    d.deg (pull node (2 * b) (w540493 z b)) = d.deg (pull node b (w239560 z b)) ∧
      d.deg (w540493 z b) = d.deg (w239560 z b) := by
  constructor
  · have hΓ := w144715 node b hz
    rw [w875616 node hinj, d.reindex _ _ (w999643 (w999643 w870049 hΓ) w515103),
      d.w530411 _ _ (w999643 w870049 hΓ) w515103, d.w530411 _ _ w870049 hΓ, d.w978364, d.w379882,
      zero_add, add_zero]
  · have hV : w239560 z b = w477984 fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) := rfl
    have hD : w540493 z b = w477984 fun v (m : Fin (2 * (2 * b))) => w860858 (z v) b m := rfl
    rw [hD, hV, w477984, w477984,
      d.w195057 fun v => w739496 fun (m : Fin (2 * (2 * b))) => w111159 (z v) (hz v) b m,
      d.w195057 fun v => w739496 fun (m : Fin (2 * b)) => (hz v).2 _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [d.w296861 fun (m : Fin (2 * (2 * b))) => w111159 (z v) (hz v) b m,
      d.w296861 fun (m : Fin (2 * b)) => (hz v).2 _]
    exact w339547 d b (z v)

theorem w317735 (d : v622112 A) (hinj : Function.Injective node) :
    w760293 node d 1 (w477984 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) = 0 := by
  have hw : ∀ m : Fin (2 * 1), A.v968609 (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) := fun m => by
    split_ifs
    · exact w870049
    · exact w515103
  have w795580 : ∀ m : Fin (2 * 1), d.deg (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) = 0 := fun m => by
    split_ifs
    · exact d.w978364
    · exact d.w379882
  have h1 : d.deg (w477984 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤ :
      A.M.Sub (Fin (2 * 1) × Fin k)) = 0 := by
    rw [w477984, d.w195057 fun v => w739496 hw]
    exact Finset.sum_eq_zero fun v _ => by
      rw [d.w296861 hw]
      exact Finset.sum_eq_zero fun m _ => w795580 m
  have hsplit : ∀ x : Fin (2 * 1) × Fin k → A.M.W, ∀ v,
      w752195 node x 0 v = w752195 node (x ∘ w083957 1 1 rfl ∘ Sum.inl) 0 v := fun x v => by
    rw [w681648 node (c := 1) (s := 1) rfl x 0 v, Finset.sum_eq_zero, add_zero]
    intro p _
    rw [w915981 node v _ (by omega), Int.cast_zero, zero_smul]
  have w275348 : pull node 1 (w477984 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) =
      v639631 (w083957 1 1 rfl) (w550236 (⊥ : A.M.Sub (Fin 1 × Fin k)) ⊤) := by
    refine (w674267.w884040 _ fun x => ?_).symm
    rw [w648654, w901829.w081799, w901829.v860310]
    simp only [v747052.Sub.v909321, Submodule.mem_top, and_true]
    constructor
    · intro hL v m
      by_cases hm : (m : ℕ) = 0
      · rw [if_pos hm, w901829.v860310, hm, hsplit]
        change (fun _ : Unit => w752195 node ((fun i => x (w083957 1 1 rfl i)) ∘ Sum.inl) 0 v) = 0
        rw [hL, w390678]
        rfl
      · rw [if_neg hm]
        exact Submodule.mem_top
    · intro hx
      refine w155228 node hinj 1 1 1 rfl _ fun n hn v => ?_
      obtain rfl : n = 0 := by omega
      have := hx v ⟨0, by norm_num⟩
      rw [if_pos rfl, w901829.v860310] at this
      exact (hsplit x v).symm.trans (congrFun this ())
  rw [w760293, h1, w275348, d.reindex _ _ (w999643 w870049 w515103), d.w530411 _ _ w870049 w515103,
    d.w978364, d.w379882]
  norm_num

end w978382

end w920300.w403676
