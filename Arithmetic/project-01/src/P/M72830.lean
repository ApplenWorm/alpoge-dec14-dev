import P.M23608
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D w955610.w803503 Set
variable {N L W c₀ p₀ : ℕ}
theorem w181628 (h : 2 ≤ W) {a b : ℕ} (k : a ≤ b) : W ^ a ≤ W ^ b := Nat.pow_le_pow_right (by omega) k
theorem w571527 (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a < c ∧ b < c) : x + y ≤ W ^ c := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt k.1)
  have := p.trans (w181628 h (Nat.le_of_lt_succ k.1))
  have := q.trans (w181628 h (Nat.le_of_lt_succ k.2))
  rw [pow_succ]; nlinarith
theorem w019502 (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a + b ≤ c) : x * y ≤ W ^ c :=
  (Nat.mul_le_mul p q).trans ((pow_add W a b).ge.trans (w181628 h k))
theorem w943659 (h : 2 ≤ W) {x a b c : ℕ} (p : x ≤ W ^ a) (k : a * b ≤ c) : x ^ b ≤ W ^ c :=
  (Nat.pow_le_pow_left p b).trans ((pow_mul W a b).ge.trans (w181628 h k))
theorem w616653 (h : 2 ≤ W) {a : ℕ} (k : 1 ≤ a) : 2 ≤ W ^ a := h.trans (Nat.le_self_pow (by omega) W)
namespace w875043
variable (w : w875043 N L W c₀ p₀) {I : Type} (cc : I → w.μ.X → w687479) (ε : ℝ)
def w589363 (j : ℕ) (t : Fin (w.n j)) : (Fin N → w687479) → w687479 := w514042 (w.f' j) (w.A j t) (w.m j)
def w056596 (j : ℕ) : w287700 N := fun a b => ∀ t i, w.μ.v641011 (cc i) (w.w589363 j t) a b ≤ ε
def w625294 (j n : ℕ) : w287700 N := fun a b => (∃ a₀ b₀, w.Dg a₀ b₀ ∧ a = w059429 w.f 0 a₀ j) ∧ v364617 w.f' j n b ∧
  v679732 (w059429 w.f' j b n) ≤ w.U + w.U ∧ ∀ i < n, w.w056596 cc ε (j + i) (w059429 w.f j a i) (w059429 w.f' j b i)
def w348785 : Prop := ∀ j < L, ∀ a₀ b₀, w.Dg a₀ b₀ → ∀ y y', den (w.f' j) y ≠ 0 → den (w.f' j) y' ≠ 0 →
  v089970 (w.f' j) y = v089970 (w.f' j) y' → w.w056596 cc ε j (w059429 w.f 0 a₀ j) y → w.w056596 cc ε j (w059429 w.f 0 a₀ j) y' → y = y'
structure w053045 [Fintype I] (e : ℕ) : Prop where
  s : w224615 w.f L W w.U
  s' : w224615 w.f' L W w.U
  e1 : c₀ + 2 ≤ e
  mem : ∀ i x, cc i x ∈ w.E
  card : W ^ c₀ * Fintype.card I ≤ W ^ e
  w145165 : w.w348785 cc (1 / (W ^ e : ℕ) + 1 / (W ^ e : ℕ))
theorem w414456 (h : 2 ≤ W) {j : ℕ} (hj : j < L) (t) {e : ℕ} (he : c₀ + 2 ≤ e) :
    w043594 w.E (W ^ e) (w.w589363 j t) (w117276 (w.f' j) 0 ^ w.m j) :=
  have d := w.deg j hj
  have k := w.w318654 j hj
  ⟨w.A j t, (k.2.2.2 t).1, pow_mem (S := w984274 w.E _) (w005296 d.2.2.2 0) _, (k.2.2.2 t).2.trans (w181628 h (by omega)),
    (totalDegree_pow _ _).trans (w019502 h k.2.1 ((w380279 _ _).trans (d.2.2.1.trans_le d.2.1)) he),
    fun y _ => by rw [map_pow]; exact congrArg (_ / · ^ _) (w079632 _ _ y).symm⟩
theorem w315701 (h : 2 ≤ W) {e : ℕ} (he : c₀ + 1 ≤ e) : w.U + w.U ≤ w.θ * (W ^ e : ℕ) := by
  have t : 0 < w.θ := pos_of_mul_pos_left (one_pos.trans_le (w.hU.1.trans w.hU.2)) (by positivity)
  have : ((W ^ c₀ + W ^ c₀ : ℕ) : ℝ) ≤ (W ^ e : ℕ) := Nat.cast_le.2 (w571527 h le_rfl le_rfl ⟨he, he⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this t.le)
  push_cast; linarith [w.hU.2]
theorem w998087 (hq : w686478) (w794211 : w526387) (w845117 : w473181) (h : 2 ≤ W) (hp : W ^ c₀ ≤ p₀) :
    ∃ (I : Type) (_ : Fintype I) (cc : I → w.μ.X → w687479), w.w053045 cc (8 * (c₀ + 2)) := by
  haveI := w.fin
  have u := w.w315701 h (e := c₀ + 2) (by omega)
  have u1 := w.hU.1
  have w239012 : 4 ≤ W ^ (c₀ + 2) := w019502 h (w616653 h le_rfl) (w616653 h le_rfl) (by omega)
  obtain ⟨cc, c1, c2⟩ := w759696 w794211 w845117 w.μ w.w799940.2 N w239012 (by linarith)
  refine ⟨_, _, cc, ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => ⟨(w.deg j k).1, (w.deg j k).2.1⟩, fun j k a => (w.cr j k a).1⟩,
    ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => (w.deg j k).2.2.1 ▸ ⟨(w.deg j k).1, (w.deg j k).2.1⟩,
      fun j k a => (w.cr j k a).2⟩, by omega, c1, w019502 h le_rfl ((Fintype.card_fin _).trans_le (w571527 h (w019502 h
        (w616653 h le_rfl) (w943659 h le_rfl le_rfl) le_rfl) (pow_zero W).ge (c := 4 * c₀ + 10) (by omega))) (by omega),
    fun j hj a₀ b₀ d y y' n n' e k k' => ?_⟩
  obtain ⟨-, o, d⟩ := w.dg _ _ d
  obtain ⟨-, -, d1, d2, d3⟩ := d j hj.le
  have o := o j hj
  rw [zero_add] at o
  have le : 1 / ((W ^ (8 * (c₀ + 2)) : ℕ) : ℝ) + 1 / (W ^ (8 * (c₀ + 2)) : ℕ) ≤ 1 / ((W ^ (c₀ + 2) : ℕ) : ℝ) ^ 7 := by
    have p : (4 : ℝ) ≤ (W ^ (c₀ + 2) : ℕ) := by exact_mod_cast w239012
    rw [mul_comm 8, pow_mul, Nat.cast_pow _ 8, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ 7]
    nlinarith [pow_pos (show (0 : ℝ) < (W ^ (c₀ + 2) : ℕ) by linarith) 7]
  obtain ⟨x, hx⟩ := c2 (Fin (w.n j) × Bool) Finset.univ (fun p => w.w589363 j p.1) _ _ (fun p => cond p.2 y' y)
    (by simpa using w019502 h (w.w318654 j hj).1 (w616653 h le_rfl) (by omega)) d2 fun p _ =>
      ⟨div_mem (w019401 ((w.w318654 j hj).2.2.2 _).1 fun l => (d1 l).2) (pow_mem ((congrArg (· ∈ w.E) (w079632 _ 0 _)).mp
        (w019401 (w005296 (w.deg j hj).2.2.2 0) fun l => (d1 l).2)) _), div_ne_zero (d3 hj _).1 (pow_ne_zero _ o),
        (d3 hj _).2.trans (by linarith), fun i => le_trans (by rcases p with ⟨t, _ | _⟩; exacts [k t i, k' t i]) le⟩
  exact (w.w318654 j hj).2.2.1 _ (w.μ.w173738 x) (fun m a b => w.μ.int x m a (b.trans hp)) y y' n n' e fun t =>
    ⟨_, hx (t, false) (Finset.mem_univ _), hx (t, true) (Finset.mem_univ _)⟩
variable {w cc ε} {j n : ℕ} {a b : Fin N → w687479}
theorem w625294.left (h : w.w625294 cc ε j n a b) (k : j + n ≤ L) : v364617 w.f j n a ∧ v679732 (w059429 w.f j a n) ≤ w.U + w.U := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, -⟩ := h
  obtain ⟨o, -, d⟩ := w.dg _ _ d
  have := o.shift k
  have e := (d _ k).1
  rw [w385684] at e
  rw [zero_add] at this e
  exact ⟨this, by linarith [w.hU.1]⟩
theorem w625294.shift (s : w224615 w.f' L W w.U) (h : w.w625294 cc ε j n a b) (k : j + n ≤ L) {i t : ℕ} (l : i + t ≤ n) :
    w.w625294 cc ε (j + i) t (w059429 w.f j a i) (w059429 w.f' j b i) := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, o, e, c⟩ := h
  refine ⟨⟨a₀, b₀, d, by rw [w385684, zero_add]⟩, o.shift l, ?_, fun u hu => ?_⟩
  · rw [← w385684]; exact s.w426179 (zero_le_one.trans s.one) k o e l
  · rw [← w385684 (j := j), ← w385684 (j := j), add_assoc]; exact c _ (by omega)
theorem w625294.le (s : w224615 w.f' L W w.U) (h : w.w625294 cc ε j n a b) (k : j + n ≤ L) {t : ℕ} (l : t ≤ n) : w.w625294 cc ε j t a b :=
  h.shift s k (i := 0) (by omega)
theorem w796497 (w : w875043 N L W c₀ p₀) (k : j + n ≤ L) : (v858917 w.f' j n).d = (v858917 w.f j n).d :=
  w998315 fun i _ => (w.deg _ (by omega)).2.2.1
end w875043
theorem w195269 {f : ℕ → E291425.v838904 w687479 N} {j n : ℕ} {b b' : Fin N → w687479} (e : v089970 (f j) b = v089970 (f j) b')
    (d : den (f j) b' ≠ 0) (o : v364617 f j (n + 1) b) : v364617 f j (n + 1) b' ∧ w059429 f j b' (n + 1) = w059429 f j b (n + 1) := by
  have k : ∀ t, w059429 f j b' (t + 1) = w059429 f j b (t + 1) := fun t => by
    induction t with
    | zero => exact e.symm
    | succ t ih => exact congrArg (v089970 _) ih
  refine ⟨fun i hi => ?_, k n⟩
  cases i with
  | zero => exact d
  | succ i => rw [k]; exact o _ hi
def v972529 (N e n κ m : ℕ) : Prop := ∀ L W c₀ p₀ (w : w875043 N L W c₀ p₀) (I : Type) [Fintype I] (cc : I → w.μ.X → w687479), w.w053045 cc e →
  ∀ j, j + n ≤ L → w035300 (w929671 (w.w625294 cc (1 / (W ^ e : ℕ)) j n) (W ^ κ)) m
theorem w172497 (g1 : w979360) (int : w397049) (dom : w390190) (deg : w969794) (fix : w719271) (w336717 : w818606) {e n κ m : ℕ} (hm : N ≤ m) (hκ : 1 ≤ κ)
    (H : v972529 N e n κ (m + 1)) : ∃ n' κ', 1 ≤ κ' ∧ v972529 N e n' κ' m := by
  obtain ⟨c₁, g1⟩ := w948136 g1 N
  obtain ⟨c₂, nb⟩ := w018709 deg dom fix N
  obtain ⟨c₃, w336717⟩ := w289716 w336717 N
  obtain ⟨c₄, co⟩ := v383015 int dom N
  obtain ⟨a, w986238⟩ : ∃ a, a = κ * c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨n₁, en⟩ : ∃ a, a = e * c₃ := ⟨_, rfl⟩
  obtain ⟨t, w368920⟩ : ∃ t, t = κ + e + 2 * (n₁ + 1) * c₃ + 4 := ⟨_, rfl⟩
  refine ⟨a + n + (n₁ + 1), t * c₄ + t + 2 * a + 1 + κ * c₁ + 1, by omega, fun L W c₀ p₀ w I _ cc B j hj Ω _ _ _ ξ η i o => ?_⟩
  haveI := w.fin
  have h := B.s.two
  have w074002 := w616653 h hκ
  by_contra! r
  replace r : ((m + 1 : ℕ) : ℕ∞) ≤ v857391 w687479 (Sum.elim ξ η) := Order.add_one_le_of_lt r
  have H := H L W c₀ p₀ w I cc B
  have w586492 := g1 _ (W ^ (t * c₄ + t + 2 * a + 1)) _ _ Ω ξ η w074002 ((H j (by omega)).top i (o.w684590 (fun _ _ p => p.le B.s' hj
    (by omega)) (w181628 h (by omega))) r) (fun _ _ p => p.le B.s' hj (by omega))
    (o.w684590 (fun _ _ p => p) (w571527 h le_rfl (w943659 h le_rfl le_rfl) (by omega)))
  obtain ⟨w802905, w538570⟩ := w586492.v014755 fun _ _ p => ⟨(p.left hj).1, p.2.1⟩
  have w499190 : ∀ s ≤ a, w582796 (w059429 w.f j ξ s) (w059429 w.f' j η s) (W ^ (t * c₄ + t)) (w.w625294 cc _ (j + s) (n + (n₁ + 1))) ∧
      v658437 (w059429 w.f j ξ s) ∧ ((m + 1 : ℕ) : ℕ∞) ≤ v857391 w687479 (Sum.elim (w059429 w.f j ξ s) (w059429 w.f' j η s)) ∧
      Top (w929671 (w.w625294 cc (1 / (W ^ e : ℕ)) (j + s) n) (W ^ κ)) (Sum.elim (w059429 w.f j ξ s) (w059429 w.f' j η s)) := fun s hs => by
    have l : s ≤ a + n + (n₁ + 1) := by omega
    have g := w582796.push (w.w796497 (j := j) (n := s) (by omega)) (w586492.mono (fun _ _ p => p) (w019502 h le_rfl (w019502 h
      (w616653 h le_rfl) (B.s.w624794 (by omega)).2 le_rfl) (a := t * c₄ + t) (by omega))) (w802905.le l).v858917.1 (w538570.le l).v858917.1
      (P' := w.w625294 cc _ (j + s) (n + (n₁ + 1))) fun x y p => ⟨((p.left hj).1.le l).v858917.1, (p.2.1.le l).v858917.1, by
        rw [((p.left hj).1.le l).v858917.2, (p.2.1.le l).v858917.2]; exact p.shift B.s' hj (by omega)⟩
    rw [(w802905.le l).v858917.2, (w538570.le l).v858917.2] at g
    have i' := w611526.2 ((w611526.1 i).trans (w608003 (w428924 dom (w802905.le l))))
    have r' := r.trans (w608003 (w214226 (w428924 dom (w802905.le l)) (w428924 dom (w538570.le l))))
    exact ⟨g, i', r', (H _ (by omega)).top i' (g.mono (fun _ _ p => p.le B.s' (by omega) (by omega))
      (w181628 h (by omega))).on r'⟩
  obtain ⟨s, hs, η', w223984, y2, w501625⟩ := nb _ _ w.f w.f' j a Ω ξ η w074002 (fun _ h => h.1) (w802905.le (by omega)) (w538570.le (by omega))
    (w499190 a le_rfl).2.2.2 (lt_of_lt_of_le (by norm_cast; omega) (w499190 a le_rfl).2.2.1)
    ((w943659 h le_rfl le_rfl).trans_lt ((Nat.pow_lt_pow_right h (by omega)).trans_le (B.s'.w624794 (by omega)).1))
  obtain ⟨g, i', -, w504903⟩ := w499190 s hs.le
  have w958949 := w538570 s (by omega)
  have l1 : j + s + (n₁ + 1) ≤ L := by omega
  have w079641 : j + s + (n + (n₁ + 1)) ≤ L := by omega
  have w166225 : j + s < L := by omega
  replace g := g.mono (fun _ _ p => p.le B.s' w079641 (Nat.le_add_left _ n)) le_rfl
  have d := B.s.w624794 l1
  have d' := w943659 h d.2 (b := c₃) le_rfl
  have e1 := B.e1
  have w942729 : ∀ x y, w.w625294 cc (1 / (W ^ e : ℕ)) (j + s) (n₁ + 1) x y → w943200 (v858917 w.f (j + s) (n₁ + 1)) (w.U + w.U) x :=
    fun x y p => B.s.w942729 l1 (p.left l1).1 (p.left l1).2
  obtain ⟨q, w087246, w105579, w358612⟩ := w336717 _ _ _ _ w.μ _ _ Ω _ _ (W ^ e) _ (1 / (W ^ e : ℕ)) (Fin (w.n (j + s)) × I) (fun p => cc p.2)
    (fun p => w.w589363 _ p.1) (w616653 h (by omega)) ((w943659 h le_rfl (by omega)).trans d.1) (w.w796497 l1)
    (w.w799940.1.trans (Nat.le_self_pow (by omega) W)) (by linarith [w.hU.1]) (w.w315701 h (by omega)) i'
    (fun p => ⟨_, w.w414456 h w166225 p.1 e1, by rw [map_pow, w079632]; exact pow_ne_zero _ w958949⟩)
    (g.mono (fun x y p => ⟨w942729 x y p, B.s'.w942729 l1 p.2.1 p.2.2.1, fun u => p.2.2.2 0 (by omega) u.1 u.2⟩)
      (d'.trans (w181628 h (by omega))))
  rw [Fintype.card_prod, Fintype.card_fin] at w087246
  obtain ⟨ρ, r1, r2, w080042⟩ := co (W ^ t) _ _ Ω _ _ η' q (w616653 h (by omega)) (fun _ p => p.1.trans (w181628 h (by omega)))
    (w571527 h (w087246.trans (w019502 h ((Nat.mul_le_mul_right _ (w.w318654 _ w166225).1).trans B.card) d' le_rfl))
      (w019502 h (w616653 h le_rfl) (B.s'.deg _ w166225).2 le_rfl) (by omega)) w504903 w958949 w223984 y2 w501625 w105579
  obtain ⟨x, y, p, w456038, w475049⟩ := g ρ (r1.trans (w943659 h le_rfl (by omega))) r2
  obtain ⟨y', w617143, w020316, w209388, w574720, w251368⟩ := w080042 x y w456038 w475049 (p.2.1 0 (by omega))
  obtain ⟨w640571, w763863⟩ := w195269 w251368 w574720 p.2.1
  have := w358612 x y' w020316 w209388 (w942729 x y p) (B.s'.w942729 l1 w640571 (w763863 ▸ p.2.2.1))
  obtain ⟨⟨a₀, b₀, dg, rfl⟩, p1, -, p2⟩ := p
  exact w617143 (B.w145165 _ w166225 a₀ b₀ dg y y' (p1 0 (by omega)) w574720 w251368
    (fun u v => (p2 0 (by omega) u v).trans (le_add_of_nonneg_right (by positivity))) fun u v => this (u, v)).symm
theorem w079641 (g1 : w979360) (int : w397049) (dom : w390190) (deg : w969794) (fix : w719271) (w336717 : w818606) (N e : ℕ) :
    ∃ n κ, 1 ≤ κ ∧ v972529 N e n κ N := by
  have : ∀ t ≤ N, ∃ n κ, 1 ≤ κ ∧ v972529 N e n κ (N + t) := fun t ht => by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ η _ _ => by simpa using w072893 (Sum.elim ξ η)⟩
    | of_succ t _ ih =>
      obtain ⟨n, κ, a, b⟩ := ih
      exact w172497 g1 int dom deg fix w336717 (by omega) a b
  exact this 0 N.zero_le

end w901613.K
