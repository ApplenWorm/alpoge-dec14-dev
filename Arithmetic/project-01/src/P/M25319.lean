import P.M63426
set_option autoImplicit false
namespace w419881.w642968
open w208684
abbrev v644959 (M : w558391) (f : ℕ → ℕ → ℕ) (x y : M.T .n) : M.T .n := M.ap (a := .n) (b := .n) (c := .n) f x y
def R (f : ℕ → ℕ → ℕ) : Prop := w820043 fun M : w558391 => ∀ a b, v644959 M f (v558972 M a) (v558972 M b) = v558972 M (f a b)
abbrev w074002 (t : ∀ M : w558391, w579524 M [.n, .n] → M.T .n) : Prop := w193074 (w901829 := w901829) [w758987.n, w758987.n] w758987.n t
theorem w370229 : w074002 fun _ e => e.2.1 := (w193074.w344057 w758987.n (w193074.hd (w901829 := w901829) [] w758987.n) :)
theorem v685860 : w074002 fun _ e => e.1 := w193074.hd [w758987.n] w758987.n
theorem w317680 : w074002 fun M _ => v558972 M 0 := w193074.w130284 (w901829 := w901829) [w758987.n, w758987.n] w758987.n (0 : ℕ)
variable {t u : ∀ M : w558391, w579524 M [.n, .n] → M.T .n} {f g h p : ℕ → ℕ → ℕ}
theorem v833724 (f : ℕ → ℕ → ℕ) (a : w074002 t) (b : w074002 u) : w074002 fun M e => v644959 M f (t M e) (u M e) := (w193074.ap (w901829 := w901829) (a := w758987.n) (b := w758987.n) (c := w758987.n) f a b :)
theorem ev (a : w074002 t) (b : w074002 u) (e : ∀ x y : ℕ, t (w492572 w901829) (y, x, ()) = u (w492572 w901829) (y, x, ())) : w820043 fun M : w558391 => ∀ x y : M.T w758987.n, t M (y, x, ()) = u M (y, x, ()) :=
  ⟨_, (w418122.eq a b).all.all, e, fun _ h => h⟩
theorem v081207 (M : w558391) (a : ℕ) : v558972 M (a + 1) = v644959 M (fun a _ => a + 1) (v558972 M a) (v558972 M a) := Function.iterate_succ_apply' _ _ _
theorem v206528 : R fun a _ => a := (ev (v833724 (fun a _ => a) w370229 v685860) w370229 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem snd : R fun _ b => b := (ev (v833724 (fun _ b => b) w370229 v685860) v685860 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem w095070 : R fun _ _ => 0 := (ev (v833724 (fun _ _ => 0) w370229 v685860) w317680 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem w579685 : R fun a _ => a + 1 := (ev (v833724 (fun a _ => a + 1) w370229 v685860) (v833724 (fun a _ => a + 1) w370229 w370229) fun _ _ => rfl).mono fun M e a _ => (e _ _).trans (v081207 M a).symm
theorem R.v879687 (a : R f) (b : R g) (c : R h) : R fun x y => f (g x y) (h x y) :=
  ((ev (v833724 (fun x y => f (g x y) (h x y)) w370229 v685860) (v833724 f (v833724 g w370229 v685860) (v833724 h w370229 v685860)) fun _ _ => rfl).v873474 (a.v873474 (b.v873474 c))).mono fun M e x y =>
    (e.1 _ _).trans ((congrArg₂ (v644959 M f) (e.2.2.1 x y) (e.2.2.2 x y)).trans (e.2.1 _ _))
theorem R.v376620 (a : R f) (e : ∀ x y, g x y = f x y) : R g := (funext₂ e : g = f) ▸ a
theorem v708981 (a : R f) (b : R g) (c : R p) (e0 : ∀ x, h x 0 = f x x) (e1 : ∀ x y, h x (y + 1) = g (p x y) (h x y)) : R h :=
  (((ev (v833724 h w370229 w317680) (v833724 f w370229 w370229) fun x _ => e0 x).v873474 (ev (v833724 h w370229 (v833724 (fun a _ => a + 1) v685860 v685860)) (v833724 g (v833724 p w370229 v685860) (v833724 h w370229 v685860)) e1)).v873474 (a.v873474 (b.v873474 c))).mono
    fun M e x y => by
      induction y with
      | zero => exact (e.1.1 _ (v558972 M 0)).trans ((e.2.1 x x).trans (congrArg _ (e0 x).symm))
      | succ y ih =>
        rw [v081207, e1]
        exact (e.1.2 _ _).trans ((congrArg₂ (v644959 M g) (e.2.2.2 x y) ih).trans (e.2.2.1 _ _))
theorem add : R (· + ·) := v708981 v206528 (w579685.v879687 snd snd) v206528 (fun _ => rfl) fun _ _ => rfl
theorem mul : R (· * ·) := v708981 w095070 (add.v879687 snd v206528) v206528 (fun _ => rfl) fun _ _ => rfl
theorem v121055 : R (· - ·) := v708981 v206528 (v708981 (h := fun _ b => b - 1) w095070 v206528 snd (fun _ => rfl) fun _ _ => rfl) v206528 (fun _ => rfl) fun _ _ => rfl
theorem v908891 : R Nat.pair := by
  have o := w579685.v879687 w095070 w095070
  have i := v121055.v879687 o (v121055.v879687 snd v206528)
  refine (add.v879687 (mul.v879687 (v121055.v879687 o i) (add.v879687 (mul.v879687 snd snd) v206528)) (mul.v879687 i (add.v879687 (add.v879687 (mul.v879687 v206528 v206528) v206528) snd))).v376620 fun x y => ?_
  rw [Nat.pair]
  split_ifs with l
  · simp [show 1 - (y - x) = 0 by omega]
  · simp [show y - x = 0 by omega]
theorem v308409 {l : ℕ → ℕ} (a : R f) (e : ∀ x y, l (Nat.pair x y) = f x y) : R fun x _ => l x :=
  (((ev (v833724 (fun x _ => l x) w370229 v685860) (v833724 (fun x _ => l x) w370229 w370229) fun _ _ => rfl).v873474 (ev (v833724 (fun x _ => l x) (v833724 Nat.pair w370229 v685860) (v833724 Nat.pair w370229 v685860)) (v833724 f w370229 v685860) e)).v873474
    (a.v873474 v908891)).mono fun M q x y => by
      obtain ⟨⟨b, c⟩, rfl⟩ : ∃ z : ℕ × ℕ, Nat.pair z.1 z.2 = x := ⟨_, Nat.pair_unpair x⟩
      refine (q.1.1 _ _).trans ?_
      show v644959 M _ (v558972 M (b.pair c)) (v558972 M (b.pair c)) = v558972 M (l (b.pair c))
      rw [e, ← q.2.2 b c]
      exact (q.1.2 _ _).trans (q.2.1 b c)
theorem v418731 {l : ℕ → ℕ} (a : Nat.Primrec l) : R fun x _ => l x := by
  have le : R fun x _ => x.unpair.1 := v308409 v206528 fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have w344810 : R fun x _ => x.unpair.2 := v308409 snd fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  induction a with
  | zero => exact w095070
  | succ => exact w579685
  | left => exact le
  | right => exact w344810
  | pair _ _ a b => exact v908891.v879687 a b
  | comp _ _ a b => exact a.v879687 b b
  | @prec f g _ _ a b =>
    exact (v708981 (h := fun z n => n.rec (f z) fun y IH => g (z.pair (y.pair IH))) a (b.v879687 (v908891.v879687 le (v908891.v879687 w344810 snd)) snd) v908891 (fun _ => rfl)
      fun x y => (congrArg (fun q : ℕ × ℕ => g (q.1.pair (q.2.pair _))) (Nat.unpair_pair x y)).symm).v879687 le w344810

theorem rep : w419881.w007165 := by
  refine ⟨fun f a => ((v418731 (Primrec₂.unpaired'.2 a)).v879687 v908891 v908891).v376620 fun x y => (congrArg (fun q : ℕ × ℕ => f q.1 q.2) (Nat.unpair_pair x y)).symm, ?_⟩
  have z := w418122.w072722 (w901829 := w901829) (a := w758987.n) (b := w758987.n) (· < ·) w370229 w317680
  have a := w418122.w072722 (w901829 := w901829) (a := w758987.n) (b := w758987.n) (· < ·) w370229 (v833724 (fun a _ => a + 1) v685860 v685860)
  have b := w418122.w072722 (w901829 := w901829) (a := w758987.n) (b := w758987.n) (· < ·) w370229 v685860
  have c := w418122.eq w370229 v685860
  refine ⟨_, (z.not.and ((a.and (b.not.and c.not)).not.and ((b.and a.not).not.and (c.and a.not).not))).all.all, fun (x y : ℕ) => ?_, fun M e x n => ?_⟩
  · show ¬ x < 0 ∧ ¬ (x < y + 1 ∧ ¬ x < y ∧ ¬ x = y) ∧ ¬ (x < y ∧ ¬ x < y + 1) ∧ ¬ (x = y ∧ ¬ x < y + 1)
    omega
  induction n with
  | zero => exact iff_of_false (e x x).1 fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨-, p, q, r⟩ := e x (v558972 M n)
    rw [v081207, Nat.exists_lt_succ_right, ← ih]
    exact ⟨fun l => by_contra fun o => p ⟨l, not_or.1 o⟩, fun l => by_contra fun o => l.elim (fun l => q ⟨l, o⟩) fun l => r ⟨l, o⟩⟩
end w419881.w642968
