import P.M63426
set_option autoImplicit false

noncomputable section
namespace w419881.w193887
open w208684
theorem v527400 : Primrec₂ fun a _ : ℕ => 2 * a := (Primrec.nat_double.comp Primrec.fst).to₂
theorem v638756 : Primrec₂ fun a _ : ℕ => 2 * a + 1 := (Primrec.nat_double_succ.comp Primrec.fst).to₂
theorem w042049 : Primrec₂ fun a _ : ℕ => a.unpair.2 := (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to₂
theorem w182631 : Primrec₂ fun a i : ℕ => Nat.pair a.unpair.1 i := (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂
theorem w682313 {f : ℕ → ℕ} (h : Primrec f) : Primrec₂ fun a _ : ℕ => f a := (h.comp Primrec.fst).to₂

section
variable {σ : Type} {L : σ → Type} {Γ : List σ} {φ ψ : ∀ M : w386868 L, w579524 M Γ → Prop} {s s' s'' : σ}
theorem v694194 (h : w418122 Γ φ) (e : ∀ M x, φ M x ↔ ψ M x) : w418122 Γ ψ := (funext fun M => funext fun x => propext (e M x) : φ = ψ) ▸ h
theorem w221533 (h : w418122 Γ φ) (h' : w418122 Γ ψ) : w418122 Γ fun M x => φ M x → ψ M x :=
  v694194 (h.and h'.not).not fun _ _ => ⟨fun u a => by_contra fun b => u ⟨a, b⟩, fun u a => a.2 (u a.1)⟩
theorem w717560 (h : w418122 Γ φ) (h' : w418122 Γ ψ) : w418122 Γ fun M x => φ M x ↔ ψ M x := v694194 ((w221533 h h').and (w221533 h' h)) fun _ _ => iff_def.symm
theorem w314700 {χ : ∀ M : w386868 L, w579524 M (s :: Γ) → Prop} (h : w418122 (s :: Γ) χ) : w418122 Γ fun M e => ∃ x : M.T s, χ M (x, e) := v694194 h.not.all.not fun _ _ => not_forall_not
theorem ev {χ : ∀ M : w386868 L, w579524 M [] → Prop} (h : w418122 [] χ) (t : χ (w492572 L) ()) : w820043 fun M => χ M () := ⟨χ, h, t, fun _ u => u⟩
theorem v098781 : w193074 (s :: Γ) s fun (_ : w386868 L) e => e.1 := .hd Γ s
theorem v863990 : w193074 (s' :: s :: Γ) s fun (_ : w386868 L) e => e.2.1 := w193074.w344057 s' (v098781 (L := L) (Γ := Γ) (s := s))
theorem v866149 : w193074 (s'' :: s' :: s :: Γ) s fun (_ : w386868 L) e => e.2.2.1 := w193074.w344057 s'' (v863990 (L := L) (Γ := Γ) (s := s) (s' := s'))
end

abbrev R (M : w558391) (φ : w387038) : M.T .n → M.T .e → Prop := M.w072722 (a := .n) (b := .e) (φ.v795985 ℂ)
abbrev A (M : w558391) : M.T .e → M.T .n → M.T .k := M.ap (a := .e) (b := .n) (c := .k) fun e i => e i
abbrev N (M : w558391) (f : ℕ → ℕ → ℕ) : M.T .n → M.T .n → M.T .n := M.ap (a := .n) (b := .n) (c := .n) f
abbrev I (M : w558391) : M.T .e → M.T .e → M.T .e := M.ap (a := .e) (b := .e) (c := .e) (w281353 (α := ℂ))
abbrev S (M : w558391) (r : ℕ → ℕ → ℕ) : M.T .n → M.T .e → M.T .e := M.ap (a := .n) (b := .e) (c := .e) fun (n : ℕ) (e : E) (i : ℕ) => e (r n i)
section
variable {Γ : List w758987} {t t' : ∀ M : w558391, w579524 M Γ → M.T .n} {u u' : ∀ M : w558391, w579524 M Γ → M.T .e}
theorem w971688 (φ : w387038) (h : w193074 Γ .n t) (h' : w193074 Γ .e u) : w418122 Γ fun M x => R M φ (t M x) (u M x) := w418122.w072722 _ h h'
theorem w563421 (h : w193074 Γ .e u) (h' : w193074 Γ .n t) : w193074 Γ .k fun M x => A M (u M x) (t M x) := w193074.ap _ h h'
theorem w975862 (f : ℕ → ℕ → ℕ) (h : w193074 Γ .n t) (h' : w193074 Γ .n t') : w193074 Γ .n fun M x => N M f (t M x) (t' M x) := w193074.ap _ h h'
theorem w204303 (h : w193074 Γ .e u) (h' : w193074 Γ .e u') : w193074 Γ .e fun M x => I M (u M x) (u' M x) := w193074.ap _ h h'
theorem w014643 (r : ℕ → ℕ → ℕ) (h : w193074 Γ .n t) (h' : w193074 Γ .e u) : w193074 Γ .e fun M x => S M r (t M x) (u M x) := w193074.ap _ h h'
theorem v356603 : w193074 Γ .n fun (M : w558391) _ => v558972 M 0 := w193074.w130284 (w901829 := w901829) Γ .n (0 : ℕ)
theorem v379739 : w193074 Γ .n fun (M : w558391) _ => v558972 M 1 := (w975862 (fun a _ => a + 1) (v356603 (Γ := Γ)) v356603 :)
theorem v405800 : w193074 Γ .n fun (M : w558391) _ => v558972 M 2 := (w975862 (fun a _ => a + 1) (v379739 (Γ := Γ)) v379739 :)
end
theorem w309973 (φ : w387038) {χ : ∀ M : w558391, w579524 M [w758987.e, w758987.n] → Prop} (h : w418122 [w758987.e, w758987.n] χ) (t : ∀ (a : ℕ) (e : E), φ.v795985 ℂ a e ↔ χ (w492572 w901829) (e, a, ())) :
    w820043 fun M : w558391 => ∀ x e, R M φ x e ↔ χ M (e, x, ()) := (ev (w717560 (w971688 φ v863990 v098781) h).all.all t).mono fun _ u => u

theorem w535264 {α : Type} (e e' : ℕ → α) (i : ℕ) : w281353 e e' (2 * i) = e i := by
  rw [w281353, if_pos (Nat.mul_mod_right 2 i), Nat.mul_div_cancel_left i two_pos]
theorem w732324 {α : Type} (e e' : ℕ → α) (i : ℕ) : w281353 e e' (2 * i + 1) = e' i := by
  rw [w281353, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
theorem w900329 {α : Type} {e e' v v' : ℕ → α} {m : ℕ} (h : ∀ i < m, e i = v i) (h' : ∀ i < m, e' i = v' i) : ∀ i < m, w281353 e e' i = w281353 v v' i := fun i l => by
  rw [w281353, w281353, h _ ((Nat.div_le_self i 2).trans_lt l), h' _ ((Nat.div_le_self i 2).trans_lt l)]

theorem fin (K : Type) [Field K] (φ : w387038) : ∀ n, ∃ m, ∀ e v : ℕ → K, (∀ i < m, e i = v i) → (φ.v795985 K n e ↔ φ.v795985 K n v) := by
  induction φ with
  | add => exact fun n => ⟨3, fun e v h => show e 0 + e 1 = e 2 ↔ v 0 + v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | mul => exact fun n => ⟨3, fun e v h => show e 0 * e 1 = e 2 ↔ v 0 * v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | one => exact fun n => ⟨1, fun e v h => show e 0 = 1 ↔ v 0 = 1 by rw [h 0 (by omega)]⟩
  | not φ ih => exact fun n => (ih n).imp fun m a e v h => not_congr (a e v h)
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨m, a⟩ := ih n
    obtain ⟨m', b⟩ := ih' n
    exact ⟨m + m', fun e v h => and_congr (a e v fun i l => h i (by omega)) (b e v fun i l => h i (by omega))⟩
  | ex φ ih => exact fun n => (ih n).imp fun m a e v h => exists_congr fun e' => a _ _ (w900329 h fun _ _ => rfl)
  | all φ ih =>
    intro n
    choose m a using ih
    exact ⟨(Finset.range n.unpair.2).sup fun j => m (Nat.pair n.unpair.1 j), fun e v h => forall₂_congr fun j l => a _ e v fun i u =>
      h i (u.trans_le (Finset.le_sup (f := fun j => m (Nat.pair n.unpair.1 j)) (Finset.mem_range.2 l)))⟩
  | w876644 f r hf hr φ ih =>
    intro n
    obtain ⟨m, a⟩ := ih (f n)
    exact ⟨(Finset.range m).sup (r n) + 1, fun e v h => a _ _ fun i l => h _ (Nat.lt_succ_of_le (Finset.le_sup (f := r n) (Finset.mem_range.2 l)))⟩

theorem w135699 (rep : w007165) : w820043 fun M : w558391 => ∀ e e', w161593 M (I M e e') = w281353 (w161593 M e) (w161593 M e') := by
  have s : w820043 fun M : w558391 => ∀ e e' x, A M (I M e e') (N M (fun a _ => 2 * a) x x) = A M e x ∧ A M (I M e e') (N M (fun a _ => 2 * a + 1) x x) = A M e' x :=
    (ev (L := w901829) ((w418122.eq (Γ := [w758987.n, w758987.e, w758987.e]) (w563421 (w204303 v866149 v863990) (w975862 (fun a _ => 2 * a) v098781 v098781)) (w563421 v866149 v098781)).and
      (w418122.eq (w563421 (w204303 v866149 v863990) (w975862 (fun a _ => 2 * a + 1) v098781 v098781)) (w563421 v863990 v098781))).all.all.all fun (e e' : E) (x : ℕ) => ⟨w535264 e e' x, w732324 e e' x⟩).mono fun _ u => u
  refine (s.v873474 ((rep.1 _ v527400).v873474 (rep.1 _ v638756))).mono fun M h e e' => funext fun i => ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [w535264]
    exact (congrArg (A M (I M e e')) (h.2.1 j j)).symm.trans (h.1 e e' _).1
  · rw [w732324]
    exact (congrArg (A M (I M e e')) (h.2.2 j j)).symm.trans (h.1 e e' _).2

theorem w250660 (rep : w007165) {r : ℕ → ℕ → ℕ} (hr : Primrec₂ r) : w820043 fun M : w558391 => ∀ a e, w161593 M (S M r (v558972 M a) e) = fun i => w161593 M e (r a i) := by
  have s : w820043 fun M : w558391 => ∀ x e y, A M (S M r x e) y = A M e (N M r x y) :=
    (ev (L := w901829) (w418122.eq (Γ := [w758987.n, w758987.e, w758987.n]) (w563421 (w014643 r v866149 v863990) v098781) (w563421 v863990 (w975862 r v866149 v098781))).all.all.all fun _ _ _ => rfl).mono fun _ u => u
  exact (s.v873474 (rep.1 r hr)).mono fun M h a e => funext fun i => (h.1 _ e _).trans (congrArg (A M e) (h.2 a i))

theorem w218036 : w488234 := by
  intro rep w397363 φ
  induction φ with
  | add =>
    exact (w309973 .add (w418122.eq (w193074.ap (c := w758987.k) (fun x y : ℂ => x + y) (w563421 v098781 v356603) (w563421 v098781 v379739)) (w563421 v098781 v405800)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.1 (w161593 M e 0) (w161593 M e 1)).symm)
  | mul =>
    exact (w309973 .mul (w418122.eq (w193074.ap (c := w758987.k) (fun x y : ℂ => x * y) (w563421 v098781 v356603) (w563421 v098781 v379739)) (w563421 v098781 v405800)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.2.1 (w161593 M e 0) (w161593 M e 1)).symm)
  | one => exact (w309973 .one (w418122.eq (w563421 v098781 v356603) (w193074.w130284 _ w758987.k (1 : ℂ))) fun _ _ => Iff.rfl).mono fun M h F f a e => (h _ e).trans (Eq.congr_right f.2.2.symm)
  | not φ ih => exact ((w309973 φ.not (w418122.not (w971688 φ v863990 v098781)) fun _ _ => Iff.rfl).v873474 ih).mono fun M h F f a e => (h.1 _ e).trans (not_congr (h.2 F f a e))
  | and φ ψ ih ih' =>
    exact ((w309973 (φ.and ψ) (w418122.and (w971688 φ v863990 v098781) (w971688 ψ v863990 v098781)) fun _ _ => Iff.rfl).v873474 (ih.v873474 ih')).mono fun M h F f a e =>
      (h.1 _ e).trans (and_congr (h.2.1 F f a e) (h.2.2 F f a e))
  | ex φ ih =>
    refine ((w309973 φ.ex (w314700 (s := w758987.e) (w971688 φ v866149 (w204303 v863990 v098781))) fun _ _ => Iff.rfl).v873474 (ih.v873474 ((w135699 rep).v873474 w397363))).mono fun M h F f a e => (h.1 _ e).trans ?_
    obtain ⟨m, hm⟩ := @fin _ F φ a
    have k : ∀ e', R M φ (v558972 M a) (I M e e') ↔ @w387038.v795985 _ F φ a (w281353 (w161593 M e) (w161593 M e')) := fun e' => by
      rw [← h.2.2.1 e e']
      exact h.2.1 F f a _
    refine ⟨fun ⟨e', u⟩ => ⟨_, (k e').1 u⟩, fun ⟨v, u⟩ => ?_⟩
    obtain ⟨e', he⟩ := h.2.2.2.2 v m
    exact ⟨e', (k e').2 ((hm _ _ (w900329 (fun _ _ => rfl) he)).2 u)⟩
  | all φ ih =>
    refine ((w309973 φ.all (w418122.all (s := w758987.n) (w221533 (w418122.w072722 (a := w758987.n) (b := w758987.n) (fun x y : ℕ => x < y) v098781 (w975862 (fun a _ => a.unpair.2) v866149 v866149))
      (w971688 φ (w975862 (fun a i => Nat.pair a.unpair.1 i) v866149 v098781) v863990))) fun _ _ => Iff.rfl).v873474 (ih.v873474 (rep.2.v873474 ((rep.1 _ w042049).v873474 (rep.1 _ w182631))))).mono
        fun M h F f a e => (h.1 _ e).trans ?_
    have l : ∀ y, M.w072722 (a := .n) (b := .n) (fun x y : ℕ => x < y) y (N M (fun a _ => a.unpair.2) (v558972 M a) (v558972 M a)) ↔ ∃ i < a.unpair.2, y = v558972 M i := fun y =>
      (iff_of_eq (congrArg (M.w072722 (a := .n) (b := .n) (fun x y : ℕ => x < y) y) (h.2.2.2.1 a a))).trans (h.2.2.1 y _)
    have k : ∀ i, R M φ (N M (fun a i => Nat.pair a.unpair.1 i) (v558972 M a) (v558972 M i)) e ↔ @w387038.v795985 _ F φ (Nat.pair a.unpair.1 i) (w161593 M e) := fun i =>
      (iff_of_eq (congrArg (fun x => R M φ x e) (h.2.2.2.2 a i))).trans (h.2.1 F f _ e)
    refine ⟨fun u i b => (k i).1 (u _ ((l _).2 ⟨i, b, rfl⟩)), fun u y b => ?_⟩
    obtain ⟨i, c, rfl⟩ := (l y).1 b
    exact (k i).2 (u i c)
  | w876644 g r hg hr φ ih =>
    refine ((w309973 (.w876644 g r hg hr φ) (w971688 φ (w975862 (fun a _ => g a) v863990 v863990) (w014643 r v863990 v098781)) fun _ _ => Iff.rfl).v873474 (ih.v873474 ((w250660 rep hr).v873474 (rep.1 _ (w682313 hg))))).mono
      fun M h F f a e => (h.1 _ e).trans ?_
    exact (iff_of_eq (congrArg (fun x => R M φ x (S M r (v558972 M a) e)) (h.2.2.2 a a))).trans ((h.2.1 F f _ _).trans
      (iff_of_eq (congrArg (@w387038.v795985 _ F φ (g a)) (h.2.2.1 a e))))
end w419881.w193887
