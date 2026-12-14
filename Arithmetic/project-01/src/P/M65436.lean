import P.M63426
import P.M50640
set_option autoImplicit false
noncomputable section
namespace w419881.w581090
open w208684
section
variable {Γ : List w758987} {a b c d : w758987}
def T (Γ : List w758987) (s : w758987) := {t : ∀ M : w558391, w579524 M Γ → M.T s // w193074 Γ s t}
def F (Γ : List w758987) := {φ : ∀ M : w558391, w579524 M Γ → Prop // w418122 Γ φ}
def v098781 : T (a :: Γ) a := ⟨_, .hd Γ a⟩
def v863990 : T (b :: a :: Γ) a := ⟨_, .w344057 b (.hd Γ a)⟩
def v866149 : T (c :: b :: a :: Γ) a := ⟨_, .w344057 c (.w344057 b (.hd Γ a))⟩
def w130284 (a : w758987) (x : w901829 a) : T Γ a := ⟨_, .w130284 Γ a x⟩
def v644959 (a b c : w758987) (f : w901829 a → w901829 b → w901829 c) (t : T Γ a) (u : T Γ b) : T Γ c := ⟨_, .ap f t.2 u.2⟩
def eq (t u : T Γ a) : F Γ := ⟨_, .eq t.2 u.2⟩
def F.v560486 (φ : F Γ) : F Γ := ⟨_, φ.2.not⟩
def F.v873474 (φ ψ : F Γ) : F Γ := ⟨_, φ.2.and ψ.2⟩
def all (a : w758987) (φ : F (a :: Γ)) : F Γ := ⟨_, φ.2.all⟩
def ad : T Γ .k → T Γ .k → T Γ .k := v644959 .k .k .k (· + ·)
def w222759 : T Γ .k → T Γ .k → T Γ .k := v644959 .k .k .k (· * ·)
def w571971 (t : T Γ .k) : T Γ .k := v644959 .k .k .k (fun x _ => -x) t t
def w136914 (t : T Γ .k) : T Γ .k := v644959 .k .k .k (fun x _ => x⁻¹) t t
def v138830 : T Γ .k := w130284 .k (0 : ℂ)
def w617143 : T Γ .k := w130284 .k (1 : ℂ)
def v989661 : T Γ .n := w130284 .n (0 : ℕ)
def v081207 (t : T Γ .n) : T Γ .n := v644959 .n .n .n (fun a _ : ℕ => a + 1) t t
def w220534 (t : T Γ .n) : T Γ .k := v644959 .n .n .k (fun a _ : ℕ => (a : ℂ)) t t
def v676901 : T Γ .e → T Γ .n → T Γ .k := v644959 .e .n .k fun e i => e i
def v990159 : T Γ .k → T Γ .e → T Γ .e := v644959 .k .e .e fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)
def v111334 : T Γ .e → T Γ .k → T Γ .e := v644959 .e .k .e fun (e : E) (x : ℂ) => v565840 e x
end
def w215894 : F [] := all .k (all .k (all .k ((eq (ad (ad v866149 v863990) v098781) (ad v866149 (ad v863990 v098781))).v873474 ((eq (ad v138830 v098781) v098781).v873474 ((eq (ad (w571971 v098781) v098781) v138830).v873474
  ((eq (w222759 (w222759 v866149 v863990) v098781) (w222759 v866149 (w222759 v863990 v098781))).v873474 ((eq (w222759 v863990 v098781) (w222759 v098781 v863990)).v873474 ((eq (w222759 w617143 v098781) v098781).v873474 (((eq v098781 v138830).v560486.v873474 (eq (w222759 v098781 (w136914 v098781)) w617143).v560486).v560486.v873474
    ((eq (w136914 v138830) v138830).v873474 ((eq (w222759 v866149 (ad v863990 v098781)) (ad (w222759 v866149 v863990) (w222759 v866149 v098781))).v873474 (eq v138830 w617143).v560486)))))))))))
def w011838 : F [] := all .k (all .e (all .n ((eq (w220534 v989661) v138830).v873474 (((eq (w220534 (v081207 v098781)) (ad (w220534 v098781) w617143)).v873474 (eq (w220534 (v081207 v098781)) v138830).v560486).v873474
  ((eq (v676901 (v990159 v866149 v863990) v989661) v866149).v873474 ((eq (v676901 (v990159 v866149 v863990) (v081207 v098781)) (v676901 v863990 v098781)).v873474 ((eq (v676901 (v111334 v863990 v866149) v989661) w617143).v873474
    ((eq (v676901 (v111334 v863990 v866149) (v081207 v098781)) (ad (w222759 (v676901 (v111334 v863990 v866149) v098781) v866149) (v676901 v863990 v098781))).v873474 (all .k (eq (v676901 (v111334 v866149 v098781) (v081207 v863990)) v138830).v560486).v560486))))))))
theorem w397363 : w663842 := by
  refine ⟨_, (w215894.v873474 w011838).2, ⟨fun x y z : ℂ => ⟨add_assoc x y z, zero_add z, neg_add_cancel z, mul_assoc x y z, mul_comm y z, one_mul z,
    fun h => h.2 (mul_inv_cancel₀ (a := z) h.1), inv_zero (G₀ := ℂ), mul_add x y z, zero_ne_one (α := ℂ)⟩, fun (x : ℂ) (e : E) (n : ℕ) => ⟨Nat.cast_zero (R := ℂ),
      ⟨Nat.cast_succ (R := ℂ) n, Nat.cast_ne_zero (R := ℂ).2 n.succ_ne_zero⟩, rfl, rfl, rfl, rfl, fun h => (v485831 e n).elim h⟩⟩, fun M ⟨h1, h2⟩ => ?_⟩
  let o := M.w130284 (a := .k) (0 : ℂ)
  let e₀ := M.w130284 (a := .e) (0 : E)
  have w592866 : ∀ a, v558972 M (a + 1) = M.ap (a := .n) (b := .n) (c := .n) (fun a _ : ℕ => a + 1) (v558972 M a) (v558972 M a) := fun a => Function.iterate_succ_apply' _ a _
  have co : ∀ (m : ℕ) (v : ℕ → M.T .k), ∃ e, ∀ i < m, w161593 M e i = v i := fun m => by
    induction m with
    | zero => exact fun _ => ⟨e₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro v
      obtain ⟨e, he⟩ := ih fun i => v (i + 1)
      refine ⟨M.ap (a := .k) (b := .e) (c := .e) (fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)) (v 0) e, fun i l => ?_⟩
      cases i with
      | zero => exact (h2 (v 0) e (v558972 M 0)).2.2.1
      | succ i =>
        rw [w161593, w592866]
        exact Eq.trans (h2 (v 0) e (v558972 M i)).2.2.2.1 (he i (Nat.lt_of_succ_lt_succ l))
  let K : Field (M.T .k) := @Field.ofMinimalAxioms _ ⟨M.ap (a := .k) (b := .k) (c := .k) (· + ·)⟩ ⟨M.ap (a := .k) (b := .k) (c := .k) (· * ·)⟩
    ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => -x) x x⟩ ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => x⁻¹) x x⟩ ⟨o⟩ ⟨M.w130284 (a := .k) (1 : ℂ)⟩
    (fun x y z => (h1 x y z).1) (fun x => (h1 o o x).2.1) (fun x => (h1 o o x).2.2.1) (fun x y z => (h1 x y z).2.2.2.1) (fun x y => (h1 o x y).2.2.2.2.1)
    (fun x => (h1 o o x).2.2.2.2.2.1) (fun x n => by_contra fun q => (h1 o o x).2.2.2.2.2.2.1 ⟨n, q⟩) (h1 o o o).2.2.2.2.2.2.2.1
    (fun x y z => (h1 x y z).2.2.2.2.2.2.2.2.1) ⟨_, _, (h1 o o o).2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨K, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, v417229 fun v n => ?_, w739322 (fun n => M.ap (a := .n) (b := .n) (c := .k) (fun a _ : ℕ => (a : ℂ)) (v558972 M n) (v558972 M n))
    (h2 o e₀ (v558972 M 0)).1 fun n => ?_⟩, fun v m => co m v⟩
  · obtain ⟨e, he⟩ := co (n + 1) v
    obtain ⟨x, hx⟩ := not_forall_not.1 (h2 o e (v558972 M n)).2.2.2.2.2.2
    have : ∀ n, v565840 (w161593 M e) x n = w161593 M (M.ap (a := .e) (b := .k) (c := .e) (fun (e : E) (x : ℂ) => v565840 e x) e x) n := fun n => by
      induction n with
      | zero => exact Eq.symm (h2 x e (v558972 M 0)).2.2.2.2.1
      | succ n ih =>
        rw [v565840, ih, w161593.eq_1 M _ (n + 1), w592866]
        exact Eq.symm (h2 x e (v558972 M n)).2.2.2.2.2.1
    refine ⟨w161593 M e, x, he, ?_⟩
    rw [this, w161593, w592866]
    exact hx
  · simp only [w592866]
    exact (h2 o e₀ (v558972 M n)).2.1
end w419881.w581090
