import P.M24009
import P.M87917
import P.M18829
set_option autoImplicit false

noncomputable section
namespace w258468.w230280
open MvPolynomial w419881.w688233 w341306.w618655.w963808 w258468.w213030
open w341306.w618655 (w787591 w851393)
open w341306.w618655.w419764 (w597550 pm)
def w153466 {s r : ℕ} (n : ℕ) (y : Fin n → ℂ) (u v : Fin s ⊕ Fin r → ℂ) : Prop :=
  (∃ a : Fin n → ℂ, (∀ l, w851393 n y (a l)) ∧ ∀ o, w787591 n (Sum.elim a u) (v o) ∧ w787591 n (Sum.elim a v) (u o)) ∧ (u = v ∨ ∃ P, w201609 n y P ∧ eval u P = 0 ∧ eval v P ≠ 0)
def w585370 {N s r : ℕ} (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) (i : ℕ) : Prop :=
  ¬ w947202 m (v345744 C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, w201609 n (pre e n) A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, w497977 n (pre e n) (η i) m (f i o)) ∨
    ∃ j ≤ n, j ≠ i ∧ w153466 n (pre e n) (η i) (η j)
section
variable {Γ : w632472} {n m C N s r i : Γ.α → ℕ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, ℕ → Fin (s a) ⊕ Fin (r a) → ℂ} {f : ∀ a, ℕ → Option (Fin (r a)) → ℂ} (K : w419881.w688233.w032377)
include K
theorem w642029 {y : ∀ a, Fin (n a) → ℂ} {u v : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} (hn : w417231 Γ n) (hs : w417231 Γ s) (hr : w417231 Γ r) (hy : w295602 Γ y) (hu : w295602 Γ u) (w573381 : w295602 Γ v) :
    w418122 Γ fun a => w153466 (n a) (y a) (u a) (v a) := by
  have w040275 := w869698 K hn
  have ye := w942729 K (w869698 K hs) (w869698 K hr)
  have a1 := w746138 K w040275 (Φ := fun a c => (∀ l, w851393 (n a) (y a) (c l)) ∧ ∀ o, w787591 (n a) (Sum.elim c (u a)) (v a o) ∧ w787591 (n a) (Sum.elim c (v a)) (u a o)) fun Δ σ μ c hc => by
    have n₁ := w408590 K μ hn
    have t₁ := v685860 K μ w040275
    have t₂ := v685860 K μ ye
    have y₁ := w427383 K μ hy
    have u₁ := w427383 K μ hu
    have v₁ := w427383 K μ w573381
    have w747348 := w811987 K t₁ t₁ n₁ y₁ hc
    have w583709 := w950658 K (w942729 K t₁ t₂) t₂ n₁ (v602622 K t₁ hc u₁) v₁
    have w462446 := w950658 K (w942729 K t₁ t₂) t₂ n₁ (v602622 K t₁ hc v₁) u₁
    have b := w464246 K w747348 (w464246 K w583709 w462446)
    exact v694194 b fun _ => and_congr_right' forall_and.symm
  have a2 := w341183 K ye hu w573381
  have a3 := w065349 K w040275 ye hn hy (Φ := fun a P => eval (u a) P = 0 ∧ eval (v a) P ≠ 0) fun Δ σ μ P hP => by
    have t₂ := v685860 K μ ye
    have u₁ := w427383 K μ hu
    have v₁ := w427383 K μ w573381
    have b := w464246 K (w317680 K (w801414 K t₂ hP u₁)) (o153732 K (w317680 K (w801414 K t₂ hP v₁)))
    exact b
  have a := w464246 K a1 (w020200 K a2 a3)
  exact a
theorem w339581 (he : w295602 Γ e) (hi : w417231 Γ i) : w295602 Γ fun a => v345744 (C a) (e a) (i a) :=
  w574786 K (x := fun a => v345744 (C a) (e a) (i a)) fun Δ σ μ l hl => by
    have l' : w417231 Δ fun z => (l z).1 := (w899587 K (n := fun z => C (σ z))).1 hl
    have p := w290123 K (w408590 K μ hi) l'
    have a := w002448 K μ he p
    exact a
variable (hn : w417231 Γ n) (hm : w417231 Γ m) (hC : w417231 Γ C) (hN : w417231 Γ N) (hs : w417231 Γ s) (hr : w417231 Γ r) (he : w295602 Γ e) (hξ : w295602 Γ ξ) (hη : w892880 Γ η) (hf : w892880 Γ f)
include hn hm hC hN hs hr he hξ hη hf
theorem w054319 (hi : w417231 Γ i) : w418122 Γ fun a => w585370 (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) (i a) := by
  have t := w869698 K hn
  have y := w606174 K (n := n) he
  have u := w211175 K hη hi
  have g := w211175 K hf hi
  have a0 := o153732 K (w726112 K hm hC hN hs hr (w339581 K he hi) hξ u g)
  have a1 := w574545 K t hn y hr g
  have a2 := w034856 K t hn y hm hs hr u g
  have a3 := w111197 K hn (Φ := fun a j => j ≠ i a ∧ w153466 (n a) (pre (e a) (n a)) (η a (i a)) (η a j)) fun Δ σ μ j hj => by
    have i₁ := w408590 K μ hi
    have y₁ := w427383 K μ y
    have u₁ := w427383 K μ u
    have η₁ := w843459 K μ hη
    have v₁ := w211175 K η₁ hj
    have w747348 := o153732 K (w158654 K hj i₁)
    have w583709 := w642029 K (w408590 K μ hn) (w408590 K μ hs) (w408590 K μ hr) y₁ u₁ v₁
    have b := w464246 K w747348 w583709
    exact b
  have a := w020200 K a0 (w020200 K a1 (w020200 K a2 a3))
  exact a
theorem w394923 : w418122 Γ fun a => w589073 (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) := by
  have a := w111197 K hn (Φ := fun a i => w585370 (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) i) fun Δ σ μ i hi => by
    have e₁ := w427383 K μ he
    have ξ₁ := w427383 K μ hξ
    have η₁ := w843459 K μ hη
    have f₁ := w843459 K μ hf
    have b := w054319 K (w408590 K μ hn) (w408590 K μ hm) (w408590 K μ hC) (w408590 K μ hN) (w408590 K μ hs) (w408590 K μ hr) e₁ ξ₁ η₁ f₁ hi
    exact b
  exact a
end
def w922546 (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  w589073 n m C (v754230 0 t ℕ) (v754230 1 t (Fin N)) (Function.curry (v754230 2 t (ℕ × (Fin s ⊕ Fin r)))) (Function.curry (v754230 3 t (ℕ × Option (Fin r))))
def Sc (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  w922546 c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem w397811 (m C N s r : ℕ) : Sc (m.pair (C.pair (N.pair (s.pair r)))) = w922546 m C N s r := by
  simp only [Sc, Nat.unpair_pair]
theorem w275156 (K : w032377) (Γ : w632472) {n m C N s r : Γ.α → ℕ} (hn : w417231 Γ n) (hm : w417231 Γ m) (hC : w417231 Γ C) (hN : w417231 Γ N) (hs : w417231 Γ s) (hr : w417231 Γ r) :
    w418122 Γ fun a => w922546 (m a) (C a) (N a) (s a) (r a) (Γ.arr a) (n a) := by
  have v2 : w892880 Γ fun a => Function.curry (v754230 2 (Γ.arr a) (ℕ × (Fin (s a) ⊕ Fin (r a)))) := w268385 K Γ 2 fun a => ℕ × (Fin (s a) ⊕ Fin (r a))
  have v3 : w892880 Γ fun a => Function.curry (v754230 3 (Γ.arr a) (ℕ × Option (Fin (r a)))) := w268385 K Γ 3 fun a => ℕ × Option (Fin (r a))
  have a := w394923 K hn hm hC hN hs hr (w268385 K Γ 0 fun _ => ℕ) (w268385 K Γ 1 fun a => Fin (N a)) v2 v3
  exact a
theorem w748171 (K : w032377) (Γ : w632472) {c n : Γ.α → ℕ} (hc : w417231 Γ c) (hn : w417231 Γ n) : w418122 Γ fun a => Sc (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have w780697 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := w597550 w780697 hc
  have c2 := w597550 w780697 c1
  have w915672 := w597550 w780697 c2
  have a := w275156 K Γ hn (w597550 u1 hc) (w597550 u1 c1) (w597550 u1 c2) (w597550 u1 w915672) (w597550 w780697 w915672)
  exact a
theorem w966595 (log : w419881.w688233.w938007) (w537204 : w419881.w688233.w032377) (w201059 : w419881.w688233.w807413) : w258468.w859687 := by
  intro w743629
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : w417231 (((top L).w899098 fun _ => ℕ).w899098 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := w748171 w537204 _ k (w537204.mor ((top L).w899098 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (w537204.bdd ((top L).w899098 fun _ => ℕ) (fun _ => Unit) (w537204.w698839 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (w537204.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Sc z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, w922546 m C N s r t n := fun m C N s r t => w743629 m C N s r _ _ _ _
  obtain ⟨G, c, h⟩ := w201059 L (fun a M => ∃ b ≤ M, Sc a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r e ξ η v l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, w579066, w247127, w187560, w850106⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend w707904.cd e 0 ∧ W 1 = Function.extend w707904.cd ξ 0 ∧ W 2 = Function.extend w707904.cd (Function.uncurry η) 0 ∧
      W 3 = Function.extend w707904.cd (Function.uncurry v) 0 :=
    ⟨fun j => [Function.extend w707904.cd e 0, Function.extend w707904.cd ξ 0, Function.extend w707904.cd (Function.uncurry η) 0, Function.extend w707904.cd (Function.uncurry v) 0].getD j 0,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : Sc (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [w397811, w922546, w070426 W 0 e w579066, w070426 W 1 ξ w247127, w070426 W 2 _ w187560, w070426 W 3 _ w850106, Function.curry_uncurry, Function.curry_uncurry] at q'
  exact ⟨b, lb, q'⟩
end w258468.w230280
