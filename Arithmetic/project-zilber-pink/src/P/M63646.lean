import P.M70619
import P.M68198

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091.v747052
open Matrix Module MvPolynomial w581521.L w581521.w063846
open w810138 (w478944)
open w810138.F (w357546 w373349)
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x y : w295602 D.n α} {x' y' : w295602 D'.n α}
theorem w803533 (a) : v780494 e x x' (e a) = Sum.elim x x' a := by simp only [v780494, Function.comp_apply, Equiv.symm_apply_apply]
theorem w556606 (a) : v780494 e x x' (e (.inl a)) = x a := w803533 _
theorem w682564 (a) : v780494 e x x' (e (.inr a)) = x' a := w803533 _
variable (e) in
theorem w738141 (u : w295602 E.n α) : ∃ x x', u = v780494 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [w556606, w682564]⟩
theorem w479460 : v780494 e x x' = v780494 e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [w556606] using congrFun h (e (.inl a)),
    funext fun a => by simpa only [w682564] using congrFun h (e (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem w853860 (f : α → β) : f ∘ v780494 e x x' = v780494 e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, w556606, w682564]
theorem w129159 (P : α → Prop) : (∀ i, P (v780494 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, w556606, w682564])
end
section
variable {R : Type} [CommRing R] {x y : w295602 D.n R} {x' y' : w295602 D'.n R} {A A' : w427199 D.n R} {B B' : w427199 D'.n R}
theorem w131333 : v780494 e x x' - v780494 e y y' = v780494 e (x - y) (x' - y') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Pi.sub_apply, w556606, w682564]
theorem w655706 : v780494 e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((w129159 (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem w327368 (a b) : w283160 e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [w283160, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem w560952 : w283160 e A B *ᵥ v780494 e x x' = v780494 e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, w556606, w682564, w327368, Fintype.sum_sum_type] <;> simp
theorem w832040 : w283160 e A B * w283160 e A' B' = w283160 e (A * A') (B * B') := by
  simp only [w283160, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem w391132 : w283160 e (1 : w427199 D.n R) 1 = 1 := by rw [w283160, fromBlocks_one, reindex_apply, submatrix_one_equiv]
theorem w050589 : w283160 e A B = w283160 e A' B' ↔ A = A' ∧ B = B' :=
  ⟨fun h => let k := fromBlocks_inj.1 ((reindex e e).injective h); ⟨k.1, k.2.2.2⟩, fun h => by rw [h.1, h.2]⟩
theorem w759613 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (w283160 e A B).map f = w283160 e (A.map f) (B.map f) := by
  rw [w283160, w283160, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
end
theorem w170605 {N : ℕ} {A A' : w427199 D.n ℤ} {B B' : w427199 D'.n ℤ} : w217210 N (w283160 e A B) (w283160 e A' B') ↔ w217210 N A A' ∧ w217210 N B B' := by
  rw [w014140, w014140, w014140, w759613 _ (map_zero _), w759613 _ (map_zero _), w050589]
theorem w263330 {N : ℕ} {A : w427199 D.n ℤ} {B : w427199 D'.n ℤ} (a : w217210 N A 1) (b : w217210 N B 1) : w217210 N (w283160 e A B) 1 := by
  rw [← w391132 (e := e)]; exact w170605.2 ⟨a, b⟩
theorem w845990 {N : ℕ} {A B : w427199 D.n ℤ} (h : w217210 N A B) (a : w295602 D.n ℤ) : w217210 N (ad D.L ℤ (A *ᵥ a)) (ad D.L ℤ (B *ᵥ a)) :=
  w014140.2 (by
    rw [w895498, w895498]
    exact congrArg _ (funext fun i => ((RingHom.map_mulVec _ A a i).trans (by rw [w014140.1 h])).trans
      (RingHom.map_mulVec _ B a i).symm))
theorem w462775 (u : ℕ → w427199 D.n ℤ) (v : ℕ → w427199 D'.n ℤ) : v080706 (fun N => w283160 e (u N) (v N)) = w283160 e (v080706 u) (v080706 v) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [w327368]
  refine (congrArg hat (funext fun N => w327368 (e := e) (A := u N) (B := v N) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, map_zero hat, map_zero hat, rfl]

variable {x y : w295602 D.n ℝ} {x' y' : w295602 D'.n ℝ}
theorem w196064 {γ : w473129 E.n} {a : w473129 D.n} {b : w473129 D'.n} (h : γ.1 = w283160 e a.1 b.1) :
    v089970 γ (v780494 e x x') = v780494 e (v089970 a x) (v089970 b x') := by rw [v089970, h, w759613 _ Int.cast_zero, w560952]; rfl
theorem w758935 (h : w028215 e) {a : w295602 D.n ℚ} {a' : w295602 D'.n ℚ} : w776185 E (v780494 e x x') (v780494 e a a') ↔ w776185 D x a ∧ w776185 D' x' a' := by
  rw [w776185, show w729349 (v780494 e a a') = v780494 e (w729349 a) (w729349 a') from w853860 Rat.cast, h.1, w560952, w655706]; rfl
theorem w829196 {κ κ' : Type} (θ : w295602 D.n ℝ → κ → ℂ) (θ' : w295602 D'.n ℝ → κ' → ℂ) :
    w228768 e θ θ' (v780494 e x x') = fun p => θ x p.1 * θ' x' p.2 := funext fun p => by simp only [w228768, w556606, w682564]

theorem pm (lp : w689893) : w508730 := fun D D' E e h T T' => by
  obtain ⟨l1, w079641, -⟩ := lp D D' E e h
  refine ⟨⟨fun σ z z' w => ∃ x y u x' y' u', T.w180751 σ x y u ∧ T'.w180751 σ x' y' u' ∧ z = v780494 e x x' ∧ z' = v780494 e y y' ∧
    ∀ N, 0 < N → w217210 N (w N) (w283160 e (u N) (u' N)), ?_, fun z hz z' w => ?_, ?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨a1, a2, a3, w560602, w531508⟩ := T.wf _ _ _ _ m
    obtain ⟨w747348, w583709, w462446, w810668, w623347⟩ := T'.wf _ _ _ _ m'
    refine ⟨(h.2.1 _ _).2 ⟨a1, w747348⟩, (h.2.1 _ _).2 ⟨a2, w583709⟩, w917721 (c 3 three_pos) (w263330 a3 w462446), fun N N' p d =>
      w917721 (c N (Nat.pos_of_dvd_of_pos d p)) (w917721 (w170605.2 ⟨w560602 N N' p d, w810668 N N' p d⟩) (w125699 (w825642 d (c N' p)))),
      fun N p a => ?_⟩
    obtain ⟨a, a', rfl⟩ := w738141 e a
    refine ⟨w917721 (w587449 (c N p) w608540) (w917721 ?_ (w125699 (w587449 (w845990 (c N p) _) (c N p)))), fun k i => ?_⟩
    · rw [w560952, h.1, h.1, w832040, w832040]; exact w170605.2 ⟨(w531508 N p a).1, (w623347 N p a').1⟩
    · rw [show w684624 (v780494 e a a') = v780494 e (w684624 a) (w684624 a') from w853860 Int.cast] at k
      have k' := fun z s z' s' => (w758935 h).1 (k (v780494 e z z') ((h.2.1 _ _).2 ⟨s, s'⟩))
      have : ∀ i, (N : ℤ) ∣ (w283160 e (u N) (u' N) *ᵥ v780494 e a a' - v780494 e a a') i := by
        rw [w560952, w131333]
        exact (w129159 _).2 ⟨(w531508 N p a).2 fun z s => (k' z s x' w747348).1, (w623347 N p a').2 fun z s => (k' x a1 z s).2⟩
      have := dvd_add (w983224 (c N p) (v780494 e a a') i) (this i)
      rwa [← Pi.add_apply, sub_add_sub_cancel] at this
  · obtain ⟨x, x', rfl⟩ := w738141 e z
    obtain ⟨s, s'⟩ := (h.2.1 _ _).1 hz
    constructor
    · rintro ⟨_, y, u, _, y', u', m, m', q, rfl, c⟩
      obtain ⟨rfl, rfl⟩ := w479460.1 q
      obtain ⟨a, a1, rfl, a2⟩ := (T.one _ s _ _).1 m
      obtain ⟨b, w747348, rfl, w583709⟩ := (T'.one _ s' _ _).1 m'
      obtain ⟨γ, g⟩ := w079641 a b
      exact ⟨γ, (l1 3 γ dvd_rfl).2 ⟨a, a1, b, w747348, g⟩, (w196064 g).symm, fun N p =>
        w917721 (c N p) (by rw [g]; exact w170605.2 ⟨a2 N p, w583709 N p⟩)⟩
    · rintro ⟨γ, g, rfl, c⟩
      obtain ⟨a, a1, b, w747348, g⟩ := (l1 3 γ dvd_rfl).1 g
      rw [g] at c
      exact ⟨x, _, fun _ => a.1, x', _, fun _ => b.1, (T.one _ s _ _).2 ⟨a, a1, rfl, fun _ _ => w608540⟩,
        (T'.one _ s' _ _).2 ⟨b, w747348, rfl, fun _ _ => w608540⟩, rfl, w196064 g, c⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨v, a, a'⟩ := T.inv _ _ _ _ m
    obtain ⟨v', b, b'⟩ := T'.inv _ _ _ _ m'
    exact ⟨fun N => w283160 e (v N) (v' N), ⟨y, x, v, y', x', v', a, b, rfl, rfl, fun _ _ => w608540⟩, fun N p =>
      w917721 (w587449 w608540 (c N p)) (by rw [w832040]; exact w263330 (a' N p) (b' N p))⟩
  · rintro σ σ' _ _ _ w w' ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ ⟨_, z, v, _, z', v', k, k', q, rfl, c'⟩
    obtain ⟨rfl, rfl⟩ := w479460.1 q
    exact ⟨x, z, _, x', z', _, T.mul _ _ _ _ _ _ _ m k, T'.mul _ _ _ _ _ _ _ m' k', rfl, rfl, fun N p => by
      rw [← w832040]; exact w587449 (c' N p) (c N p)⟩
  · rintro M σ _ _ w p d ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ z hz
    obtain ⟨z, z', rfl⟩ := w738141 e z
    obtain ⟨t, v, a, a'⟩ := T.tot M _ _ _ _ p d m z ((h.2.1 _ _).1 hz).1
    obtain ⟨t', v', b, b'⟩ := T'.tot M _ _ _ _ p d m' z' ((h.2.1 _ _).1 hz).2
    exact ⟨_, fun N => w283160 e (v N) (v' N), ⟨z, t, v, z', t', v', a, b, rfl, rfl, fun _ _ => w608540⟩,
      w917721 (w170605.2 ⟨a', b'⟩) (w125699 (c M p))⟩

theorem w178668 {T : w494702 D} {T' : w494702 D'} {P : w494702 E} (i : w970258 e T T' P) {σ u v w} {N : ℕ} (p : 0 < N)
    (c : w217210 N (w N) (w283160 e (u N) (v N))) (h : P.w202300 σ w N (v780494 e x x') (v780494 e y y')) : T.w202300 σ u N x y ∧ T'.w202300 σ v N x' y' := by
  obtain ⟨w', m, c'⟩ := h
  obtain ⟨_, _, u', _, _, v', a, b, q, q', k⟩ := (i _ _ _ _).1 m
  obtain ⟨rfl, rfl⟩ := w479460.1 q
  obtain ⟨rfl, rfl⟩ := w479460.1 q'
  have := w170605.1 (w917721 (w125699 (k N p)) (w917721 c' c))
  exact ⟨⟨u', a, this.1⟩, v', b, this.2⟩
theorem w640732 (m0 : v132643) {T : w494702 D} {σ u} {M : ℕ} (m : T.w180751 σ x y u) (p : 0 < M) (d : 3 ∣ M) :
    ∀ z' ∈ D.X, ∃ z, T.w202300 σ u M z z' := fun z' s =>
  let ⟨_, _, a, b⟩ := (m0 D T σ x y u m).1
  (T.tot M _ _ _ _ p d a z' s).imp fun z => (b M p z z').2
theorem v224228 {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (B : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ a b : κ → ℂ, w478944 (fun i => σ (a i)) (B *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  have q := h.eval₂ (C.comp σ.toRingHom) (fun i => ∑ j, C (B i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  rw [one_mul] at q
  refine ⟨_, q, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e1 : (eval b).comp (C.comp σ.toRingHom) = σ.toRingHom := RingHom.ext fun _ => eval_C _
  have e2 : (fun i => eval b (∑ j, C (B i j) * MvPolynomial.X j)) = fun i => s * (σ.toRingHom ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e1, e2, w810138.w047994.w835049 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← eval₂_comp]
  exact σ.map_eq_zero_iff.symm
theorem w871627 {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {R : A → A → Prop} {σ : ℂ ≃+* ℂ} (B : Matrix κ κ ℂ)
    (h : ∀ x x', R x x' → x ∈ X ∧ x' ∈ X ∧ w478944 (fun i => σ (θ x i)) (B *ᵥ θ x')) (o : ∀ x' ∈ X, ∃ x, R x x')
    (w : w810138.F.v556251 X (w357546 θ) W) : w810138.F.v556251 X (w357546 θ) (w373349 R W) := by
  obtain ⟨S, a, rfl⟩ := w
  refine ⟨{g ∈ w357546 θ | ∃ f ∈ S, ∀ x x', R x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left, Set.ext fun x' =>
    ⟨fun ⟨x, b, r⟩ => ⟨(h _ _ r).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩, fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := o x' b.1
  refine ⟨x, ⟨(h _ _ r).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := v224228 σ B h1
  exact (e _ _ (h _ _ r).2.2).2 (b.2 (fun z => eval (θ z) Q) ⟨⟨k, Q, q, fun _ => trivial, rfl⟩, _, c,
    fun _ _ r => e _ _ (h _ _ r).2.2⟩)
theorem w357994 {κ κ' : Type} [Fintype κ] [Fintype κ'] {σ : ℂ ≃+* ℂ} {A : Matrix κ κ ℂ} {B : Matrix κ' κ' ℂ} {a a' : κ → ℂ}
    {b b' : κ' → ℂ} (h : w478944 (fun i => σ (a i)) (A *ᵥ a')) (h' : w478944 (fun i => σ (b i)) (B *ᵥ b')) :
    w478944 (fun p : κ × κ' => σ (a p.1 * b p.2)) ((of fun p q => A p.1 q.1 * B p.2 q.2) *ᵥ fun q : κ × κ' => a' q.1 * b' q.2) := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨t, t0, e'⟩ := h'
  refine ⟨s * t, mul_ne_zero s0 t0, funext fun p => .trans (b := (A *ᵥ a') p.1 * (B *ᵥ b') p.2) ?_ ?_⟩
  · simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  · simp only [e, e', Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem v958648 (pd : v499387) (pm : w508730) (w824638 : w232284) (m0 : v132643) : w516496 := fun D D' C C' => by
  obtain ⟨E, e, h⟩ := pd D D'
  obtain ⟨P, i⟩ := pm D D' E e h (w964141 C) (w964141 C')
  refine ⟨E, e, P, h, i, fun M σ z z' w p d m W => ?_⟩
  have k := w824638 D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨x, y, u, x', y', v, a, b, -, -, c⟩ := (i _ _ _ _).1 m
  obtain ⟨A, -, a'⟩ := C.lin M σ x y u p d a
  obtain ⟨B, -, b'⟩ := C'.lin M σ x' y' v p d b
  rw [k, k]
  refine w871627 (σ := σ) (of fun p q => A p.1 q.1 * B p.2 q.2) (fun s t r =>
    ⟨(P.wf _ _ _ _ r.choose_spec.1).1, (P.wf _ _ _ _ r.choose_spec.1).2.1, ?_⟩) (w640732 m0 m p d)
  obtain ⟨s, s', rfl⟩ := w738141 e s
  obtain ⟨t, t', rfl⟩ := w738141 e t
  obtain ⟨⟨u', r1, r2⟩, v', w080042, w773159⟩ := w178668 i p (c M p) r
  rw [w829196, w829196]
  exact w357994 ((a' s (C.wf _ _ _ _ r1).1).2 t u' r1 r2) ((b' s' (C'.wf _ _ _ _ w080042).1).2 t' v' w080042 w773159)

end w581521.w234091.v747052
