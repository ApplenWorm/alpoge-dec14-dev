import P.M09621
set_option autoImplicit false
noncomputable section
namespace w341306.w618655.w963808
open MvPolynomial w419881.w688233
variable {Γ Δ Θ : w632472} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {N : Γ.α → ℕ}
theorem v694194 (h : w418122 Γ P) (e : ∀ a, P a ↔ Q a) : w418122 Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem w220534 (c : ℕ) : w417231 Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem w579685 (h : w417231 Γ N) : w417231 Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : w032377)
include K
theorem o153732 (h : w418122 Γ P) : w418122 Γ fun a => ¬ P a := (K.w710044.1 Γ P P h).1
theorem w464246 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ∧ Q a := (K.w710044.1 Γ P Q h).2 h'
theorem v825352 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a → Q a := v694194 (o153732 K (w464246 K h (o153732 K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : w417231 Γ N) (h' : w417231 Γ M) : w418122 Γ fun a => N a ≤ M a := K.w710044.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem v482476 : w568236 Γ fun _ => Unit := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem v688623 (h : w417231 Γ N) : w568236 Γ fun a => Fin (N a + 1) := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (w579685 h)
theorem w942729 (h : w568236 Γ ι) (h' : w568236 Γ κ) : w568236 Γ fun a => ι a ⊕ κ a := (((K.w698839 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem m768693 : v838904 Γ (Γ.w899098 ι) Sigma.fst := (K.mor Γ ι).2.1
theorem v481252 : v838904 Γ (Γ.w427383 ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem w340883 : w295602 (Γ.w427383 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem v879687 (m : v838904 Γ Δ σ) (m' : v838904 Δ Θ τ) : v838904 Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem w590779 (m : v838904 Γ Δ σ) (h : w418122 Γ P) : w418122 Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem v401834 (m : v838904 Γ Δ σ) {F : Γ.α → ℂ} (h : w193074 Γ F) : w193074 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem v685860 (m : v838904 Γ Δ σ) (h : w568236 Γ ι) : w568236 Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem w408590 (m : v838904 Γ Δ σ) (h : w417231 Γ N) : w417231 Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem w978985 (m : v838904 Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : w309431 Γ A) : w309431 Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem w899098 (m : v838904 Γ Δ σ) {v : ∀ b, ι (σ b)} (h : w063846 Δ v) : v838904 (Γ.w899098 ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem v512875 (m : v838904 Γ Δ σ) (h : v568754 Γ S) : v568754 Δ fun b => S (σ b) := w590779 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem w427383 (m : v838904 Γ Δ σ) (h : w295602 Γ x) : w295602 Δ fun b => x (σ b) :=
  v401834 K (w899098 K (v879687 K m (m768693 K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem w161593 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : w295602 Γ p) : w295602 Γ fun a => p a ∘ .inl :=
  v401834 K (w899098 K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := ι))
    ((K.w698839 (Γ.w899098 ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem v958399 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : w295602 Γ p) : w295602 Γ fun a => p a ∘ .inr :=
  v401834 K (w899098 K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := κ))
    ((K.w698839 (Γ.w899098 κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem w317680 {F : Γ.α → ℂ} (h : w193074 Γ F) : w418122 Γ fun a => F a = 0 :=
  v694194 (K.w780666.1 Γ _ _ h (K.w780666.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem v599770 {R : ∀ a, (ι a → ℂ) → Prop} (h : w418122 (Γ.w427383 ι) fun z => R z.1 z.2) : w418122 Γ fun a => ∀ x, R a x := ((K.w710044.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : w418122 (Γ.w427383 ι) fun z => R z.1 z.2) : w418122 Γ fun a => ∃ x, R a x :=
  v694194 (o153732 K (v599770 K t (R := fun a x => ¬ R a x) (o153732 K h))) fun _ => not_forall_not
theorem w470490 (h : v568754 Γ S) (v : w295602 Γ x) : w418122 Γ fun a => x a ∈ S a := ((K.w710044.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem w341183 (h : w295602 Γ x) (h' : w295602 Γ y) : w418122 Γ fun a => x a = y a :=
  v694194 ((K.w710044.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.w780666.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : v568754 Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  o153732 K (v694194 ((K.w710044.2.2 (Γ.w427383 ι) _ (v685860 K (v481252 K) t)).1 (fun z i => z.2 i = 0) (w317680 K (w340883 K))) fun _ => funext_iff.symm)
theorem w582664 (h : v568754 Γ S) (h' : v568754 Γ T) : w418122 Γ fun a => S a ⊆ T a := v599770 K t (R := fun a x => x ∈ S a → x ∈ T a) (v825352 K h h')
theorem w302158 (h : v568754 Γ S) (h' : v568754 Γ T) : w418122 Γ fun a => S a = T a := v694194 (w464246 K (w582664 K t h h') (w582664 K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem v602622 {z : ∀ a, κ a → ℂ} (h : w295602 Γ x) (h' : w295602 Γ z) : w295602 Γ fun a => Sum.elim (x a) (z a) := (K.w780666.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem w583643 [∀ a, Fintype (κ a)] (t' : w568236 Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : v568754 Γ S) (v : w295602 (Γ.w427383 ι) fun z => φ z.1 z.2) :
    v568754 Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.w427383 κ) (v685860 K (v481252 K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (w464246 K (v512875 K (v481252 K) h)
    (w341183 K (v685860 K (v879687 K (v481252 K) (v481252 K)) t') (w427383 K ((K.mor Γ ι).2.2.2.2.2 (Γ.w427383 κ) _ (v481252 K)).2.2.1 v) (w427383 K (v481252 K) (w340883 K))))
end w341306.w618655.w963808

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace w341306.w618655.w963808
open MvPolynomial w419881.w688233
variable {Γ Δ : w632472} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {n u : Γ.α → ℕ} {F G : Γ.α → ℂ} {x : ∀ a, ι a → ℂ} {P Q : Γ.α → Prop}
def w892880 (Γ : w632472) {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] (x : ∀ a, κ a → ι a → ℂ) : Prop := w295602 Γ fun a (p : κ a × ι a) => x a p.1 p.2
theorem w685942 {T : Type} [w707904 T] (i : T) : w063846 Γ (ι := fun _ => T) fun _ => i := ⟨fun _ => w707904.cd i, Primrec.const _, fun _ => rfl⟩
variable (K : w419881.w688233.w032377)
include K
theorem w677318 : v838904 Γ Γ fun a => a := (K.mor Γ fun _ => Unit).1
theorem w945577 : w063846 (Γ.w899098 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
theorem w479058 (m : v838904 Γ Δ σ) {v : ∀ a, ι a} (h : w063846 Γ v) : w063846 Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem w002448 (m : v838904 Γ Δ σ) (v : w295602 Γ x) {i : ∀ b, ι (σ b)} (h : w063846 Δ i) : w193074 Δ fun b => x (σ b) (i b) := v401834 K (w899098 K m h) v
theorem w820234 (v : w295602 Γ x) {i : ∀ a, ι a} (h : w063846 Γ i) : w193074 Γ fun a => x a (i a) := w002448 K (w677318 K) v h
theorem w869698 (h : w417231 Γ n) : w568236 Γ fun a => Fin (n a) := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 h
theorem w465199 (h : w568236 Γ ι) : w568236 Γ fun a => Option (ι a) := ((K.w698839 Γ ι ι fun _ => 0).2.2.1 h).1
theorem w785533 (h : w568236 Γ ι) (h' : w568236 Γ κ) : w568236 Γ fun a => ι a × κ a := (((K.w698839 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem w793956 (t : w568236 Γ ι) (h : w417231 Γ n) : w568236 Γ fun a => Fin (n a) → ι a := ((K.w698839 Γ ι ι n).2.2.1 t).2.1 h
theorem w899587 {v : ∀ a, Fin (n a)} : w063846 Γ v ↔ w417231 Γ fun a => (v a).1 := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v
theorem w718701 {v : ∀ a, ι a × κ a} : w063846 Γ v ↔ (w063846 Γ fun a => (v a).1) ∧ w063846 Γ fun a => (v a).2 := (K.w698839 Γ ι κ fun _ => 0).2.2.2.2.1 v
theorem v159405 {i : ∀ a, ι a} {j : ∀ a, κ a} (h : w063846 Γ i) (h' : w063846 Γ j) : w063846 Γ fun a => (i a, j a) := (w718701 K (v := fun a => (i a, j a))).2 ⟨h, h'⟩
theorem w607872 {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (h : w063846 Γ w) (h' : w063846 Γ i) : w063846 Γ fun a => w a (i a) :=
  (K.w698839 Γ ι ι n).2.2.2.2.2.1 w i h h'
theorem w579996 (h : w417231 Γ n) (h' : w417231 Γ u) : w417231 Γ fun a => n a + u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_add
theorem w308777 (h : w417231 Γ n) (h' : w417231 Γ u) : w417231 Γ fun a => n a * u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_mul
theorem w900923 (h : w417231 Γ n) (h' : w417231 Γ u) : w417231 Γ fun a => n a ^ u a := (K.num.1 Γ n u h h').2.1
theorem w465306 (h : w193074 Γ F) (h' : w193074 Γ G) : w418122 Γ fun a => F a = G a := (K.w780666.1 Γ F G h h').1
theorem w716089 (h : w193074 Γ F) (h' : w193074 Γ G) : w193074 Γ fun a => F a * G a := (K.w780666.1 Γ F G h h').2.2.1
theorem w829698 (h : w193074 Γ F) (h' : w417231 Γ n) : w193074 Γ fun a => F a ^ n a := (K.w780666.1 Γ F F h h).2.2.2.2.1 n h'
theorem w020200 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ∨ Q a := v694194 (v825352 K (o153732 K h) h') fun _ => or_iff_not_imp_left.symm
theorem w844329 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ↔ Q a := v694194 (w464246 K (v825352 K h h') (v825352 K h' h)) fun _ => iff_def.symm
theorem w574786 (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w193074 Δ fun b => x (σ b) (i b)) : w295602 Γ x := h _ _ (m768693 K) _ (w945577 K)
theorem w614195 {S : ∀ a, Set (ι a → ℂ)} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, w295602 Δ x → w418122 Δ fun b => x b ∈ S (σ b)) : v568754 Γ S :=
  h _ _ (v481252 K) _ (w340883 K)
theorem w843459 {x : ∀ a, κ a → ι a → ℂ} (m : v838904 Γ Δ σ) (h : w892880 Γ x) : w892880 Δ fun b => x (σ b) := by
  unfold w892880 at h ⊢
  exact (w427383 K m h :)
theorem w211175 {x : ∀ a, κ a → ι a → ℂ} (h : w892880 Γ x) {j : ∀ a, κ a} (hj : w063846 Γ j) : w295602 Γ fun a => x a (j a) := by
  unfold w892880 at h
  exact w574786 K (x := fun a => x a (j a)) fun _ _ m _ hi => (w002448 K m h (v159405 K (w479058 K m hj) hi) :)
theorem w111197 (hn : w417231 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ m, w417231 Δ m → w418122 Δ fun b => Φ (σ b) (m b)) : w418122 Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ _ (v482476 K) n hn).1 Φ (h _ _ (m768693 K) _ (w945577 K))
theorem w580957 {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ c, w193074 Δ c → w418122 Δ fun b => Φ (σ b) (c b)) : w418122 Γ fun a => ∃ c, Φ a c :=
  v694194 (ex K (v482476 K) (R := fun a x => Φ a (x ())) (h _ _ (v481252 K) _ (w002448 K (w677318 K) (w340883 K (Γ := Γ) (ι := fun _ => Unit)) (i := fun _ => ())
    ⟨fun _ => 0, Primrec.const 0, fun _ => rfl⟩ :)))
    fun _ => ⟨fun ⟨_, k⟩ => ⟨_, k⟩, fun ⟨c, k⟩ => ⟨fun _ => c, k⟩⟩
theorem w229634 {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ c, w193074 Δ c → w418122 Δ fun b => Φ (σ b) (c b)) : w418122 Γ fun a => ∀ c, Φ a c :=
  v694194 (o153732 K (w580957 K (Φ := fun a c => ¬ Φ a c) fun Δ σ m c hc => o153732 K (h Δ σ m c hc))) fun _ => not_exists_not
section
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem w405410 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w418122 Δ fun b => Φ (σ b) (i b)) : w418122 Γ fun a => ∀ i, Φ a i :=
  (K.w710044.2.2 Γ ι t).1 Φ (h _ _ (m768693 K) _ (w945577 K))
theorem w031658 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w418122 Δ fun b => Φ (σ b) (i b)) : w418122 Γ fun a => ∃ i, Φ a i :=
  v694194 (o153732 K (w405410 K t (Φ := fun a i => ¬ Φ a i) fun Δ σ m i hi => o153732 K (h Δ σ m i hi))) fun _ => not_forall_not
theorem w746138 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, w295602 Δ x → w418122 Δ fun b => Φ (σ b) (x b)) : w418122 Γ fun a => ∃ x, Φ a x :=
  ex K t (h _ _ (v481252 K) _ (w340883 K))
theorem w248713 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, w295602 Δ x → w418122 Δ fun b => Φ (σ b) (x b)) : w418122 Γ fun a => ∀ x, Φ a x :=
  v599770 K t (h _ _ (v481252 K) _ (w340883 K))
theorem w642934 {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w193074 Δ fun b => Φ (σ b) (i b)) : w193074 Γ fun a => ∑ i, Φ a i :=
  (K.w780666.2.2.2 Γ ι t Φ (w574786 K h)).1
theorem w830468 {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w193074 Δ fun b => Φ (σ b) (i b)) : w193074 Γ fun a => ∏ i, Φ a i :=
  (K.w780666.2.2.2 Γ ι t Φ (w574786 K h)).2.1
theorem w737743 {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, w295602 Δ x → w295602 Δ fun b => φ (σ b) (x b)) (hn : w417231 Γ n) (hx : w295602 Γ x) :
    w295602 Γ fun a => (φ a)^[n a] (x a) := (K.w780666.2.2.2 Γ ι t x hx).2.2.2.2.2 φ n (h _ _ (v481252 K) _ (w340883 K)) hn
theorem w215320 (hx : w295602 Γ x) : w418122 Γ fun a => x a = 0 :=
  v694194 (w405410 K t (Φ := fun a i => x a i = 0) fun _ _ m _ hi => (w317680 K (w002448 K m hx hi) :)) fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
theorem w323476 {y : ∀ a, ι a → ℂ} (hx : w295602 Γ x) (hy : w295602 Γ y) : w418122 Γ fun a => ∃ c : ℂ, y a = c • x a :=
  v694194 (w580957 K (Φ := fun a c => ∀ i, y a i = c * x a i) fun Δ σ m c hc =>
           w405410 K (v685860 K m t) (Φ := fun b i => y (σ b) i = c b * x (σ b) i) fun _ _ m' _ hi =>
             (w465306 K (w002448 K m' (w427383 K m hy) hi) (w716089 K (v401834 K m' hc) (w002448 K m' (w427383 K m hx) hi)) :))
    fun _ => exists_congr fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
variable [∀ a, Fintype (κ a)] (t' : w568236 Γ κ)
include t'
theorem w535879 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    w892880 Δ x → w418122 Δ fun b => Φ (σ b) (x b)) : w418122 Γ fun a => ∀ x, Φ a x :=
  v694194 (w248713 K (w785533 K t' t) (Φ := fun a y => Φ a fun j i => y (j, i)) fun Δ σ m y hy => h Δ σ m (fun b j i => y b (j, i)) hy)
    fun _ => ⟨fun H x => H fun p => x p.1 p.2, fun H _ => H _⟩
theorem w994915 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    w892880 Δ x → w418122 Δ fun b => Φ (σ b) (x b)) : w418122 Γ fun a => ∃ x, Φ a x :=
  v694194 (o153732 K (w535879 K t t' (Φ := fun a x => ¬ Φ a x) fun Δ σ m x hx => o153732 K (h Δ σ m x hx))) fun _ => not_forall_not
end
theorem w956659 (hn : w417231 Γ n) (hx : w295602 Γ x) {w : ∀ a, Fin (n a) → ι a} (hw : w063846 Γ w) : w193074 Γ fun a => ∏ i, x a (w a i) :=
  w830468 K (w869698 K hn) (Φ := fun a i => x a (w a i)) fun _ _ m _ hi => (w002448 K m hx (w607872 K (w479058 K m hw) hi) :)
theorem w434989 [∀ a, Fintype (ι a)] (t : w568236 Γ ι) (hn : w417231 Γ n) (hx : w295602 Γ x) {c : ∀ a, (Fin (n a) → ι a) → ℂ} (hc : w295602 Γ c) :
    w193074 Γ fun a => ∑ w, c a w * ∏ i, x a (w i) :=
  w642934 K (w793956 K t hn) (Φ := fun a w => c a w * ∏ i, x a (w i)) fun _ _ m _ hw => by
    have h1 := w002448 K m hc hw
    have h2 := w956659 K (w408590 K m hn) (w427383 K m hx) hw
    exact (w716089 K h1 h2 :)
theorem w660913 {g : ∀ a, ι a × κ a → ℂ} (v : w295602 Γ g) {i : ∀ a, ι a} (h : w063846 Γ i) : w295602 Γ fun a p => g a (i a, p) :=
  w211175 K (x := fun a i p => g a (i, p)) v h
end w341306.w618655.w963808
