import P.M45289
import P.M36641

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial w419881.w688233 w419881.w351627 w341306.w618655 w341306.w618655.w935852
namespace w421781
abbrev v658437 (N p a : ℕ) : Type := Fin N × (Fin a → Fin p → Fin N)
section
variable {N p a : ℕ} {J : Type} (e : ℕ) (G : J → v288669 N ℂ) (q : v658437 N p a → v288669 N ℂ) (x : Fin N → ℂ) (w : Fin p × Fin N → ℂ)
def v992182 (u u' : v658437 N p a) : ℂ := x u'.1 ^ e * (∏ t, (Matrix.of fun i j => w (i, u'.2 t j)).det) * eval x (q u)
def w971503 : Prop := (∀ v : Fin p × J, ∑ m, eval x (pderiv m (G v.2)) * w (v.1, m) = 0) → ∀ v : v658437 N p a × v658437 N p a, v992182 e q x w v.1 v.2 = v992182 e q x w v.2 v.1
def w643057 : Prop := w300491 G x → (¬ ∀ u, eval x (q u) = 0) ∧ ∀ w, w971503 e G q x w
def w101995 (D : ℕ) : Prop := (∀ u, (q u).IsHomogeneous D) ∧ ∀ x, w643057 e G q x
end
theorem v599583 {N : ℕ} {J : Type} (n a b e : ℕ) (G : J → v288669 N ℂ) : w906825 n a b e G ↔
    ∃ q : v658437 N (n + 1) a → v288669 N ℂ, (∀ u, (q u).totalDegree ≤ e + a * (n + 1) + b) ∧ w101995 e G q (e + a * (n + 1) + b) :=
  ⟨fun ⟨γ, h1, h2⟩ => ⟨fun u => γ u.1 u.2, fun _ => (h1 _ _).totalDegree_le, fun _ => h1 _ _, fun x p => ⟨fun z => (h2 x p).1.elim fun l ⟨S, s⟩ => s (z (l, S)),
    fun w t v => (h2 x p).2 (fun i m => w (i, m)) (fun i j => t (i, j)) v.1.1 v.2.1 v.1.2 v.2.2⟩⟩,
  fun ⟨q, _, h1, h2⟩ => ⟨fun l S => q (l, S), fun _ _ => h1 _, fun x p => ⟨(not_forall.1 (h2 x p).1).elim fun u s => ⟨u.1, u.2, s⟩,
    fun w t l l' S S' => (h2 x p).2 (fun u => w u.1 u.2) (fun u => t u.1 u.2) ((l, S), (l', S'))⟩⟩⟩
structure w947202 (Γ : w632472) {J : Γ.α → Type} [∀ z, w707904 (J z)] {N p a : Γ.α → ℕ} (e : Γ.α → ℕ) (G : ∀ z, J z → v288669 (N z) ℂ) (q : ∀ z, v658437 (N z) (p z) (a z) → v288669 (N z) ℂ) : Prop where
  t : w568236 Γ J
  N : w417231 Γ N
  p : w417231 Γ p
  a : w417231 Γ a
  e : w417231 Γ e
  G : w727035 Γ G
  q : w727035 Γ q
variable (K : w032377) (M : w803312) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, w707904 (J z)] {N p a e : Γ.α → ℕ} {G : ∀ z, J z → v288669 (N z) ℂ}
  {q : ∀ z, v658437 (N z) (p z) (a z) → v288669 (N z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {w : ∀ z, Fin (p z) × Fin (N z) → ℂ}
include K
theorem w687089 (m : v838904 Γ Δ σ) (h : w727035 Γ G) {j : ∀ b, J (σ b)} (hj : w063846 Δ j) : w309431 Δ fun b => G (σ b) (j b) := (w462872 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem w689558 (m : v838904 Γ Δ σ) (h : w727035 Γ G) : w727035 Δ fun b => G (σ b) := (w687089 K (w871141 K m (v653153 K Δ fun b => J (σ b))) h (v933449 K Δ fun b => J (σ b)) :)
theorem w289013 (h : w727035 Γ G) {j : ∀ b, J b} (hj : w063846 Γ j) : w309431 Γ fun b => G b (j b) := (w687089 K (K.mor Γ J).1 h hj :)
theorem w214311 (hN : w417231 Γ N) (hp : w417231 Γ p) (ha : w417231 Γ a) : w568236 Γ fun z => v658437 (N z) (p z) (a z) := w917920 K (w616670 K hN) (w354098 K (w354098 K (w616670 K hN) hp) ha)
theorem w947202.v024928 (h : w947202 Γ e G q) (m : v838904 Γ Δ σ) : w947202 Δ (fun b => e (σ b)) (fun b => G (σ b)) fun b => q (σ b) :=
  ⟨w864074 K m h.t, w408590 K m h.N, w408590 K m h.p, w408590 K m h.a, w408590 K m h.e, (w689558 K m h.G :), (w689558 K m h.q :)⟩
theorem v075571 (h : w947202 Γ e G q) (hx : w295602 Γ x) (hw : w295602 Γ w) {v : ∀ z, Fin (p z) × J z} (w573381 : w063846 Γ v) : w418122 Γ fun z => ∑ m, eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m) = 0 := by
  have g : w309431 Γ fun z => G z (v z).2 := w289013 K h.G (w714907 K w573381).2
  have r : w295602 Γ fun z m => w z ((v z).1, m) := w834566 K hw (w714907 K w573381).1
  have s : w295602 Γ fun z m => eval (x z) (pderiv m (G z (v z).2)) := w909490 K fun _ _ m _ hi => by
    have y := w616670 K (w408590 K m h.N)
    have g' := w462872 K m g
    have x' := w119351 K m hx
    have d := w590837 K y g' hi
    exact (w130823 K y d x' :)
  exact eq K (K.w780666.2.2.2 Γ _ (w616670 K h.N) (fun z m => eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m)) (v665522 K s r)).1 (v356603 K Γ)
include M
theorem w966280 (hp : w417231 Γ p) (hw : w295602 Γ w) {S : ∀ z, Fin (p z) → Fin (N z)} (hS : w063846 Γ S) : w193074 Γ fun z => (Matrix.of fun i j => w z (i, S z j)).det :=
  M.2.2.2 Γ p (fun z u => w z (u.1, S z u.2)) hp (w909490 K fun _ _ m _ hu => (w191004 K m hw (w237790 K (w714907 K hu).1 (v696560 K (w184345 K m hS) (w714907 K hu).2)) :))
theorem sd (h : w947202 Γ e G q) (hx : w295602 Γ x) (hw : w295602 Γ w) {u u' : ∀ z, v658437 (N z) (p z) (a z)} (hu : w063846 Γ u) (hu' : w063846 Γ u') : w193074 Γ fun z => v992182 (e z) (q z) (x z) (w z) (u z) (u' z) := by
  have r : w063846 Γ fun z => (u' z).2 := (w714907 K hu').2
  have s : w295602 Γ fun z t => (Matrix.of fun i j => w z (i, (u' z).2 t j)).det := w909490 K fun _ _ m _ ht => (w966280 K M (w408590 K m h.p) (w119351 K m hw) (v696560 K (w184345 K m r) ht) :)
  exact v665522 K (v665522 K (w857491 K (w156992 K hx (w714907 K hu').1) h.e) (K.w780666.2.2.2 Γ _ (w616670 K h.a) _ s).2.1) (w130823 K (w616670 K h.N) (w289013 K h.q hu) hx)
variable [∀ z, Fintype (J z)]
theorem w747348 (h : w947202 Γ e G q) (hx : w295602 Γ x) (hw : w295602 Γ w) : w418122 Γ fun z => w971503 (e z) (G z) (q z) (x z) (w z) := by
  have y := w214311 K h.N h.p h.a
  have s : w418122 Γ fun z => ∀ v : Fin (p z) × J z, ∑ m, eval (x z) (pderiv m (G z v.2)) * w z (v.1, m) = 0 :=
    w465623 K (w917920 K (w616670 K h.p) h.t) fun _ _ m _ w573381 => (v075571 K (h.v024928 K m) (w119351 K m hx) (w119351 K m hw) w573381 :)
  have r : w418122 Γ fun z => ∀ v : v658437 (N z) (p z) (a z) × v658437 (N z) (p z) (a z), v992182 (e z) (q z) (x z) (w z) v.1 v.2 = v992182 (e z) (q z) (x z) (w z) v.2 v.1 :=
    w465623 K (w917920 K y y) fun _ _ m _ w573381 => (eq K (sd K M (h.v024928 K m) (w119351 K m hx) (w119351 K m hw) (w714907 K w573381).1 (w714907 K w573381).2)
      (sd K M (h.v024928 K m) (w119351 K m hx) (w119351 K m hw) (w714907 K w573381).2 (w714907 K w573381).1) :)
  exact v825352 K s r
theorem w583709 (pf : w813794) (h : w947202 Γ e G q) (hx : w295602 Γ x) : w418122 Γ fun z => w643057 (e z) (G z) (q z) (x z) := by
  have s : w418122 Γ fun z => ∀ u, eval (x z) (q z u) = 0 :=
    w465623 K (w214311 K h.N h.p h.a) fun Δ _ m _ hu => (eq K (w130823 K (w616670 K (w408590 K m h.N)) (w687089 K m h.q hu) (w119351 K m hx)) (v356603 K Δ) :)
  have r : w418122 Γ fun z => ∀ w, w971503 (e z) (G z) (q z) (x z) w := w691979 K (w917920 K (w616670 K h.p) (w616670 K h.N)) fun _ _ m _ hw => (w747348 K M (h.v024928 K m) (w119351 K m hx) hw :)
  have c : w418122 Γ fun z => w300491 (G z) (x z) := v509008 K (w616670 K h.N) (S := fun z => {x | w300491 (G z) x}) (pf.2 Γ J h.t N G h.N h.G).1 hx
  exact v825352 K c (w464246 K (v713283 K s) r)
theorem w462446 (w187845 : w484239) (pf : w813794) (h : w947202 Γ e G q) {D : Γ.α → ℕ} (hD : w417231 Γ D) : w418122 Γ fun z => w101995 (e z) (G z) (q z) (D z) := by
  have s : w418122 Γ fun z => ∀ u, (q z u).IsHomogeneous (D z) := w465623 K (w214311 K h.N h.p h.a) fun Δ _ m _ hu =>
    have k := w187845.1 Δ _ (w616670 K (w408590 K m h.N))
    ((k.2 _ _ _ (k.1 (fun _ _ => 0) (v356603 K _)) (w687089 K m h.q hu) (w408590 K m hD)).2.2.1 :)
  have r : w418122 Γ fun z => ∀ x, w643057 (e z) (G z) (q z) x := w691979 K (w616670 K h.N) fun _ _ m _ hx => (w583709 K M pf (h.v024928 K m) hx :)
  exact w464246 K s r
end w421781
open w421781 in
theorem w018312 : w806945 → w484239 → w813794 → w276865 := fun f w187845 pf Γ J _ _ t N G hN hG n a b e hn ha hb he => by
  have K := f.tow032377
  have hp : w417231 Γ fun z => n z + 1 := w317951 K hn (w220534 1)
  have hD : w417231 Γ fun z => e z + a z * (n z + 1) + b z := w317951 K (w317951 K he (w898308 K ha hp)) hb
  exact v694194 (w187845.2.2 Γ _ (w214311 K hN hp ha) N _ (fun z q => w101995 (e z) (G z) q (e z + a z * (n z + 1) + b z)) hN hD fun _ _ q m hq =>
    (w462446 K f.more w187845 pf ⟨w864074 K m t, w408590 K m hN, w408590 K m hp, w408590 K m ha, w408590 K m he, (w689558 K m hG :), hq⟩ (w408590 K m hD) :)) fun z => v599583 _ _ _ _ _
end w675311.E
