import P.M06824
import P.M74354
set_option autoImplicit false

namespace w208684.w068270
open Classical
noncomputable section
variable {σ : Type} {w901829 : σ → Type} [∀ s, Nonempty (w901829 s)]

def v600458 {s : σ} (a : w901829 s) : ∀ s, w901829 s := Function.update (fun _ => Classical.ofNonempty) s a
theorem w336053 {s : σ} (a : w901829 s) : v600458 a s = a := Function.update_self _ _ _
def w427920 {s : σ} (F : (ℕ → ∀ s, w901829 s) → w901829 s) : w886607 (∀ s, w901829 s) := (fun w => v600458 (F w), fun _ _ => True)
omit [∀ s, Nonempty (w901829 s)] in
def w810203 {a b : σ} (r : w901829 a → w901829 b → Prop) : w886607 (∀ s, w901829 s) := (fun w => w 0, fun u v => r (u a) (v b))
theorem w644068 {D : ℕ → w886607 (∀ s, w901829 s)} {c : ℕ} {s : σ} {F : (ℕ → ∀ s, w901829 s) → w901829 s} (h : D c = w427920 F) (B) (e : ℕ) :
    val D B (v401834 c e) s = F fun i => val D B (v201439 e i) := (congrFun (w643100 h B e) s).trans (w336053 _)
def v888235 (M : w386868 w901829) : ∀ Γ : List σ, (ℕ → ∀ s, M.T s) → w579524 M Γ
  | [], _ => ()
  | s :: Γ, w => (w 0 s, v888235 M Γ fun i => w (i + 1))
def v355344 (c : w886607 (∀ s, w901829 s) → ℕ) (s : σ) : ℕ := c (w810203 fun x y : w901829 s => x = y)
def w009043 {a b s : σ} (f : w901829 a → w901829 b → w901829 s) : w886607 (∀ s, w901829 s) := w427920 fun w => f (w 0 a) (w 1 b)
def w353326 (n x y : ℕ) : ℕ := v401834 n (Nat.pair x (Nat.pair y 0))
theorem w469939 {D : ℕ → w886607 (∀ s, w901829 s)} {c : ℕ} {a b s : σ} {f : w901829 a → w901829 b → w901829 s} (h : D c = w009043 f) (B) (x y : ℕ) :
    val D B (w353326 c x y) s = f (val D B x a) (val D B y b) := (w644068 h B _).trans (by simp)
def w558391 (c : w886607 (∀ s, w901829 s) → ℕ) (t : ℕ → Prop) : w386868 w901829 where
  T s := Quot fun x y => t (w409583 (v355344 c s) x y)
  ap f x y := Quot.mk _ (w353326 (c (w009043 f)) x.out y.out)
  w130284 a := Quot.mk _ (v401834 (c (w427920 fun _ => a)) 0)
  w072722 r x y := t (w409583 (c (w810203 r)) x.out y.out)
def mk (c : w886607 (∀ s, w901829 s) → ℕ) (t : ℕ → Prop) (x : ℕ) (s : σ) : (w558391 c t).T s := Quot.mk _ x
def w926895 (c : w886607 (∀ s, w901829 s) → ℕ) (t : ℕ → Prop) (Γ : List σ) (e : ℕ) : w579524 (w558391 c t) Γ := v888235 _ Γ fun i => mk c t (v201439 e i)
def w465394 (D : ℕ → w886607 (∀ s, w901829 s)) (B : ∀ s, w901829 s) (Γ : List σ) (e : ℕ) : w579524 (w492572 w901829) Γ :=
  v888235 (w492572 w901829) Γ fun i => val D B (v201439 e i)
theorem w804806 (c : w886607 (∀ s, w901829 s) → ℕ) (t) (s Γ) (x e : ℕ) : w926895 c t (s :: Γ) (Nat.pair x e) = (mk c t x s, w926895 c t Γ e) := by
  show (mk c t (v201439 (Nat.pair x e) 0) s, w926895 c t Γ (Nat.pair x e).unpair.2) = _
  rw [w021660, Nat.unpair_pair]
omit [∀ s, Nonempty (w901829 s)] in
theorem w171459 (D : ℕ → w886607 (∀ s, w901829 s)) (B) (s Γ) (x e : ℕ) : w465394 D B (s :: Γ) (Nat.pair x e) = (val D B x s, w465394 D B Γ e) := by
  show (val D B (v201439 (Nat.pair x e) 0) s, w465394 D B Γ (Nat.pair x e).unpair.2) = _
  rw [w021660, Nat.unpair_pair]

omit [∀ s, Nonempty (w901829 s)] in
theorem w997771 (s : σ) : v364617 (U := ∀ s, w901829 s) (fun _ _ => True) fun c D B => ∀ x y, w098801 D B (w409583 (v355344 c s) x y) ↔ val D B x s = val D B y s :=
  (v364617.sym _).mono (fun _ _ h => h) fun _ _ B h => w017496 h B

theorem w318332 {a b s : σ} (f : w901829 a → w901829 b → w901829 s) :
    v364617 (fun c t => ∀ x y, (w558391 c t).ap f (mk c t x a) (mk c t y b) = mk c t (w353326 (c (w009043 f)) x y) s)
      fun c D B => ∀ x y, val D B (w353326 (c (w009043 f)) x y) s = f (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Primrec fun e => w353326 n (v201439 e i) (v201439 e j) := fun n i j => w808702 n (w812418 (w959530 i) (w959530 j))
  refine ((((v364617.sym (w009043 f)).v873474 ((w997771 a).v873474 ((w997771 b).v873474 (w997771 s)))).w273546
    (fun c => (w767388.w409583 (v355344 c a) (w959530 0) (w959530 1)).v817128 (w767388.w409583 (v355344 c s) (p (c (w009043 f)) 0 2) (p (c (w009043 f)) 1 2)))
    fun c D B h e k => ?_).w273546
    (fun c => (w767388.w409583 (v355344 c b) (w959530 0) (w959530 1)).v817128 (w767388.w409583 (v355344 c s) (p (c (w009043 f)) 2 0) (p (c (w009043 f)) 2 1)))
    fun c D B h e k => ?_).mono (fun c t h x y => ?_) fun c D B h => w469939 h.1 B
  · exact (h.2.2.2 _ _).2 (by rw [w469939 h.1, w469939 h.1, (h.2.1 _ _).1 k])
  · exact (h.2.2.2 _ _).2 (by rw [w469939 h.1, w469939 h.1, (h.2.2.1 _ _).1 k])
  · have h1 := w520595 (A := fun x x' y => t (w409583 (v355344 c a) x x') → t (w409583 (v355344 c s) (w353326 (c (w009043 f)) x y) (w353326 (c (w009043 f)) x' y))) h.1.2
    have h2 := w520595 (A := fun y y' x => t (w409583 (v355344 c b) y y') → t (w409583 (v355344 c s) (w353326 (c (w009043 f)) x y) (w353326 (c (w009043 f)) x y'))) h.2
    exact (w108625 (fun x => mk c t (w353326 (c (w009043 f)) x (Quot.out (mk c t y b))) s) (fun x x' k => Quot.sound (h1 x x' _ k)) x).trans
      (w108625 (fun y => mk c t (w353326 (c (w009043 f)) x y) s) (fun y y' k => Quot.sound (h2 y y' x k)) y)

theorem w002127 {a b : σ} (r : w901829 a → w901829 b → Prop) :
    v364617 (fun c t => ∀ x y, (w558391 c t).w072722 r (mk c t x a) (mk c t y b) ↔ t (w409583 (c (w810203 r)) x y))
      fun c D B => ∀ x y, w098801 D B (w409583 (c (w810203 r)) x y) ↔ r (val D B x a) (val D B y b) := by
  have p : ∀ n i j, w767388 fun e t => t (w409583 n (v201439 e i) (v201439 e j)) := fun n i j => .w409583 n (w959530 i) (w959530 j)
  have q : v364617 (U := ∀ s, w901829 s) (fun _ _ => True) fun c D B => ∀ x y, w098801 D B (w409583 (c (w810203 r)) x y) ↔ r (val D B x a) (val D B y b) :=
    (v364617.sym _).mono (fun _ _ h => h) fun _ _ B h => w017496 h B
  refine (((q.v873474 ((w997771 a).v873474 (w997771 b))).w273546
    (fun c => (p (v355344 c a) 0 1).v817128 ((p (c (w810203 r)) 0 2).iff (p (c (w810203 r)) 1 2))) fun c D B h e k => ?_).w273546
    (fun c => (p (v355344 c b) 0 1).v817128 ((p (c (w810203 r)) 2 0).iff (p (c (w810203 r)) 2 1))) fun c D B h e k => ?_).mono
    (fun c t h x y => ?_) fun c D B h => h.1
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.1 _ _).1 k]) (h.1 _ _).symm)
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.2 _ _).1 k]) (h.1 _ _).symm)
  · have h1 := w520595 (A := fun x x' y => t (w409583 (v355344 c a) x x') → (t (w409583 (c (w810203 r)) x y) ↔ t (w409583 (c (w810203 r)) x' y))) h.1.2
    have h2 := w520595 (A := fun y y' x => t (w409583 (v355344 c b) y y') → (t (w409583 (c (w810203 r)) x y) ↔ t (w409583 (c (w810203 r)) x y'))) h.2
    exact iff_of_eq ((w108625 (fun x => t (w409583 (c (w810203 r)) x (Quot.out (mk c t y b)))) (fun x x' k => propext (h1 x x' _ k)) x).trans
      (w108625 (fun y => t (w409583 (c (w810203 r)) x y)) (fun y y' k => propext (h2 y y' x k)) y))

theorem w062164 (s : σ) : v364617 (U := ∀ s, w901829 s) (fun c t => ∀ x y, mk c t x s = mk c t y s ↔ t (w409583 (v355344 c s) x y))
    fun c D B => ∀ x y, w098801 D B (w409583 (v355344 c s) x y) ↔ val D B x s = val D B y s :=
  ((w002127 fun x y : w901829 s => x = y).w273546 (fun c => w767388.w409583 (v355344 c s) .id .id) fun _ _ _ h _ => (h _ _).2 rfl).mono
    (fun _ _ h x y => ⟨fun e => (h.1 x y).1 (by rw [e]; exact (h.1 y y).2 (h.2 y)), fun k => Quot.sound k⟩) fun _ _ _ h => h

theorem w141428 {s : σ} (a : w901829 s) : v364617 (U := ∀ s, w901829 s) (fun _ _ => True) fun c D B => val D B (v401834 (c (w427920 fun _ => a)) 0) s = a :=
  (v364617.sym _).mono (fun _ _ h => h) fun _ _ B h => w644068 h B 0

theorem w929353 {Γ : List σ} {s : σ} {τ : ∀ M : w386868 w901829, w579524 M Γ → M.T s} (h : w193074 Γ s τ) : ∃ f : (w886607 (∀ s, w901829 s) → ℕ) → ℕ → ℕ,
    (∀ c, Primrec (f c)) ∧ v364617 (fun c t => ∀ e, τ (w558391 c t) (w926895 c t Γ e) = mk c t (f c e) s)
      fun c D B => ∀ e, τ (w492572 w901829) (w465394 D B Γ e) = val D B (f c e) s := by
  induction h with
  | hd Γ s => exact ⟨fun _ e => v201439 e 0, fun _ => w959530 0, .triv (fun _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  | w344057 s' _ ih =>
    obtain ⟨f, a, b⟩ := ih
    exact ⟨fun c e => f c e.unpair.2, fun c => (a c).comp w808653,
      b.mono (fun _ _ h e => h e.unpair.2) fun _ _ _ h e => h e.unpair.2⟩
  | w130284 Γ s a => exact ⟨fun c _ => v401834 (c (w427920 fun _ => a)) 0, fun _ => .const _,
      (w141428 a).mono (fun _ _ _ _ => rfl) fun _ _ _ h _ => h.symm⟩
  | ap g _ _ ih ih' =>
    obtain ⟨f, a, b⟩ := ih
    obtain ⟨f', a', b'⟩ := ih'
    exact ⟨fun c e => w353326 (c (w009043 g)) (f c e) (f' c e), fun c => w808702 _ (w812418 (a c) (a' c)),
      ((b.v873474 b').v873474 (w318332 g)).mono (fun c t h e => (congrArg₂ ((w558391 c t).ap g) (h.1.1 e) (h.1.2 e)).trans (h.2 _ _))
        fun _ _ _ h e => (congrArg₂ g (h.1.1 e) (h.1.2 e)).trans (h.2 _ _).symm⟩

theorem w249550 {Γ : List σ} {φ : ∀ M : w386868 w901829, w579524 M Γ → Prop} (h : w418122 Γ φ) : ∃ P : (w886607 (∀ s, w901829 s) → ℕ) → ℕ → (ℕ → Prop) → Prop,
    (∀ c, w767388 (P c)) ∧ v364617 (fun c t => ∀ e, φ (w558391 c t) (w926895 c t Γ e) ↔ P c e t)
      fun c D B => ∀ e, φ (w492572 w901829) (w465394 D B Γ e) ↔ P c e (w098801 D B) := by
  induction h with
  | @eq Γ s _ _ h h' =>
    obtain ⟨f, a, b⟩ := w929353 h
    obtain ⟨f', a', b'⟩ := w929353 h'
    exact ⟨fun c e t => t (w409583 (v355344 c s) (f c e) (f' c e)), fun c => .w409583 _ (a c) (a' c),
      ((b.v873474 b').v873474 (w062164 s)).mono (fun c t h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | w072722 r h h' =>
    obtain ⟨f, a, b⟩ := w929353 h
    obtain ⟨f', a', b'⟩ := w929353 h'
    exact ⟨fun c e t => t (w409583 (c (w810203 r)) (f c e) (f' c e)), fun c => .w409583 _ (a c) (a' c),
      ((b.v873474 b').v873474 (w002127 r)).mono
        (fun c t h e => (iff_of_eq (congrArg₂ ((w558391 c t).w072722 r) (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ r (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | not _ ih =>
    obtain ⟨P, a, b⟩ := ih
    exact ⟨fun c e t => ¬ P c e t, fun c => (a c).v560486, b.mono (fun _ _ h e => not_congr (h e)) fun _ _ _ h e => not_congr (h e)⟩
  | and _ _ ih ih' =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨P', a', b'⟩ := ih'
    exact ⟨fun c e t => P c e t ∧ P' c e t, fun c => (a c).v873474 (a' c),
      (b.v873474 b').mono (fun _ _ h e => and_congr (h.1 e) (h.2 e)) fun _ _ _ h e => and_congr (h.1 e) (h.2 e)⟩
  | @all Γ s φ _ ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨F, hF⟩ : ∃ F : (ℕ → ∀ s, w901829 s) → w901829 s, ∀ w, φ (w492572 w901829) (F w, v888235 (w492572 w901829) Γ w) → ∀ x : w901829 s, φ (w492572 w901829) (x, v888235 (w492572 w901829) Γ w) :=
      ⟨fun w => epsilon fun x : w901829 s => ¬ φ (w492572 w901829) (x, v888235 (w492572 w901829) Γ w), fun w h x => by_contra fun n =>
        epsilon_spec (p := fun x : w901829 s => ¬ φ (w492572 w901829) (x, v888235 (w492572 w901829) Γ w)) ⟨x, n⟩ h⟩
    have g : ∀ c, w767388 fun e t => P c (Nat.pair (v401834 (c (w427920 F)) e) e) t := fun c =>
      (a c).comp (Primrec₂.natPair.comp (w808702 _ .id) .id)
    have k : ∀ c D B, ((∀ e, φ (w492572 w901829) (w465394 D B (s :: Γ) e) ↔ P c e (w098801 D B)) ∧ D (c (w427920 F)) = w427920 F) →
        ∀ e, (∀ x : w901829 s, φ (w492572 w901829) (x, w465394 D B Γ e)) ↔ P c (Nat.pair (v401834 (c (w427920 F)) e) e) (w098801 D B) := fun c D B h e => by
      rw [← h.1, w171459, w644068 h.2]
      exact ⟨fun h => h _, hF _⟩
    refine ⟨_, g, ((b.v873474 (v364617.sym (w427920 F))).w273546 (fun c => ((g c).comp w808653).v817128 (a c))
      fun c D B h e m => (h.1 e).1 ((k c D B h _).2 m _)).mono (fun c t h e => ⟨fun m => (h.1.1 _).1 ?_, fun m x => ?_⟩) k⟩
    · rw [w804806]; exact m _
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x
      have := (h.1.1 _).2 (h.2 (Nat.pair x e) (by rw [Nat.unpair_pair]; exact m))
      rw [w804806] at this
      exact this
end
end w208684.w068270

namespace w208684
open w068270
theorem w877478 : w968754 := by
  rintro σ w901829 _ n z sc lt w757149 ⟨φ, hφ, h0, H⟩
  obtain ⟨P, a, b⟩ := w249550 hφ
  obtain ⟨c, D, A, g, h1, h2⟩ := ((b.v873474 ((w318332 sc).v873474 (w141428 z))).v873474 ((w002127 lt).v873474 (w002127 w757149))).v651521
  let nm : ℕ → ℕ := fun k => (fun x => w353326 (c (w009043 sc)) x x)^[k] (v401834 (c (w427920 fun _ => z)) 0)
  have w153357 : Primrec nm := Primrec.nat_iterate (h := fun (_ : ℕ) x => w353326 (c (w009043 sc)) x x) .id (.const _)
    ((w808702 _ (w812418 .id .id)).comp .snd)
  obtain ⟨G, hG, h⟩ := (((g.comp w808653).v873474 ((a c).comp (.const 0))).v873474 ((w767388.w409583 (c (w810203 lt)) (w153357.comp w808653) (.const 0)).v873474
    (w767388.w409583 (c (w810203 w757149)) (w153357.comp (w959530 0)) (.const 0)))).v547797 fun k t => by
      by_contra w713276
      simp only [not_exists, not_not, Nat.unpair_pair, w021660] at w713276
      obtain ⟨⟨r1, r2, -⟩, w080042, w773159⟩ := h1 t fun e => (w713276 e).1.1
      have e : ∀ j, (w558391 c t).v952775 z sc j = mk c t (nm j) n := fun j =>
        ((show Function.Semiconj (fun x => mk c t x n) (fun x => w353326 (c (w009043 sc)) x x) fun x => (w558391 c t).ap sc x x from
          fun x => (r2 x x).symm).iterate_right j _).symm
      refine H (w558391 c t) ((r1 0).2 (w713276 0).1.2) k (mk c t 0 n) (fun j => ?_) ?_
      · rw [e]; exact (w080042 _ _).2 (w713276 j).2.1
      · rw [e]; exact (w773159 _ _).2 (w713276 0).2.2
  refine ⟨G, hG, fun k B hB hb => ?_⟩
  obtain ⟨j, hj, hn⟩ := h k (w098801 D (v600458 B))
  obtain ⟨w575353, ⟨r1, r2, w126696⟩, w080042, w773159⟩ := h2 (v600458 B)
  have e : ∀ j, val D (v600458 B) (nm j) n = (w492572 w901829).v952775 z sc j := fun j =>
    ((show Function.Semiconj (fun x => val D (v600458 B) x n) (fun x => w353326 (c (w009043 sc)) x x) fun x => sc x x from
      fun x => r2 x x).iterate_right j _).trans (congrArg (fun x => sc x x)^[j] w126696)
  simp only [Nat.unpair_pair, w021660] at hn
  refine hn ⟨⟨w575353 j, (r1 0).1 h0⟩, (w080042 _ _).2 ?_, (w773159 _ _).2 ?_⟩
  · rw [e, v767216, w336053]; exact hB j hj
  · rw [e, v767216, w336053]; exact hb
end w208684
