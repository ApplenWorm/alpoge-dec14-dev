import P.M34988

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : w280684 D B T} {m : Fin 4} {w v : Valuation F Γ}
def v364617 (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := ∀ i, i ≠ m → w (u i) = n746359 w u
def w943200 (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := w (u m) < n746359 w u
def w265173 (u : Fin 4 → F) (w : Valuation F Γ) : Prop := ∀ i, w (u i) = n746359 w u
theorem w046069 (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem w806379 (w : Valuation F Γ) (u : Fin 4 → F) : w265173 u w ∨ ∃ m, w943200 u m w :=
  (Classical.em _).symm.imp (fun h i => le_antisymm (w046069 w u i) (le_of_not_gt fun z => h ⟨i, z⟩)) id
theorem w265173.v014755 (h : w265173 u w) (m : Fin 4) : v364617 u m w := fun i _ => h i
theorem w893465 (w : Valuation F Γ) {x : F} (h : x ≠ 0) : 0 < w x := zero_lt_iff.2 (w.ne_zero_iff.2 h)
theorem w216423 {i : Fin 4} (h : i ≠ 0) : v324100 m id i ≠ m := fun z => w950455 m i 0 h (z.trans (w262950 m).symm)
theorem v364617.v387176 (h : v364617 u m w) (i : Fin 4) : w (v387176 (v324100 m u) i) = w (u (v324100 m id i)) / n746359 w u := by
  rw [w165290.v387176, map_div₀, Valuation.map_neg, w875444 u m i, w875444 u m 3, h _ (w216423 (i := 3) (by decide))]
theorem w678566 (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) : 0 < n746359 w u := (w893465 w (hu 0)).trans_le (w046069 w u 0)
theorem v364617.v321794 (h : v364617 u m w) (hu : ∀ i, u i ≠ 0) {i : Fin 4} (hi : i ≠ 0) : w (w165290.v387176 (v324100 m u) i) = 1 := by
  rw [h.v387176, h _ (w216423 hi), div_self (w678566 hu w).ne']
theorem v364617.w586492 (h : v364617 u m w) (hu : ∀ i, u i ≠ 0) :
    w (w165290.v387176 (v324100 m u) 0) ≤ 1 ∧ (w (w165290.v387176 (v324100 m u) 0) < 1 ↔ w943200 u m w) := by
  rw [h.v387176, w262950, div_le_one₀ (w678566 hu w), div_lt_one₀ (w678566 hu w)]
  exact ⟨w046069 _ _ _, Iff.rfl⟩
theorem w265173.w586492 (h : w265173 u w) (hu : ∀ i, u i ≠ 0) (m : Fin 4) : w (v387176 (v324100 m u) 0) = 1 :=
  le_antisymm ((h.v014755 m).w586492 hu).1 (le_of_not_gt fun z => (((h.v014755 m).w586492 hu).2.1 z).ne (h m))
theorem w729922 (m i j : Fin 4) : w603763 E (v324100 m u) (v324100 m θ) i j = w603763 E u θ (v324100 m id i) (v324100 m id j) := by
  rw [w603763, w603763, w215611, w215611, w875444 u m i, w875444 u m j, w875444 θ m i, w875444 θ m j]
theorem w836759 (S : v895175 2 K F D) (d : S.Dir) {i : Fin 4} (h : S.w d (u i) = n746359 (S.w d) u) : S.w579066 (u i) = n746359 S.w579066 u :=
  w312799.2 fun j => v895175.w758913 S d (w312799.1 h j)
theorem v364617.up {S : v895175 2 K F D} {d : S.Dir} (h : v364617 u m (S.w d)) : v364617 u m S.w579066 := fun i hi => w836759 S d (h i hi)
theorem w943200.w807418 {S : v895175 2 K F D} (h : w943200 u m S.w579066) (d : S.Dir) : w943200 u m (S.w d) :=
  (w046069 _ _ _).lt_of_ne fun z => h.ne (w836759 S d z)
theorem w978236 (S : v895175 2 K F D) (d : S.Dir) {g : F} {Y : Γ} (hY : w875373 Y = 0) (h : ∀ d, S.w d g < Y) : S.w579066 g < Y :=
  (w692547 S d hY (h d).le).lt_of_ne fun z => by
    have n : g ≠ 0 := fun c => by simpa [c, ← z] using h d
    refine (h d).ne ((v387518 S d (w937391 S d fun c => ?_)).trans z)
    have := (h c).le
    rw [← z, w159508 (by simpa) (by simpa), S.size, S.w342915] at this
    exact (this.resolve_left (lt_irrefl _)).2
theorem w118672 {f : F} {Y : Γ} (h : Y < w f) : w (f - f) < w f := by rw [sub_self, map_zero]; exact zero_le'.trans_lt h
theorem w008118 (hu : ∀ i, u i ≠ 0) (h : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1) {j : Fin 4}
    (hj : w (u j) = n746359 w u) : v (u j) = n746359 v u := w312799.2 fun i => by
  have := h i j (by rw [map_div₀, div_le_one₀ (w893465 w (hu j))]; exact w312799.1 hj i)
  rwa [map_div₀, div_le_one₀ (w893465 v (hu j))] at this

variable (C u) in
structure w102596 : Prop where
  ne : ∀ i, u i ≠ 0
  w022064 : ∀ e i j, u i / u j ∈ w193074 C e
  w597550 : ∀ e m, w943200 u m (W C e) → v364617 u m (W C e)
  mv : ∃ e : w927134 C, w492574 u (C.S e.1)
namespace w102596
variable (h : w102596 u C)
include h
theorem v680926 (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨e, _⟩ := h.mv
  C.w946033 (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨e.2⟩ x
theorem v482476 {x : C.V} (a : w492574 u (C.S x)) : w265173 u (C.S x).w579066 := (w806379 _ _).resolve_right fun ⟨m, b⟩ =>
  w721188 h.ne _ (fun d => h.w597550 ⟨x, d⟩ m (b.w807418 d) _ (w216423 (i := 1) (by decide))) a
theorem top {e e' : w927134 C} (he : C.Edge e e') {i : Fin 4} (a : W C e (u i) = n746359 (W C e) u) :
    W C e' (u i) = n746359 (W C e') u := w312799.2 fun j => (w541793 C he (h.ne i) (h.w022064 e j i)).1 (w312799.1 a j)
theorem w310522 {x : C.V} (nb : ¬ w492574 u (C.S x)) {d : (C.S x).Dir} (a : w943200 u m ((C.S x).w d)) : w943200 u m (C.S x).w579066 :=
  (w046069 _ _ _).lt_of_ne fun z => a.ne (w612662 h.ne _ nb z d)
theorem w258930 (m : Fin 4) : w166840 C (fun x => w492574 u (C.S x)) fun e => w943200 u m (W C e) :=
  ⟨fun _ _ he a => (w046069 _ _ _).lt_of_ne fun z => a.ne (h.top (C.symm _ _ he) z),
    fun _ nb _ d' a => (h.w310522 nb a).w807418 d', h.mv⟩
theorem w015892 : w166840 C (fun x => w492574 u (C.S x)) fun e => w265173 u (W C e) :=
  ⟨fun _ _ he a i => h.top he (a i), fun _ nb d d' a i => w612662 h.ne _ nb (w836759 _ d (a i)) d', h.mv⟩
theorem w145165 {e : w927134 C} {m' : Fin 4} (a : w943200 u m (W C e)) (b : w943200 u m' (W C e)) : m' = m :=
  by_contra fun z => b.ne (h.w597550 e m a m' z)
omit h in
theorem w055606 {x : C.V} (a : v364617 u m (C.S x).w579066) : w265173 u (C.S x).w579066 ∨ w943200 u m (C.S x).w579066 :=
  (w806379 _ _).imp_right fun ⟨k, b⟩ => (by_contra fun z => b.ne (a k z) : k = m) ▸ b
theorem w189907 (f : Fin 4 → F) (g : F) {Y : Γ} (w279962 : Y ≠ 0) (hY : w875373 Y = 0) (hT : ∀ e m, f m ∈ w193074 C e ∧ g ∈ w193074 C e)
    (hC : ∀ x m, w265173 u (C.S x).w579066 → Y < (C.S x).w579066 (f m) ∨ Y < (C.S x).w579066 g → (C.S x).w579066 (f m - g) < (C.S x).w579066 g)
    (hS : ∀ e m, w943200 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e (f m)))
    (hU : ∀ e, w265173 u (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e g)) :
    ((∀ e m, w943200 u m (W C e) → W C e (f m) ≤ Y) ∧ ∀ x m, v364617 u m (C.S x).w579066 → (C.S x).w579066 (f m) ≤ Y) ∨
      ∀ e m, w943200 u m (W C e) → f m ≠ 0 ∧ w875373 (W C e (f m)) = 0 := by
  obtain ⟨p, p1, p2⟩ : ∃ p : w927134 C → F, (∀ e m, w943200 u m (W C e) → p e = f m) ∧ ∀ e, w265173 u (W C e) → p e = g :=
    ⟨fun e => if a : ∃ m, w943200 u m (W C e) then f a.choose else g,
      fun e m a => (dif_pos ⟨m, a⟩).trans (congrArg f (h.w145165 a (Exists.choose_spec (⟨m, a⟩ : ∃ m, w943200 u m (W C e))))),
      fun e a => dif_neg fun ⟨m, b⟩ => b.ne (a m)⟩
  have key : ∀ e : w927134 C, w265173 u (C.S e.1).w579066 → Y < (C.S e.1).w579066 (p e) ∨ Y < (C.S e.1).w579066 g →
      (C.S e.1).w579066 (p e - g) < (C.S e.1).w579066 g := fun e a b => by
    rcases w806379 (W C e) u with c | ⟨m, c⟩
    · rw [p2 e c] at b ⊢; exact w118672 (b.elim id id)
    · rw [p1 e m c] at b ⊢; exact hC _ m a b
  refine (w416507 C p w279962 hY (fun e => Or.inr ?_) (fun e e' he => ?_) (fun x d d' a => ?_) fun e => ?_).imp
    (fun a => ⟨fun e m b => p1 e m b ▸ a e, fun x m b => ?_⟩) fun a e m b => ?_
  · rcases w806379 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ (hT e 0).2, (p1 e m c).symm ▸ (hT e m).1]
  · rcases w806379 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e' (h.w015892.edge _ _ he c)).trans (p2 e c).symm, (p1 e' m ((h.w258930 m).edge _ _ he c)).trans (p1 e m c).symm]
  · rcases w806379 (C.S x).w579066 u with c | ⟨m, c⟩
    · have w456038 := key ⟨x, d⟩ c (Or.inl a)
      have w475049 := (C.S x).w579066.map_eq_of_sub_lt w456038
      have := (C.S x).w579066.map_sub_lt (key ⟨x, d'⟩ c (Or.inr (a.trans_eq w475049))) w456038
      rwa [sub_sub_sub_cancel_right, ← w475049] at this
    · rw [p1 ⟨x, d'⟩ m (c.w807418 d'), ← p1 ⟨x, d⟩ m (c.w807418 d)]; exact w118672 a
  · rcases w806379 (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ hU e c, (p1 e m c).symm ▸ hS e m c]
  · obtain ⟨d⟩ := h.v680926 x
    have w450000 := w692547 _ d hY (a ⟨x, d⟩)
    rcases w055606 b with c | c
    · refine le_of_not_gt fun z => ?_
      have w456038 := z.trans_eq ((C.S x).w579066.map_eq_of_sub_lt (hC x m c (Or.inl z)))
      exact w450000.not_gt (w456038.trans_eq ((C.S x).w579066.map_eq_of_sub_lt (key ⟨x, d⟩ c (Or.inr w456038))).symm)
    · exact p1 ⟨x, d⟩ m (c.w807418 d) ▸ w450000
  · rw [← p1 e m b]
    exact ⟨fun z => by simpa [z] using (a e).1, (a e).2⟩
end w102596

end w439130.w165290
