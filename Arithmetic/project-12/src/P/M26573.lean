import P.M49112
import P.M59153

noncomputable section
namespace w439130.w057554
open w439130.w469703 Classical
namespace w526362

section w806347
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : v420879 l D} {j : A.I}
  (Q : w566519 (A.c j))
local notation "K" => PadicAlgCl p

def w108786 (x : Q.V) : w756959 A j x.1.1 x.1.2 (v918387 Q.Z x.1.2) :=
  (w800920 A j x.2.2.2.1 _ (Q.w073261 x) fun _ _ h => by rw [v918387, v918387, w542196 h]).some
abbrev w962158 : Type := Σ x : Q.V, (w108786 Q x).S.Dir
def w938593 (e e' : w962158 Q) : Prop := e.2 = (w108786 Q e.1).top ∧ Q.w092604 e.1.1.2 e'.1.1.2 ∧
  ‖e.1.1.1 - e'.1.1.1‖ ≤ ‖e'.1.1.2‖ ∧ e'.2 = (w108786 Q e'.1).w807418 e.1.1.1

theorem w100510 (x : Q.V) : v441415 (A.c j) x.1.1 x.1.2 true ∧
    v886155 A j x.1.1 x.1.2 true ((w108786 Q x).S.w (w108786 Q x).top) := by
  have h := ((w108786 Q x).side (w108786 Q x).top).1
  rw [(w108786 Q x).w037405] at h
  have a := x.2.2.2.1
  exact ⟨⟨a.1, a.2.1, by simpa using ⟨a.2.2.1, by simpa using a.2.2.2.le⟩⟩, by simpa using h⟩

theorem w695388 (x : Q.V) (d : (w108786 Q x).S.Dir) (hd : d ≠ (w108786 Q x).top) :
    v918387 Q.Z x.1.2 ((w108786 Q x).w219048 d) = (w108786 Q x).w219048 d ∧ v441415 (A.c j) ((w108786 Q x).w219048 d) x.1.2 false ∧
    v886155 A j ((w108786 Q x).w219048 d) x.1.2 false ((w108786 Q x).S.w d) := by
  obtain ⟨h1, h2⟩ := (w108786 Q x).all d hd
  have e := ((w108786 Q x).w258752 _ h1).2
  rw [← h2] at e
  have a := x.2.2.2.1
  refine ⟨e.symm, ⟨e ▸ (Q.w073261 x _ h1).2, a.2.1, ?_⟩, by simpa [hd] using ((w108786 Q x).side d).1⟩
  rw [if_neg Bool.false_ne_true]
  exact ⟨a.2.2.1.le, move a.2.2.2 (by rwa [norm_sub_rev])⟩

theorem w383124 {e e' : w962158 Q} (h : w938593 Q e e') : e'.2 ≠ (w108786 Q e'.1).top ∧ (w108786 Q e'.1).w219048 e'.2 = e.1.1.1 := by
  have := (w108786 Q e'.1).w258752 _ h.2.2.1
  rw [Q.w073172 e.1 h.2.1, ← h.2.2.2] at this
  exact this

theorem w851558 (x : Q.V) (h : x.1.1 = 0) :
    (w108786 Q x).w807418 0 ≠ (w108786 Q x).top ∧ (w108786 Q x).w219048 ((w108786 Q x).w807418 0) = 0 := by
  have hm : (0 : K) ∈ Q.Z ∩ w557745 0 x.1.2 := ⟨Q.zero, w271245 x.2.2.2.1.2.1⟩
  have := (w108786 Q x).w258752 0 (by simp [h])
  rwa [v918387, if_pos ⟨0, hm⟩, w767991 hm] at this

theorem w984732 (hc : A.c j ≠ 0) (x : Q.V) (h : x.1.1 = 0) (d : (w108786 Q x).S.Dir) (hd : (w108786 Q x).w219048 d = 0) :
    v949032 (w108786 Q x).S d ∧ A.drop (j, (w108786 Q x).w219048 d) ((w108786 Q x).S.w d) ≤ 0 := by
  refine ⟨w241092 A j hc (h ▸ x.2.2.2.1) _ d (by rw [(w108786 Q x).w579066, h]) (hd ▸ ((w108786 Q x).side d).1), ?_⟩
  by_cases e : d = (w108786 Q x).top
  · subst e
    rw [(w108786 Q x).w037405]
    exact (w899956 A j (w100510 Q x).1 (w100510 Q x).2).2.2.2 rfl
  · exact (w899956 A j (w695388 Q x d e).2.1 (w695388 Q x d e).2.2).2.2.1 hc hd

theorem v826147 (x : Q.V) (h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖) : ∃ e', w938593 Q ⟨x, (w108786 Q x).top⟩ e' := by
  obtain ⟨g, hg, hn⟩ := Q.v834982 _ h
  obtain ⟨y, e, hy⟩ := Q.v558292 x.2.1 hg (x.2.2.2.1.2.2.2.trans_le (max_le_max le_rfl hn.1.le))
  exact ⟨⟨y, (w108786 Q y).w807418 x.1.1⟩, rfl, e ▸ hn, e ▸ hy, rfl⟩

theorem v960740 (base : Set F) (T : A.I × K → Set F) (T' : K → Set F) (hT : ∀ a, T (j, a) ⊆ T' a)
    (hq : ∀ a, ∀ g ∈ base, ∀ h ∈ base, h / g ∈ T' a)
    (w512847 : ∀ a, w231743 (A.c j) a → (∃ g ∈ base, w875373 ((A.H j).u a g) ≠ 0) → a ∈ Q.Z)
    (hL : ∀ a ∈ Q.Z, ∀ σ w' ρ w, v441415 (A.c j) a σ false → v886155 A j a σ false w' → v441415 (A.c j) a ρ true →
      v886155 A j a ρ true w → Q.w092604 ρ σ → w502244 (T' a) w w')
    (hE : ∀ a ∈ Q.Z, ∀ σ w', v441415 (A.c j) a σ false → v886155 A j a σ false w' → w231743 (A.c j) a →
      (¬ ∃ g ∈ Q.G, ‖g‖ < ‖σ‖) → A.w222322 (T' a) (j, a) w') : Nonempty (w558414 A base T j) := by
  obtain ⟨w541791, t0, w482155, w753228⟩ := Q.top
  obtain ⟨xl, w702372, ln, w573261⟩ := Q.low
  have mono : ∀ {a w w'}, w502244 (T' a) w w' → w502244 (T (j, a)) w w' :=
    fun ⟨len, h1, h2⟩ => ⟨len, h1, fun g hg => h2 g (hT _ hg)⟩
  have w515825 : ∀ {a w}, A.w222322 (T' a) (j, a) w → A.w222322 (T (j, a)) (j, a) w :=
    fun h => ⟨h.1, fun g hg => h.2 g (hT _ hg)⟩
  have w507814 : ∀ e e', w938593 Q e e' → (w108786 Q e.1).w219048 e.2 = (w108786 Q e'.1).w219048 e'.2 ∧
      w502244 (T (j, (w108786 Q e.1).w219048 e.2)) ((w108786 Q e.1).S.w e.2) ((w108786 Q e'.1).S.w e'.2) := by
    rintro ⟨x, d⟩ e' h
    obtain rfl : d = (w108786 Q x).top := h.1
    obtain ⟨h1, h2⟩ := w383124 Q h
    have h3 := (w695388 Q e'.1 e'.2 h1).2
    rw [h2] at h3 ⊢
    dsimp only
    rw [(w108786 Q x).w037405]
    exact ⟨rfl, mono (hL _ x.2.1 _ _ _ _ h3.1 h3.2 (w100510 Q x).1 (w100510 Q x).2 h.2.1)⟩
  have w273520 : ∀ e e', w938593 Q e e' → e.1.1.1 = 0 → e'.1.1.1 = 0 := fun e e' h h0 =>
    Q.v164489 _ (by simpa [h0] using h.2.2.1)
  have w538610 : ∀ a ∈ Q.Z, w231743 (A.c j) a → ∃ e : w962158 Q, (w108786 Q e.1).w219048 e.2 = a ∧
      A.w222322 (T' a) (j, a) ((w108786 Q e.1).S.w e.2) := by
    intro a ha hi
    obtain ⟨w586492, h0, -⟩ := Q.w641148
    obtain ⟨g, hg, hn⟩ := Q.v834982 0 ⟨w586492, h0, by simpa using (Q.w570589 w586492 h0).1⟩
    obtain ⟨x, e, hx⟩ := Q.v558292 ha hg (hi.2.elim (fun h => lt_max_of_lt_right (h ▸ hn.1)) lt_max_of_lt_left)
    subst e
    obtain ⟨h1, h2⟩ := (w108786 Q x).w258752 a hx
    have hm : a ∈ Q.Z ∩ w246440 a 0 := ⟨ha, w575843 _ _⟩
    have h3 : v918387 Q.Z x.1.2 a = a := by
      rw [v918387, Q.v500975 ha hn, if_pos ⟨a, hm⟩]
      simpa [w246440, sub_eq_zero] using (w885155 ⟨a, hm⟩).2
    have h4 := (w695388 Q x _ h1).2
    rw [h2, h3] at h4
    exact ⟨⟨x, (w108786 Q x).w807418 a⟩, h2.trans h3, hE a ha _ _ h4.1 h4.2 hi
      fun ⟨g', h', h''⟩ => hn.2 g' h' ⟨by simpa using (Q.w570589 g' h').1, h''⟩⟩
  refine ⟨{
    V := Q.V
    finite := Q.v327114
    S := fun x => (w108786 Q x).S
    src := fun e => (j, (w108786 Q e.1).w219048 e.2)
    w617739 := ?_
    Edge := fun e e' => w938593 Q e e' ∨ w938593 Q e' e
    symm := fun _ _ h => h.symm
    edge := ?_
    port := fun b => match b with
      | true => ⟨w541791, (w108786 Q w541791).top⟩
      | false => ⟨xl, (w108786 Q xl).w807418 0⟩
    w156663 := ?_
    link := ?_
    kinds := ?_
    conn := ?_
    core := fun x => A.c j ≠ 0 ∧ x.1.1 = 0
    up := fun x => (w108786 Q x).top
    w694462 := fun x b => if b then (w108786 Q x).top else (w108786 Q x).w807418 0
    height := fun x => (Q.G.filter fun g => ‖g‖ < ‖x.1.2‖).card
    side := ?_
    w690122 := ?_
    w476332 := ?_
    full := ?_
    marks := ?_ }⟩
  · rintro ⟨x, d⟩
    by_cases e : d = (w108786 Q x).top
    · subst e
      have h := w899956 A j (w100510 Q x).1 (w100510 Q x).2
      refine ⟨?_, ((w108786 Q x).side _).2, ?_⟩ <;> dsimp only <;> rw [(w108786 Q x).w037405]
      exacts [h.1, h.2.1]
    · have h := w899956 A j (w695388 Q x d e).2.1 (w695388 Q x d e).2.2
      exact ⟨h.1, ((w108786 Q x).side _).2, h.2.1⟩
  · rintro e e' (h | h)
    · exact ⟨Prod.ext rfl (w507814 e e' h).1, (w507814 e e' h).2⟩
    · exact ⟨Prod.ext rfl (w507814 e' e h).1.symm, (w507814 e' e h).1 ▸ w645388 (w507814 e' e h).2⟩
  · rintro (_ | _)
    · exact Prod.ext rfl (w851558 Q xl w702372).2
    · exact Prod.ext rfl ((w108786 Q w541791).w037405.trans t0)
  · rintro (_ | _) hb w hw
    · have h := (w695388 Q xl _ (w851558 Q xl w702372).1).2
      rw [(w851558 Q xl w702372).2] at h
      exact mono (hL 0 Q.zero _ _ _ _ h.1 h.2 ⟨Or.inr rfl, hb rfl, by simpa using (A.H j).thin⟩
        (w527965 A j hw) ln)
    · have h := w100510 Q w541791
      exact w645388 (mono (hL 0 Q.zero 1 w _ _ ⟨Or.inr rfl, one_ne_zero, by simpa using (A.H j).thin⟩
        (w527965 A j hw) (t0 ▸ h.1) (t0 ▸ h.2) w482155))
  · rintro ⟨x, d⟩
    by_cases e : d = (w108786 Q x).top
    · subst e
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := v826147 Q x h
        exact Or.inl ⟨e', Or.inl h'⟩
      · obtain rfl := w753228 x h
        exact Or.inr (Or.inl ⟨true, by simp, rfl⟩)
    obtain ⟨s1, s2, w624511⟩ := w695388 Q x d e
    obtain ⟨a1, a2⟩ := (w108786 Q x).all d e
    by_cases w713276 : (Q.Z ∩ w557745 ((w108786 Q x).w219048 d) x.1.2).Nonempty
    swap
    · refine Or.inr (Or.inr (Or.inl (w967812 A j base s2 w624511 fun a ha => ?_)))
      have hi := w829108 x.2.2.2.1 a1 (fun h => w713276 ⟨0, Q.zero, h⟩) ha
      exact ⟨hi, fun g hg => by_contra fun h => w713276 ⟨a, w512847 a hi ⟨g, hg, h⟩, ha⟩⟩
    rw [v918387, if_pos w713276] at s1
    have hz : (w108786 Q x).w219048 d ∈ Q.Z := s1 ▸ (w885155 w713276).1
    have inner : ¬ w231743 (A.c j) ((w108786 Q x).w219048 d) → (∀ g ∈ Q.G, ¬ (‖A.c j‖ < ‖g‖ ∧ ‖g‖ < ‖x.1.2‖)) →
        A.c j ≠ 0 ∧ (⟨x, d⟩ : w962158 Q) = ⟨xl, (w108786 Q xl).w807418 0⟩ := by
      intro hi hg
      have w277002 : (w108786 Q x).w219048 d = 0 := (Q.ok _ hz).resolve_left hi
      have x0 : x.1.1 = 0 := Q.v164489 x (by simpa [w277002] using a1)
      obtain rfl := w573261 x x0 ⟨by simpa [x0] using x.2.2.2.1.2.2.2, hg⟩
      rw [w277002] at a2
      exact ⟨fun h => hi ⟨by simp [w277002], Or.inl h⟩, by rw [← a2]⟩
    by_cases hb : ∃ g ∈ Q.G, ‖g‖ < ‖x.1.2‖
    · obtain ⟨g, hg, hn⟩ := Q.v746011 _ hb
      by_cases hc : ‖A.c j‖ < max ‖(w108786 Q x).w219048 d‖ ‖g‖
      · rw [Q.v500975 hz hn] at s1
        exact Or.inl ⟨⟨⟨(_, g), hz, hg, ⟨Q.ok _ hz, (Q.w570589 g hg).1, (Q.w570589 g hg).2, hc⟩, s1⟩, (w108786 Q _).top⟩,
          Or.inr ⟨rfl, hn, a1, a2⟩⟩
      · have h := inner (fun hi => hc (hi.2.elim (fun h => lt_max_of_lt_right (by simpa [h] using (Q.w570589 g hg).1))
          lt_max_of_lt_left)) fun g' h' h'' =>
            hn.2 g' h' ⟨((le_max_right _ _).trans (not_lt.1 hc)).trans_lt h''.1, h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
    · by_cases hi : w231743 (A.c j) ((w108786 Q x).w219048 d)
      · exact Or.inr (Or.inr (Or.inr (w515825 (hE _ hz _ _ s2 w624511 hi hb))))
      · have h := inner hi fun g' h' h'' => hb ⟨g', h', h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
  · intro x
    induction hn : (Q.G.filter fun g => ‖x.1.2‖ < ‖g‖).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := v826147 Q x h
        refine (ih _ (hn ▸ Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩) e'.1 rfl).tail
          ⟨e'.2, _, Or.inr h'⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, h'.2.1.1.trans hg.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h'.2.1.1⟩))).2
      · obtain rfl := w753228 x h
        exact Relation.ReflTransGen.refl
  · rintro e e' (h | h)
    · by_cases hc : A.c j ≠ 0 ∧ e.1.1.1 = 0
      · have h0 := w984732 Q hc.1 e.1 hc.2 e.2 (by rw [h.1, (w108786 Q e.1).w037405, hc.2])
        exact Or.inr (Or.inr ⟨hc, ⟨hc.1, w273520 e e' h hc.2⟩, h0.1, h0.2, true, h.1⟩)
      · exact Or.inr (Or.inl ⟨hc, h.1⟩)
    · by_cases hc : A.c j ≠ 0 ∧ e'.1.1.1 = 0
      · have h0 := w984732 Q hc.1 e.1 (w273520 e' e h hc.2) e.2 ((w383124 Q h).2.trans hc.2)
        exact Or.inr (Or.inr ⟨⟨hc.1, w273520 e' e h hc.2⟩, hc, h0.1, h0.2, false, by simpa [hc.2] using h.2.2.2⟩)
      · refine Or.inl ⟨hc, h.1, Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.trans h.2.1.1⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h.2.1.1⟩))).2
  · rintro (_ | _) hb
    · have h0 := w984732 Q (hb rfl) xl w702372 _ (w851558 Q xl w702372).2
      rw [(w851558 Q xl w702372).2] at h0
      exact Or.inr ⟨hb rfl, ⟨hb rfl, w702372⟩, h0.1, h0.2, false, rfl⟩
    · by_cases hc : A.c j = 0
      · exact Or.inl ⟨fun h => h.1 hc, rfl⟩
      · have h0 := w984732 Q hc w541791 t0 _ ((w108786 Q w541791).w037405.trans t0)
        rw [(w108786 Q w541791).w037405.trans t0] at h0
        exact Or.inr ⟨hc, ⟨hc, t0⟩, h0.1, h0.2, true, rfl⟩
  · intro x _
    dsimp only
    rw [(w108786 Q x).w037405]
    exact (w899956 A j (w100510 Q x).1 (w100510 Q x).2).2.2.2 rfl
  · intro g hg h hh a hi h0
    obtain ⟨h1, h2⟩ := w929184 _ ((A.H j).place a hi).1.1 g h h0
    obtain ⟨e, -, he⟩ := w538610 a (w512847 a hi (h2.elim (fun h' => ⟨g, hg, h'⟩) fun h' => ⟨h, hh, h'⟩)) hi
    have h3 := not_le.1 fun h' => h1 ((he.2 _ (hq a g hg h hh)).2.1 h')
    rw [map_div₀] at h3
    refine ⟨e.1, e.2, not_le.1 fun h' => absurd h3 (not_lt.2 (div_le_one_of_le₀ h' zero_le'))⟩
  · intro a hi h
    obtain ⟨e, h1, h2⟩ := w538610 a (w512847 a hi h) hi
    exact ⟨e, Prod.ext rfl h1, w515825 h2⟩

theorem w046217 (A : v420879 l D) (base : Set F) (T : A.I × K → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (w558414 A base T j) := by
  choose R hR hR' using fun a => w970044 A j a (T (j, a) ∪ Set.image2 (· / ·) base base)
    ((hT _).union (hb.image2 _ hb))
  have w512847 := (w555241 A j base hb).insert 0
  obtain ⟨G, g1, g2, w731638, w969539⟩ := w203599 (A.c j) (A.H j).thin _
    ((w512847.biUnion fun a _ => hR a).union (w512847.image2 (· - ·) w512847))
  have ok : ∀ z ∈ insert 0 {a | w231743 (A.c j) a ∧ ∃ g ∈ base, w875373 ((A.H j).u a g) ≠ 0}, w231743 (A.c j) z ∨ z = 0 :=
    fun z hz => hz.elim Or.inr fun h => Or.inl h.1
  refine v960740 ⟨_, G, w512847, Set.mem_insert _ _, ok, g1, g2, w731638, fun z hz z' hz' w713276 => w969539 _
    (Or.inr (Set.mem_image2_of_mem hz hz')) (sub_ne_zero.2 w713276) ((w881442 z 0 z').trans_lt (max_lt
      (by simpa using v277543 (ok z hz)) (by simpa using v277543 (ok z' hz'))))⟩ base T _
    (fun _ => Set.subset_union_left) (fun a g hg h hh => Or.inr (Set.mem_image2_of_mem hh hg))
    (fun a hi h => Or.inr ⟨hi, h⟩) ?_ ?_
  · intro a ha σ w' ρ w d1 s1 d2 s2 hn
    refine (hR' a σ w' d1 s1).1 ρ w d2 s2 hn.1 fun r hr h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := w969539 r (Or.inl (Set.mem_biUnion ha hr))
      (norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h.1)) (h.2.trans_le h1)
    exact hn.2 g hg (e ▸ h)
  · intro a ha σ w' d1 s1 hi hn
    refine (hR' a σ w' d1 s1).2 hi fun r hr h0 => not_lt.1 fun h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := w969539 r (Or.inl (Set.mem_biUnion ha hr)) h0 (h.trans_le h1)
    exact hn ⟨g, hg, e ▸ h⟩
end w806347

end w526362

end w439130.w057554
