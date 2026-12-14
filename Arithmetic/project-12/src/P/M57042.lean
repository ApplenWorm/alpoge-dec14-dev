import P.M77038

noncomputable section
namespace w439130.w057554
open w439130.w469703 Classical
namespace w526362

section w874743
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem w881442 (x y z : K) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem w899202 (x y : K) : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using w881442 x y 0

def w996693 (S : Set K) : K := if 0 ∈ S then 0 else Classical.epsilon (· ∈ S)
def w557745 (b r : K) : Set K := {x | ‖x - b‖ < ‖r‖}
def w246440 (b r : K) : Set K := {x | ‖x - b‖ ≤ ‖r‖}
def v918387 (Z : Set K) (r b : K) : K := if (Z ∩ w557745 b r).Nonempty then w996693 (Z ∩ w557745 b r) else w996693 (w557745 b r)

theorem w885155 {S : Set K} (h : S.Nonempty) : w996693 S ∈ S := by
  unfold w996693
  split_ifs with h0
  · exact h0
  · exact Classical.epsilon_spec h

theorem w767991 {S : Set K} (h : 0 ∈ S) : w996693 S = 0 := if_pos h

theorem w542196 {b b' r : K} (h : ‖b - b'‖ < ‖r‖) : w557745 b r = w557745 b' r := by
  ext x
  exact ⟨fun hx => (w881442 x b b').trans_lt (max_lt hx h),
    fun hx => (w881442 x b' b).trans_lt (max_lt hx (by rwa [norm_sub_rev]))⟩

theorem w244790 {b b' r : K} (h : ‖b - b'‖ ≤ ‖r‖) : w246440 b r = w246440 b' r := by
  ext x
  exact ⟨fun hx => (w881442 x b b').trans (max_le hx h),
    fun hx => (w881442 x b' b).trans (max_le hx (by rwa [norm_sub_rev]))⟩

theorem w271245 {b r : K} (h : r ≠ 0) : b ∈ w557745 b r := by simp [w557745, h]

theorem w575843 (b r : K) : b ∈ w246440 b r := by simp [w246440]

theorem w668783 (Z : Set K) {r : K} (h : r ≠ 0) (b : K) : v918387 Z r b ∈ w557745 b r := by
  unfold v918387
  split_ifs with h0
  · exact (w885155 h0).2
  · exact w885155 ⟨b, w271245 h⟩

theorem v277543 {c a : K} (h : w231743 c a ∨ a = 0) : ‖a‖ < 1 := h.elim (·.1) fun h => by simp [h]

theorem move {c a b r : K} (h : ‖c‖ < max ‖a‖ ‖r‖) (hb : ‖a - b‖ ≤ ‖r‖) : ‖c‖ < max ‖b‖ ‖r‖ :=
  h.trans_le (max_le ((w899202 a b).trans (max_le (hb.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _))

theorem w829108 {c a r b x : K} (h : w668408 c a r) (hb : ‖b - a‖ ≤ ‖r‖) (h0 : 0 ∉ w557745 b r) (hx : x ∈ w557745 b r) :
    w231743 c x := by
  have hxa : ‖x - a‖ ≤ ‖r‖ := (w881442 x b a).trans (max_le (le_of_lt hx) hb)
  have hr : ‖r‖ ≤ ‖x‖ := by
    by_contra hlt
    apply h0
    rw [← w542196 hx]
    simpa [w557745] using hlt
  refine ⟨(w899202 x a).trans_lt (max_lt (hxa.trans_lt h.2.2.1) (v277543 h.1)), Or.inr ?_⟩
  have := move h.2.2.2 (b := x) (by rwa [norm_sub_rev])
  rwa [max_eq_left hr] at this

structure w566519 (c : K) where
  Z : Set K
  G : Finset K
  fin : Z.Finite
  zero : 0 ∈ Z
  ok : ∀ z ∈ Z, w231743 c z ∨ z = 0
  w570589 : ∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1
  inj : ∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g'
  w641148 : ∃ g ∈ G, ‖c‖ < ‖g‖
  dist : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ g ∈ G, ‖g‖ = ‖z - z'‖

variable {c : PadicAlgCl p} (Q : w566519 c)
def w566519.V : Type := {q : K × K // q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ w668408 c q.1 q.2 ∧ w996693 (Q.Z ∩ w246440 q.1 q.2) = q.1}
def w566519.w092604 (r r' : K) : Prop := ‖r‖ < ‖r'‖ ∧ ∀ g ∈ Q.G, ¬ (‖r‖ < ‖g‖ ∧ ‖g‖ < ‖r'‖)

theorem w566519.v327114 : Finite Q.V :=
  ((Q.fin.prod Q.G.finite_toSet).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {q : K × K | q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ w668408 c q.1 q.2 ∧ w996693 (Q.Z ∩ w246440 q.1 q.2) = q.1}.Finite).to_subtype

theorem w566519.v558292 {z r : K} (hz : z ∈ Q.Z) (hr : r ∈ Q.G) (h : ‖c‖ < max ‖z‖ ‖r‖) :
    ∃ x : Q.V, x.1.2 = r ∧ ‖z - x.1.1‖ ≤ ‖r‖ := by
  have hm := w885155 (S := Q.Z ∩ w246440 z r) ⟨z, hz, w575843 z r⟩
  have hn : ‖z - w996693 (Q.Z ∩ w246440 z r)‖ ≤ ‖r‖ := by rw [norm_sub_rev]; exact hm.2
  exact ⟨⟨(w996693 (Q.Z ∩ w246440 z r), r), hm.1, hr, ⟨Q.ok _ hm.1, (Q.w570589 r hr).1, (Q.w570589 r hr).2, move h hn⟩,
    by rw [← w244790 hn]⟩, rfl, hn⟩

theorem w566519.v164489 (x : Q.V) (h : ‖x.1.1‖ ≤ ‖x.1.2‖) : x.1.1 = 0 :=
  x.2.2.2.2.symm.trans (w767991 ⟨Q.zero, by simpa [w246440] using h⟩)

theorem w566519.v500975 {a r r' : K} (ha : a ∈ Q.Z) (h : Q.w092604 r r') : Q.Z ∩ w557745 a r' = Q.Z ∩ w246440 a r := by
  ext z
  refine and_congr_right fun hz => ⟨fun h1 => ?_, fun h1 => lt_of_le_of_lt h1 h.1⟩
  by_contra h2
  have h3 : ‖r‖ < ‖z - a‖ := not_le.1 h2
  obtain ⟨g, hg, e⟩ := Q.dist z hz a ha (by rintro rfl; simp at h3; exact absurd h3 (not_lt.2 (norm_nonneg _)))
  exact h.2 g hg ⟨e ▸ h3, e ▸ h1⟩

theorem w566519.w073172 (x : Q.V) {r' : K} (h : Q.w092604 x.1.2 r') : v918387 Q.Z r' x.1.1 = x.1.1 := by
  unfold v918387
  rw [Q.v500975 x.2.1 h, if_pos ⟨_, x.2.1, w575843 _ _⟩, x.2.2.2.2]

theorem w566519.w073261 (x : Q.V) (b : K) (hb : ‖b - x.1.1‖ ≤ ‖x.1.2‖) :
    ‖v918387 Q.Z x.1.2 b - b‖ < ‖x.1.2‖ ∧ (w231743 c (v918387 Q.Z x.1.2 b) ∨ v918387 Q.Z x.1.2 b = 0) := by
  have hm := w668783 Q.Z x.2.2.2.1.2.1 b
  refine ⟨hm, ?_⟩
  by_cases h0 : (Q.Z ∩ w557745 b x.1.2).Nonempty
  · rw [v918387, if_pos h0]; exact Q.ok _ (w885155 h0).1
  · exact Or.inl (w829108 x.2.2.2.1 hb (fun h => h0 ⟨0, Q.zero, h⟩) hm)

theorem w566519.v834982 (t : K) (h : ∃ g ∈ Q.G, ‖t‖ < ‖g‖) : ∃ g ∈ Q.G, Q.w092604 t g := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖t‖ < ‖g‖).exists_min_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.2 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.1⟩)))⟩

theorem w566519.v746011 (t : K) (h : ∃ g ∈ Q.G, ‖g‖ < ‖t‖) : ∃ g ∈ Q.G, Q.w092604 g t := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖g‖ < ‖t‖).exists_max_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.1 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.2⟩)))⟩

theorem w566519.top : ∃ x : Q.V, x.1.1 = 0 ∧ Q.w092604 x.1.2 1 ∧ ∀ y : Q.V, (¬ ∃ g ∈ Q.G, ‖y.1.2‖ < ‖g‖) → y = x := by
  obtain ⟨w586492, h0, hc⟩ := Q.w641148
  obtain ⟨g, hg, hn⟩ := Q.v746011 1 ⟨w586492, h0, by simpa using (Q.w570589 w586492 h0).2⟩
  have hle : ∀ g' ∈ Q.G, ‖g'‖ ≤ ‖g‖ := fun g' h' =>
    not_lt.1 fun h => hn.2 g' h' ⟨h, by simpa using (Q.w570589 g' h').2⟩
  have key : ∀ y : Q.V, y.1.2 = g → y.1.1 = 0 := fun y e => by
    by_contra w713276
    obtain ⟨g', h', e'⟩ := Q.dist _ y.2.1 0 Q.zero w713276
    exact w713276 (Q.v164489 y (by rw [e]; simpa [e'] using hle g' h'))
  obtain ⟨x, e, -⟩ := Q.v558292 Q.zero hg (lt_max_of_lt_right (hc.trans_le (hle w586492 h0)))
  refine ⟨x, key x e, e ▸ hn, fun y hy => ?_⟩
  have e' : y.1.2 = g := Q.inj _ y.2.2.1 _ hg (le_antisymm (hle _ y.2.2.1) (not_lt.1 fun h => hy ⟨g, hg, h⟩))
  exact Subtype.ext (Prod.ext ((key y e').trans (key x e).symm) (e'.trans e.symm))

theorem w566519.low : ∃ x : Q.V, x.1.1 = 0 ∧ Q.w092604 c x.1.2 ∧ ∀ y : Q.V, y.1.1 = 0 → Q.w092604 c y.1.2 → y = x := by
  obtain ⟨g, hg, hn⟩ := Q.v834982 c Q.w641148
  obtain ⟨x, e, hx⟩ := Q.v558292 Q.zero hg (lt_max_of_lt_right hn.1)
  have x0 : x.1.1 = 0 := Q.v164489 x (by rw [e]; simpa using hx)
  refine ⟨x, x0, e ▸ hn, fun y w253539 hy => Subtype.ext (Prod.ext (w253539.trans x0.symm) ?_)⟩
  rw [e]
  exact Q.inj _ y.2.2.1 _ hg (le_antisymm (not_lt.1 fun h => hy.2 g hg ⟨hn.1, h⟩)
    (not_lt.1 fun h => hn.2 _ y.2.2.1 ⟨hy.1, h⟩))
end w874743

theorem w929184 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, w553964 (u g) = 0) (g h : F)
    (h0 : 0 < w875373 (u (g / h))) : ¬ u (h / g) ≤ 1 ∧ (w875373 (u g) ≠ 0 ∨ w875373 (u h) ≠ 0) := by
  have w713276 : u (g / h) ≠ 0 := fun e => by simp [e, w875373] at h0
  have hg : u g ≠ 0 := fun e => w713276 (by simp [e])
  have hh : u h ≠ 0 := fun e => w713276 (by simp [e])
  have l1 := hu g
  have w079641 := hu h
  rw [map_div₀] at h0 ⊢
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 hg
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.1 hh
  rw [← hx] at l1 h0 ⊢
  rw [← hy] at w079641 h0 ⊢
  rw [← WithZero.coe_div] at h0 ⊢
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at l1 w079641 h0 ⊢
  have e : (ofLex (Multiplicative.toAdd (x / y))).2 =
      (ofLex (Multiplicative.toAdd x)).2 - (ofLex (Multiplicative.toAdd y)).2 := rfl
  refine ⟨fun hle => ?_, by omega⟩
  rw [← WithZero.coe_one, WithZero.coe_le_coe, div_le_one'] at hle
  have := (Prod.Lex.le_iff (x := Multiplicative.toAdd y) (y := Multiplicative.toAdd x)).1 hle
  rw [l1, w079641] at this
  rcases this with h | h
  · exact lt_irrefl _ h
  · omega

end w526362

end w439130.w057554
