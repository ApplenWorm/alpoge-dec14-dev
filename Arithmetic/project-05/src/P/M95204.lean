module

public import P.M59895

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def w536946 (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem w229764 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem w173961 [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : v949032 S (w536946 w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, w488702, w536946, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem w585215 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : w536946 w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem w039969 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    w536946 w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [w536946, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem w372134 {Q : Type} (F : v412880 Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (w156992 (w536946 w f') y') ≤ F.val (w156992 (w536946 w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π w561876 w225198 using h'
  have merge : F.val (w156992 (w536946 w f') (y ∘ π)) ≤ F.val (w156992 (w536946 w f) y) := by
    rw [← F.push']
    refine F.v163401 (w173961 w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (w561876 p' x x' hx)
    · refine sum_congr rfl fun x _ => w229764 ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.w201085 (w536946 w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := w585215 hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases w225198 p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.w471543, mul_zero]

scoped instance w198478 (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def v923614 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def w255801 (G : Flat) (w : Ω → ℚ) (y : P → v297605) (κ : P → Setoid Ω) : ℝ :=
  G.val (w156992 (w536946 w fun p => Quotient.mk (κ p)) y)

def w860049 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def w907786 (y : P → v297605) (S : Finset P) : ℝ := w772680 (y '' S)

omit [Fintype Ω] in
theorem w810022 (s : Setoid Ω) : 0 ≤ v923614 s := Real.log_natCast_nonneg _

theorem w873228 {s s' : Setoid Ω} (h : s ≤ s') : v923614 s' ≤ v923614 s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [v923614, h0, Nat.cast_zero, Real.log_zero]
    exact w810022 s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem w515047 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    w860049 κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem w061417 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    w860049 κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem w944201 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : w860049 κ N σ p ≤ κ p := by
  unfold w860049
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem w570566 {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ w860049 κ N σ p := by
  unfold w860049
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem w293096 (κ : P → Setoid Ω) (σ : Setoid Ω) : w860049 κ ∅ σ = κ := by
  funext p
  simp [w860049]

omit [Fintype Ω] [Fintype P] in
theorem w708058 (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    w860049 κ (insert q N) σ = w860049 (w860049 κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [w860049]

omit [Fintype P] [DecidableEq P] in
theorem w604035 (y : P → v297605) (S : Finset P) : (w844658 fun v : S => y v) = w907786 y S := by
  rw [w661398, w907786, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem w500815 {y : P → v297605} {S : Finset P} {y' : P' → v297605} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    w907786 y S ≤ w844658 y' :=
  w604035 y S ▸ w451163 _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem w549803 {y : P → v297605} {S : Finset P} {y' : P' → v297605} (h : ∀ i, ∃ p ∈ S, y p = y' i) : w844658 y' ≤ w907786 y S :=
  w604035 y S ▸ w451163 _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem w820066 [Nonempty P] {y : P → v297605} {y' : P' → v297605} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : w255801 G w y' κ' ≤ w255801 G w y κ := by
  refine w372134 G.tov412880 w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem w852201 [Nonempty P] (y : P → v297605) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    w255801 G w y κ' ≤ w255801 G w y κ :=
  w820066 G w fun p => .inr ⟨p, rfl, h p⟩

theorem w803547 [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → v297605) :
    G.val (w156992 (w536946 w f) y) = w255801 G w y fun p => Setoid.ker (f p) :=
  le_antisymm (w372134 G.tov412880 w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (w372134 G.tov412880 w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem w349266 (y : P → v297605) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : w255801 G w y κ ≤ 0 := by
  have h1 : w255801 G w y κ ≤ w255801 G w (fun _ : Unit => y u) fun _ => κ u := w820066 G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.w995867 _ _ fun _ _ => rfl).le

end w357961.v174784.v921000
