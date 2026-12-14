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
def w536946 (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ :=
  ∑ x, if ∀ p, z p = f p x then w x else 0

theorem w229764 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

open Classical in
theorem w173961 [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : v949032 S (w536946 w f) := by
  classical
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, w488702, w536946, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun p => f p x) (fun b _ hb => if_neg fun e => hb (funext e)) (by simp)]
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul, eq_self_iff_true, implies_true,
    ↓reduceIte]
  exact w229764 (forall_congr' fun p =>
    ⟨fun hp => ⟨x, rfl, hp⟩, fun ⟨x', e, hp⟩ => hR p _ x' x e hp⟩)

omit [DecidableEq P] in
theorem w585215 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : w536946 w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  unfold w536946 at h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun hc => hx (if_neg hc)⟩

omit [DecidableEq P] in
theorem w039969 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0)
    (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    w536946 w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro H
  have h := congrFun H fun p => f p x
  rw [w536946, sum_eq_single x (fun b _ hb => if_neg fun e => hb (hf x b e).symm) (by simp)] at h
  exact hx (by simpa using h)

theorem w372134 {Q : Type} (F : v412880 Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)]
    (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨
      ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (w156992 (w536946 w f') y') ≤ F.val (w156992 (w536946 w f) y) := by
  classical
  have hπ : ∀ p', ∃ p, (∀ x x', f' p' x = f' p' x') ∨
      (y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') := fun p' =>
    (h p').elim (fun hc => ⟨Classical.arbitrary P, Or.inl hc⟩)
      fun ⟨p, hp⟩ => ⟨p, Or.inr hp⟩
  choose π hπ using hπ
  have h1 : F.val (w156992 (w536946 w f') (y ∘ π)) ≤ F.val (w156992 (w536946 w f) y) := by
    rw [← F.push' π]
    refine F.v163401 (w173961 w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x)
      ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans ((hπ p').elim (fun hc => hc x x') fun hk => hk.2 x x' hx)
    · simp only [w357961.push, w536946]
      exact sum_congr rfl fun x _ => w229764
        ⟨fun H _ p' hp => hp ▸ H p', fun H p' => H _ p' rfl⟩
  have h2 := F.w201085 (w536946 w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' =>
    (w585215 hz).elim fun x hx => mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  refine h2.trans ((add_le_add h1 (sum_nonpos fun p' _ => ?_)).trans_eq (add_zero _))
  rcases hπ p' with hc | ⟨hy, -⟩
  · obtain h0 | h0 :=
      Nat.le_one_iff_eq_zero_or_eq_one.1
        ((card_le_one (s := univ.image (f' p'))).2 (by simpa using hc))
    all_goals simp [h0]
  · simp [hy, F.w471543]

scoped instance w198478 (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def v923614 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def w255801 (G : Flat) (w : Ω → ℚ) (y : P → v297605) (κ : P → Setoid Ω) : ℝ :=
  G.val (w156992 (w536946 w fun p => Quotient.mk (κ p)) y)

def w860049 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω :=
  if p ∈ N then κ p ⊓ σ else κ p

def w907786 (y : P → v297605) (S : Finset P) : ℝ := w772680 (y '' S)

theorem w873228 {s s' : Setoid Ω} (h : s ≤ s') : v923614 s' ≤ v923614 s := by
  have hc : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective
      (Quotient.lift (Quotient.mk s') fun _ _ e => Quotient.sound (h e))
        fun q => Quotient.inductionOn q fun a => ⟨Quotient.mk s a, rfl⟩
  unfold v923614
  rcases (Nat.card (Quotient s')).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc)

omit [Fintype Ω] [Fintype P] in
theorem w515047 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    w860049 κ N σ p = κ p ⊓ σ :=
  if_pos h

omit [Fintype Ω] [Fintype P] in
theorem w061417 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    w860049 κ N σ p = κ p :=
  if_neg h

omit [Fintype Ω] [Fintype P] in
theorem w944201 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) :
    w860049 κ N σ p ≤ κ p := by
  unfold w860049
  split_ifs <;> simp

omit [Fintype Ω] [Fintype P] in
theorem w570566 {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p)
    (h' : p ∈ N → s ≤ σ) :
    s ≤ w860049 κ N σ p := by
  unfold w860049
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem w293096 (κ : P → Setoid Ω) (σ : Setoid Ω) : w860049 κ ∅ σ = κ :=
  funext fun p => w061417 κ σ (notMem_empty p)

omit [Fintype Ω] [Fintype P] in
theorem w708058 (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    w860049 κ (insert q N) σ = w860049 (w860049 κ N σ) {q} σ := by
  funext p
  unfold w860049
  split_ifs <;> simp_all [inf_assoc]

omit [Fintype P] [DecidableEq P] in
theorem w604035 (y : P → v297605) (S : Finset P) : (w844658 fun v : S => y v) = w907786 y S := by
  rw [w661398, w907786, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem w500815 {y : P → v297605} {S : Finset P} {y' : P' → v297605}
    (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    w907786 y S ≤ w844658 y' := by
  rw [← w604035]
  exact w451163 _ _ fun v => h v v.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem w549803 {y : P → v297605} {S : Finset P} {y' : P' → v297605} (h : ∀ i, ∃ p ∈ S, y p = y' i) :
    w844658 y' ≤ w907786 y S := by
  rw [← w604035]
  refine w451163 _ _ fun i => subset_convexHull ℝ _ ?_
  obtain ⟨p, hp, e⟩ := h i
  exact ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem w820066 [Nonempty P] {y : P → v297605} {y' : P' → v297605} {κ : P → Setoid Ω}
    {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : w255801 G w y' κ' ≤ w255801 G w y κ := by
  refine w372134 G.tov412880 w _ _ y y' fun p' => (h p').imp (fun hp x x' => ?_) fun ⟨p, hy, hk⟩ =>
      ⟨p, hy, fun x x' e => Quotient.sound (hk (Quotient.exact e))⟩
  beta_reduce
  rw [hp]
  exact Quotient.sound trivial

theorem w852201 [Nonempty P] (y : P → v297605) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    w255801 G w y κ' ≤ w255801 G w y κ :=
  w820066 G w fun p => Or.inr ⟨p, rfl, h p⟩

theorem w803547 [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → v297605) :
    G.val (w156992 (w536946 w f) y) = w255801 G w y fun p => Setoid.ker (f p) :=
  le_antisymm
    (w372134 G.tov412880 w _ f y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.exact e⟩)
    (w372134 G.tov412880 w f _ y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.sound e⟩)

theorem w349266 (y : P → v297605) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) :
    w255801 G w y κ ≤ 0 := by
  refine (w820066 G w (y := fun _ : Unit => y u) (κ := fun _ => κ u) fun p => ?_).trans_eq
    (G.w995867 _ _ fun _ _ => rfl)
  rcases eq_or_ne p u with rfl | hp
  exacts [Or.inr ⟨(), rfl, le_rfl⟩, Or.inl (h p hp)]

end w357961.v174784.v921000
