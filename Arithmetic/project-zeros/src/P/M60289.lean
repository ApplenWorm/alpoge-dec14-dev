module

public import P.M32581

@[expose] public section

namespace w357961.v810778.w733118
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.v509967

variable {R X w779882 V : Type} [Fintype X] [Fintype w779882] [Fintype V] {J γ : ℕ}

lemma w531093 {S : w779882 → Prop} {n : ℕ} (h : v990159 S ≤ n) (j : w779882) :
    S j ↔ ∃ s : Fin n, v201439 S s = some j := by
  exact ⟨fun hj => ⟨⟨_, (w860225 hj).trans_le h⟩, w324936.2 ⟨hj, rfl⟩⟩, fun ⟨_, e⟩ => (w324936.1 e).1⟩

lemma w241858 {S : w779882 → Prop} {i i' : ℕ} {j : w779882} (h : v201439 S i = some j)
    (h' : v201439 S i' = some j) : i = i' := by
  exact (w324936.1 h).2.symm.trans (w324936.1 h').2

def w323743 (γ : ℕ) (ac : Bool → w779882 → Prop) (j : ℕ) : Prop := ∀ b, v990159 (ac b) ≤ 2 ^ j * cond b 1 γ
def w263970 (γ : ℕ) (ac : X → Bool → w779882 → Prop) (j : ℕ) (v : X) : Prop :=
  w323743 γ (ac v) j ∧ (j = 0 ∨ ¬ w323743 γ (ac v) (j - 1))
def w197654 (γ : ℕ) (ac : X → Bool → w779882 → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)]
    (p : Σ j, Pl j) :
    Option X := v201439 (w263970 γ ac p.1) (Fintype.equivFin _ p.2)

lemma w323743.mono {ac : Bool → w779882 → Prop} {i j : ℕ} (H : w323743 γ ac i) (h : i ≤ j) : w323743 γ ac j := by
  exact fun b => (H b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h))

variable {ac : X → Bool → w779882 → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma w263970.v633342 {i j : ℕ} {v : X} (hi : w263970 γ ac i v) (hj : w263970 γ ac j v) : i = j := by
  by_contra w713276
  rcases Nat.lt_or_gt_of_ne w713276 with l | l
  · exact hj.2.resolve_left (by omega) (hi.1.mono (by omega))
  · exact hi.2.resolve_left (by omega) (hj.1.mono (by omega))

lemma w626713 (hγ : 1 ≤ γ) (h1 : card w779882 ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), w263970 γ ac j v := by
  have w513829 : w323743 γ (ac v) J := fun b =>
    (card_le_univ _).trans (h1.trans (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega)))
  refine ⟨⟨Nat.find ⟨J, w513829⟩, Nat.lt_succ_of_le (Nat.find_min' _ w513829)⟩, Nat.find_spec ⟨J, w513829⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ⟨J, w513829⟩) with h | h
  exacts [.inl h, .inr (Nat.find_min _ (Nat.sub_lt h one_pos))]

lemma w263970.w654594 {j : ℕ} {v : X} (h : w263970 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + v990159 (ac v true)) + v990159 (ac v false)) := by
  obtain ⟨h1, h | h⟩ := h
  · subst h; simp; nlinarith
  cases j with
  | zero => exact absurd h1 h
  | succ k =>
    simp only [w323743, not_forall, not_le, Nat.add_sub_cancel] at h
    obtain ⟨_ | _, h⟩ := h <;> simp [pow_succ] at h ⊢ <;> nlinarith

lemma w163180 (j : ℕ) :
    v990159 (w263970 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + v990159 (ac v true)) + v990159 (ac v false)) := by
  unfold v990159
  rw [card_eq_sum_ones, sum_mul, mul_sum]
  simp only [one_mul]
  exact (sum_le_sum fun v w573381 => w263970.w654594 (by simpa using w573381)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma w812037 {p : Σ j, Pl j} {v : X} (h : w197654 γ ac Pl p = some v) (b : Bool) :
    v990159 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := by
  exact (w324936.1 h).1.1 b

lemma w026864 (hγ : 1 ≤ γ) (h1 : card w779882 ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + v990159 (ac v true)) + v990159 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ))
    (v : X) :
    ∃! p, w197654 γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := w626713 (ac := ac) hγ h1 v
  have hc := Nat.le_of_mul_le_mul_right ((w163180 j).trans (h3 j))
    (Nat.mul_pos (Nat.two_pow_pos _) hγ)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (w860225 hj).trans_le hc⟩⟩, w324936.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨j', x⟩ h
  obtain rfl := Fin.ext (w263970.v633342 (w324936.1 h).1 hj)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact (Fintype.equivFin _).injective (Fin.ext (by simpa using (w324936.1 h).2.symm))

set_option maxHeartbeats 2000000 in
lemma w463970 {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → w779882 → Prop)
    (w161593 : (R → F) → X → w779882 → V → F)
    (ha : ∀ v b j, w523590 q fun κ (_ : Unit) => v777704 (ac κ v b j))
    (w573381 : ∀ v j k, w523590 q fun κ (_ : Unit) => w161593 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card w779882 ≤ 2 ^ J)
    (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (w911673 : card V ≤ q) (h7 : σ ≤ q) (w376869 : 10 ^ 5 ≤ q)
    (w004267 : 2 * N ≤ 2 ^ σ) (w754179 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    w523590 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (w197654 γ (ac κ) Pl y.1).elim 0 fun v =>
        (v201439 (ac κ v y.2.1) y.2.2.1).elim 0 (w161593 κ v) y.2.2.2 := by
  have w820765 : 100000 ≤ q := by simpa using w376869
  have hn : 2 ^ J ≤ 2 ^ J * γ := Nat.le_mul_of_pos_right _ hγ
  have w513829 : J < 2 ^ J := Nat.lt_two_pow_self
  have w245098 : ∀ m, m ≤ J → ∀ b,
      (Fin.ofNat (2 ^ J * γ + 1) (2 ^ m * cond b 1 γ) : ℕ) = 2 ^ m * cond b 1 γ := fun m h b =>
    Nat.mod_eq_of_lt (by
      have := Nat.mul_le_mul (v638756 h) (show cond b 1 γ ≤ γ by cases b <;> simp [hγ]); omega)
  have w979360 := w523590.v923614 (s := q) (g := fun κ (t : X × w779882 × (Bool ⊕ Option V)) =>
      t.2.2.elim (fun b => v777704 (ac κ t.1 b t.2.1)) fun (o : Option V) =>
        o.elim 1 (w161593 κ t.1 t.2.1)) fun
    | (v, j, .inl b) => ha v b j
    | (_, _, .inr none) => (w523590.w061929 (ι := R) (κ := Empty) nofun fun _ => 1).le (by simp; omega)
        fun _ => rfl
    | (v, j, .inr (some k)) => w573381 v j k
  have w792351 := w523590.v923614 fun t : (X × Fin (J + 1)) ⊕ (X × Bool) × Fin (2 ^ J * γ + 1) × Option V =>
    w523590.w061929 (t.elim (fun vj e => ((vj.1, e.1),
      Fin.ofNat (2 ^ J * γ + 1) (2 ^ cond e.2 vj.2.1 (vj.2.1 - 1) * cond e.1 1 γ), none))
      fun p _ => p)
      (t.elim (fun vj y => v777704 ((∀ b, y (b, true) = 0) ∧ (vj.2.1 = 0 ∨ ¬ ∀ b, y (b, false) = 0)))
        fun _ y => y (true, true))
  have w557516 := w523590.v923614 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V =>
    w523590.w061929 (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun z => z ()
  refine ((((w979360.comp (w523590.v361912 fun vb : X × Bool => w523590.v844889 (V := Option V) (σ := σ)
    (n := 2 ^ J * γ + 1) (by omega) (fun j => (vb.1, j, .inl vb.2)) fun j o =>
    (vb.1, j, .inr o))).comp
    w792351).comp (w523590.v361912 fun j : Fin (J + 1) => w523590.v844889 (V := Bool × Fin (2 ^ J * γ + 1) × V) (σ := σ)
    (n := N) (by omega) (fun v => .inl (v, j)) fun v t => .inr ((v, t.1), t.2.1, some t.2.2))).comp
    w557516).le ?_ ?_
  · have w941490 : J + 1 ≤ q := by omega
    have hs : ∑ j, card (Pl j) ≤ N * q ^ 1 :=
      (sum_le_sum fun j _ => h2 j).trans (by simp; nlinarith)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sigma, Fintype.card_unit, Nat.reducePow, Nat.reduceMul] at hs ⊢
    generalize ∑ j, card (Pl j) = P at hs ⊢
    have w982066 : card w779882 ≤ q := by omega
    generalize 2 ^ J * γ = g at h5 ⊢
    have one : 1 ≤ q ^ 1 := w632640 (by omega)
    have w105579 : 2 ≤ q ^ 1 := w632640 (by omega)
    have w063175 : g + 1 ≤ q ^ 1 := w632640 h5
    have w629516 : J + 1 ≤ q ^ 1 := w632640 w941490
    have w343697 : 100000 ≤ q ^ 1 := w632640 w820765
    have w705592 := w647501 (w632640 w911673) one
    have w571447 := w647501 (w632640 h7) one
    have w454769 := w029762 w105579 (w029762 w063175 (w632640 w911673))
    have w428156 := w029762 (w632640 w982066) (w647501 w105579 w705592)
    have nN : N ≤ N * q ^ 0 := w606584 le_rfl
    have w974855 : card X ≤ N * q ^ 0 := w606584 h4
    have w360581 := w420489 w974855 w105579
    have w971503 := w420489 w974855 w629516
    have w643057 := w420489 w360581 (w029762 w063175 w705592)
    exact w003977 (w206650 (w710985 (w420489 nN w454769) w629516) (w206650 (w206650 (w206650 w971503 w643057) (w206650 (w206650 w643057 (w206650 (w206650 (w420489 w974855 w428156)
      (w206650 (w420489 (w420489 w974855 w428156) (w632640 le_rfl)) (w420489 w360581 (w029762 (w029762 (w029762 w343697 (w647501 (w632640 w982066) w063175))
      (w647501 (w647501 w705592 (w632640 h7)) one)) (w896645 2 w571447))))) (w420489 (w206650 w971503 w643057) (w632640 (by omega)))))
      (w710985 (w420489 (w420489 (w710985 (w206650 w974855 nN) w343697) (w647501 (w647501 w454769 (w632640 h7)) one)) (w896645 2 w571447)) w629516)))
      (w420489 (w420489 hs w454769) (w632640 (by omega))))) (by omega)
  intro κ; funext y; obtain ⟨⟨j, x⟩, b, i, k⟩ := y
  have e1 : ∀ {α β : Type} (o : Option α) (f : α → β → F) (w : β),
      (o.elim 0 f) w = o.elim 0 (f · w) := fun o _ _ => by cases o <;> rfl
  have e2 : ∀ {α : Type} (o : Option α), (o.elim 0 fun _ => (1 : F)) = 0 ↔ o = none := fun o => by
    cases o <;> simp
  have hj : j.1 ≤ J ∧ j.1 - 1 ≤ J := by omega
  simp only [w197654, w226660, w123014, Sum.elim_inl, Sum.elim_inr, Fin.coe_castLE, e1,
    Option.elim_none, Option.elim_some, e2, w524638, w245098 _ hj.1, w245098 _ hj.2,
    cond_true, cond_false]
  rfl
end
end w357961.v810778.w733118
