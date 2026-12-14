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

lemma w531093 {S : w779882 → Prop} {n : ℕ} (h : v990159 S ≤ n) (j : w779882) : S j ↔ ∃ s : Fin n, v201439 S s = some j :=
  ⟨fun a => ⟨⟨_, (w860225 a).trans_le h⟩, w324936.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (w324936.1 a).1⟩

lemma w241858 {S : w779882 → Prop} {i i' : ℕ} {j : w779882} (h : v201439 S i = some j) (h' : v201439 S i' = some j) : i = i' :=
  (w324936.1 h).2.symm.trans (w324936.1 h').2

def w323743 (γ : ℕ) (ac : Bool → w779882 → Prop) (j : ℕ) : Prop := ∀ b, v990159 (ac b) ≤ 2 ^ j * cond b 1 γ
def w263970 (γ : ℕ) (ac : X → Bool → w779882 → Prop) (j : ℕ) (v : X) : Prop :=
  w323743 γ (ac v) j ∧ (j = 0 ∨ ¬ w323743 γ (ac v) (j - 1))
def w197654 (γ : ℕ) (ac : X → Bool → w779882 → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := v201439 (w263970 γ ac p.1) (Fintype.equivFin _ p.2)

lemma w323743.mono {ac : Bool → w779882 → Prop} {i j : ℕ} (H : w323743 γ ac i) (h : i ≤ j) : w323743 γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (v638756 h))

variable {ac : X → Bool → w779882 → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma w263970.v633342 {i j : ℕ} {v : X} (hi : w263970 γ ac i v) (hj : w263970 γ ac j v) : i = j := by
  have k : ∀ i j, w263970 γ ac i v → w263970 γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma w626713 (hγ : 1 ≤ γ) (h1 : card w779882 ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), w263970 γ ac j v := by
  have e : w323743 γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma w263970.w654594 {j : ℕ} {v : X} (h : w263970 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + v990159 (ac v true)) + v990159 (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * v990159 (ac v true))]

lemma w163180 (j : ℕ) :
    v990159 (w263970 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + v990159 (ac v true)) + v990159 (ac v false)) := by
  rw [v990159, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.w654594
  · simp

lemma w812037 {p : Σ j, Pl j} {v : X} (h : w197654 γ ac Pl p = some v) (b : Bool) :
    v990159 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (w324936.1 h).1.1 b

lemma w026864 (hγ : 1 ≤ γ) (h1 : card w779882 ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + v990159 (ac v true)) + v990159 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, w197654 γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := w626713 (ac := ac) hγ h1 v
  have hcap : v990159 (w263970 γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((w163180 j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (w860225 hj).trans_le hcap⟩⟩, w324936.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := w324936.1 h
  obtain rfl : i = j := Fin.ext (hi.v633342 hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma w463970 {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → w779882 → Prop) (w161593 : (R → F) → X → w779882 → V → F)
    (ha : ∀ v b j, w523590 q fun κ (_ : Unit) => v777704 (ac κ v b j)) (w573381 : ∀ v j k, w523590 q fun κ (_ : Unit) => w161593 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card w779882 ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (w911673 : card V ≤ q) (h7 : σ ≤ q) (w376869 : 10 ^ 5 ≤ q)
    (w004267 : 2 * N ≤ 2 ^ σ) (w754179 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    w523590 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (w197654 γ (ac κ) Pl y.1).elim 0 fun v => (v201439 (ac κ v y.2.1) y.2.2.1).elim 0 (w161593 κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (v638756 hj) (by cases b <;> simp [hγ]))
  have w513829 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := w523590.v923614 (s := q) (g := fun κ (y : X × w779882 × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => v777704 (ac κ y.1 b y.2.1)) fun o => o.elim 1 (w161593 κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (w523590.w061929 Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, w573381 ..])
  have g2 := g1.comp (w523590.v361912 fun y : X × Bool => w523590.v844889 (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have w731638 := g2.comp (w523590.v923614 (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => v777704 ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact w523590.w061929 (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => v777704 ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (w523590.w061929 (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have w969539 := w731638.comp (w523590.v361912 fun j : Fin (J + 1) => w523590.v844889 (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have w120277 := w969539.comp (w523590.v923614 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => w523590.w061929
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine w120277.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card w779882 ≤ q := by omega
    clear g1 g2 w731638 w969539 w120277
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((v201439 (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (w161593 κ v j)) none = 0) =
      (v990159 (ac κ v b) ≤ i) := fun v b i => by rw [← w524638]; cases v201439 (ac κ v b) i <;> simp
  simp only [w226660, Sum.elim_inl, Sum.elim_inr, w123014, e, Fin.val_castLE]
  change (v201439 (w263970 γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (v201439 (w263970 γ (ac κ) _) _) _ _ _
  cases v201439 (w263970 γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases v201439 (ac κ _ _) _ <;> rfl

end
end w357961.v810778.w733118
