module

public import P.M62709
public import P.M41421

@[expose] public section

namespace w357961.v810778.v900361.v895175
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D w886607 X Λ W : Type} [Fintype D] [Fintype w886607] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev w227138 (D w886607 : Type) := D × w084172 D w886607 × w084172 D w886607

section cells
variable (cl : w227138 D w886607 → Bool → Fin z → Λ) (g : w161820 D w886607)
def w905775 : Fin 4 → Fin z → Λ := ![cl (v994369 g) false, cl (v357555 g) false, cl (v994369 g) true, cl (v357555 g) true]
def w383179 (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ :=
  w905775 cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - w910061 s * 4)))
def w599612 (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![w633581 (!b) false false, w633581 (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev w823596 (D w886607 Λ : Type) (z : ℕ) := Λ ⊕ (w161820 D w886607 × Fin 4) × Bool × Fin z
def v276023 (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : w823596 D w886607 Λ z :=
  let v := w599612 b p t
  let u := cond t (.inl (w383179 cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (w905775 cl g v j), .inl (w905775 cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : w227138 D w886607 → Bool → Fin z → Λ) (n : w227138 D w886607 → X → ℕ)
def w908756 (g : w161820 D w886607) (v : Fin 4) (o : X) : X × w084172 D w886607 := (v424036 π g v o, w733344 g v)
lemma w618985 (g : w161820 D w886607) (v) : (w908756 π g v).Injective := by
  exact fun x y h => (v424036 π g v).injective (congrArg Prod.fst h)
def w377696 (o : X) (g : w161820 D w886607) : ℕ × ℕ := (n (v994369 g) o, n (v357555 g) o)
def w433116 (a : X × w084172 D w886607 → Λ → W) : Prop :=
  (∀ (k : w050441 D w886607) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (v994369 g) o - w910061 (w377696 n o g) * 4 →
      a (w908756 π g 0 o) (w905775 cl g 0 j) = a (w908756 π g 2 o) (w905775 cl g 2 j)) ∧
    ∀ j : Fin z, j < n (v357555 g) o - w910061 (w377696 n o g) * 4 →
      a (w908756 π g 1 o) (w905775 cl g 1 j) = a (w908756 π g 3 o) (w905775 cl g 3 j)
def w395860 (a : X × w084172 D w886607 → Λ → W) (g : w161820 D w886607) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  w673364 (w383179 cl g (w377696 n o g)) j fun v => a (w908756 π g v o)

variable {π cl n}
lemma w675451 {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega),
    fun p hp => H _ ((Nat.mod_le _ _).trans_lt (by omega))⟩,
    fun ⟨H1, H2⟩ j hj => if h : (j : ℕ) < a - m then H1 j h else ?_⟩
  convert H2 (j - (a - m)) (by omega)
  ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
lemma w572547 {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) := by
  refine ⟨fun H j hj r => H _ (by omega), fun H p hp => ?_⟩
  have := H ⟨p / 4, by omega⟩ (show p / 4 < c by omega) ⟨p % 4, by omega⟩
  simpa [Nat.mod_add_div] using this
lemma w768196 (o : X) (g : w161820 D w886607) :
    w910061 (w377696 n o g) * 4 ≤ n (v994369 g) o ∧ w910061 (w377696 n o g) * 4 ≤ n (v357555 g) o := by
  exact le_min_iff.mp (w145016 _)

lemma w891283 (hn : ∀ k o, n k o ≤ z) (a : X × w084172 D w886607 → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (w855738 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (w855738 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    w433116 π cl n a ∧ ∀ u : (w161820 D w886607 × X) × Fin z, u.2 < w910061 (w377696 n u.1.2 u.1.1) →
      w395860 π cl n a u.1.1 u.1.2 u.2 0 = w395860 π cl n a u.1.1 u.1.2 u.2 2 ∧
      w395860 π cl n a u.1.1 u.1.2 u.2 1 = w395860 π cl n a u.1.1 u.1.2 u.2 3 := by
  simp only [w776957.surjective.forall, Sum.forall, Sum.elim_inl, Sum.elim_inr, w433116, and_assoc,
    Prod.forall (β := Fin z), Prod.forall (β := X)]
  refine and_congr Iff.rfl (forall_and.symm.trans (Iff.trans (forall_congr' fun g =>
    forall_and.symm.trans (Iff.trans (forall_congr' fun o => ?_) forall_and)) forall_and))
  obtain ⟨h0, h1⟩ := w768196 (n := n) o g
  have hc : w910061 (w377696 n o g) ≤ z := by have := hn (v994369 g) o; omega
  rw [w675451 h0 (hn _ _), w675451 h1 (hn _ _), and_and_and_comm]
  simp only [w572547 hc, funext_iff, imp_and, forall_and]
  rfl

abbrev w201609 (D w886607 Λ : Type) (z : ℕ) := (w084172 D w886607 × w084172 D w886607) × w823596 D w886607 Λ z
variable (cl) in
def w460752 (m : w050441 D w886607 → ℕ) (b b' : Bool) (k : w050441 D w886607) (p : Fin 5) : w488775 z (w201609 D w886607 Λ z) :=
  (if p = 0 then m (w649824 b b' k) else 0, (false, true), fun t j =>
    (cond t (w169351 b' k.1.2.2, k.1.2.2) (w169351 b k.1.2.1, k.1.2.1), .inl (cl (w649824 b b' k) t j)))
variable (cl) in
def w990332 (μ : w161820 D w886607 → w236054) (b : Bool) (g : w161820 D w886607) (p : Fin 5) : w488775 z (w201609 D w886607 Λ z) :=
  (v341924 b (μ (v073241 b p g)) p, sd b p, fun t j =>
    ((w733344 (v073241 b p g) (w599612 b p t), w169351 b (w733344 (v073241 b p g) (w599612 b p t))),
      v276023 cl (v073241 b p g) b (μ (v073241 b p g)).1 p t j))
variable (π cl n) in
def w236842 (μ : X → w161820 D w886607 → w236054) (op : X → Bool) (q : w050441 D w886607 ⊕ w161820 D w886607) (p : Fin 5) (o : X) :
    w488775 z (w201609 D w886607 Λ z) :=
  q.elim (fun k => w460752 cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => w990332 cl (μ o) (op o) g p
variable (π) in
def v380217 (b : Bool) (x : X × w084172 D w886607) : X × w084172 D w886607 × w084172 D w886607 :=
  (v075571 π (w169351 b x.2) x.1, x.2, w169351 b x.2)
variable (π cl n) in
def w499679 (μ : X → w161820 D w886607 → w236054) (op : X → Bool) (a : X × w084172 D w886607 → w823596 D w886607 Λ z → W) : Prop :=
  w433116 π cl n (fun x l => a x (.inl l)) ∧
    ∀ g o, w369571 (!op o) (w910061 (μ o g).1) ((μ o g).2 !op o) (w383179 cl g (μ o g).1)
    fun v l => a (w908756 π g v o) (l.map id ((g, v), ·))

variable {μ : X → w161820 D w886607 → w236054} {op : X → Bool}
lemma w181795 (hμ : ∀ o g, (μ o g).1 = w377696 n o g) (a : X → w201609 D w886607 Λ z → W) :
    (∀ q o p (j : Fin z), j < (w236842 π cl n μ op q p o).1 →
      a (w356495 π q (w236842 π cl n μ op q p o).2.1.1 o) ((w236842 π cl n μ op q p o).2.2 false j) =
        a (w356495 π q (w236842 π cl n μ op q p o).2.1.2 o) ((w236842 π cl n μ op q p o).2.2 true j)) ↔
    w499679 π cl n μ op fun x l => a (v380217 π (op x.1) x).1 ((v380217 π (op x.1) x).2, l) := by
  rw [Sum.forall, w499679, w433116, and_assoc]
  refine and_congr ?_ ?_
  · refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    refine Iff.trans ?_ (w553947 (op o) fun d => op (π d o)).surjective.forall.symm
    simp [Fin.forall_fin_succ, w649824, w356495, w236842, w460752, v380217]
  · refine Iff.trans ?_ ((forall_congr' fun g => forall_and).trans forall_and)
    refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    rw [forall_swap, forall_congr' fun p => (w818996 (op o) p).surjective.forall, forall_swap]
    refine forall_congr' fun g => ?_
    simp only [w236842, w990332, Sum.elim_inr, w818996 _ _ g, w369571]
    cases hb : op o <;>
      simp [hb, hμ, Fin.forall_fin_succ, v073241, sd, w599612, w733344, v424036, w356495, v075571, v994369, v357555, v276023, w633581, v341924, v380217,
        w908756, w377696] <;> simp [w169351] <;> tauto

lemma w188716 {M : Type} [AddCommMonoid M] (f : w227138 D w886607 → M) :
    ∑ k, f k = ∑ k : w050441 D w886607, f k + (∑ g, f (v994369 g) + ∑ g, f (v357555 g)) := by
  simp [← w776957.sum_comp f]

lemma w118237 {K : ℕ} (hμ : ∀ o g, (μ o g).1 = w377696 n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * w910061 (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (w236842 π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · simp only [w236842, Sum.elim_inl, w460752]
    split_ifs
    exacts [(hn _ o).trans (by omega), Nat.zero_le _]
  · simp only [w236842, Sum.elim_inr, w990332]
    generalize v073241 (op o) p g = g'
    have h1 := hr o g' (!op o); have h2 := w145016 (μ o g').1
    have := hn (v994369 g') o; have := hn (v357555 g') o
    fin_cases p <;> simp [v341924, hμ, w377696] at h1 h2 ⊢ <;> omega

lemma w876668 (hμ : ∀ o g, (μ o g).1 = w377696 n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * w910061 (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (w236842 π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  have := sum_le_sum fun g (_ : g ∈ univ) =>
    show ∑ p, v341924 (op o) (μ o g) p ≤ 3 * (n (v994369 g) o + n (v357555 g) o) by
      have h1 := hr o g (!op o); have h2 := w145016 (μ o g).1
      simp [Fin.sum_univ_five, v341924, hμ, w377696] at h1 h2 ⊢; omega
  rw [sum_comm, ← sum_congr rfl fun p _ =>
    (w818996 (op o) p).bijective.sum_comp _, sum_comm,
    ← mul_sum, sum_add_distrib] at this
  rw [Fintype.sum_sum_type, w188716,
    ← (w553947 (op o) fun d => op (π d o)).bijective.sum_comp fun k : w050441 D w886607 => n k o]
  simp [w236842, w460752, w990332]; omega

abbrev v490912 (q : w050441 D w886607 ⊕ w161820 D w886607) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma w093625 (o : X) : ∑ q, (∑ p, ((w236842 π cl n μ op q p o).v204373 : ℝ)) ^ 2 / v490912 q =
    (∑ k : w050441 D w886607, (n k o : ℝ) ^ 2) / 640 + w353121 (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type, w353121, sum_div, sum_div]
  congr 1
  simp [w236842, w460752, w488775.v204373]
  exact (w553947 (op o) fun d => op (π d o)).bijective.sum_comp
    fun k : w050441 D w886607 => (n k o : ℝ) ^ 2 / 640

end
end w357961.v810778.v900361.v895175
