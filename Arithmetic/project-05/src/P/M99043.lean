module

public import P.M05191
public import P.M33991

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w127556
open Flat (w844658)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem w001698 (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    w598649 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [w598649, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def w784104 (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := w598649 T A fun p => x (h p) p.1

theorem w977284 [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : w784104 h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [w784104, w001698 T (Classical.arbitrary A)] using hx

theorem w480544 {Q : Type} (F : v412880 Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (w156992 (w598649 T A) (y ∘ h)) ≤ F.val (w156992 (w784104 h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.v163401 (v949032.v121055 (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (w598649 T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, w001698 T a₀]
    refine ite_eq_right fun w264725 => hz fun p v a ha => ?_
    have h1 := w264725 v a
    have h2 := w264725 v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem w074134 {K : B → Set v297605} (hK : ∀ b, (K b).Finite) (w713276 : ∀ b, (K b).Nonempty) (s : Finset B) :
    w772680 (∑ b ∈ s, K b) = ∑ b ∈ s, w772680 (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, w713276 b⟩
  induction s using Finset.induction_on with
  | empty => exact w809100 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, w509988 (hK b).isBounded (hsum s).1.isBounded (w713276 b) (hsum s).2, ih]

abbrev v445622 (node : A → B) : Type := ∀ b, {a // node a = b}

theorem w241977 {node : A → B} (hn : Function.Surjective node) : Nonempty (v445622 node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem w554825 [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → v297605) : w844658 (fun a : v445622 node => ∑ b, pos (a b)) = ∑ b, w772680 (v746049 node pos b) := by
  rw [w661398, ← w074134 (K := v746049 node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg w772680 (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem w227345 (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → v297605)
    (pos : A → v297605) (b : B) :
    G.val (w156992 (w472680 (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      w772680 (v746049 node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.w463904, G.w385255, w661398]
  congr 2
  ext p
  simp [v746049]

theorem w902611 (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → v297605)
    (o : ι → v297605) (w258636 : V → v297605) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • w258636 v) :
    Fintype.card ι * G.val (w156992 T w258636) ≤ ∑ i, G.val (w156992 T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.v851777 T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have w850081 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = w258636 := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have w592256 : ∀ i, G.val (w156992 T fun v => y i v + -o i) = G.val (w156992 T (y i)) := fun i =>
    G.v414582 (w156992 T (y i)) _
  simp only [w850081, w592256, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end w357961.v174784.w127556
