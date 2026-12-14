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
    w598649 T A z =
      if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [w598649, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr ⟨fun h v a => h (v, a), fun h p => h p.1 p.2⟩ rfl rfl
  · exact fun x _ hx => if_neg fun h => hx (funext fun v => (h (v, a₀)).symm)
  · simp

def w784104 (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ :=
  w598649 T A fun p => x (h p) p.1

theorem w977284 [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    w784104 h T ≠ 0 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x₀, ?_⟩
  simpa [w784104, w001698 T a₀] using hx

theorem w480544 {Q : Type} (F : v412880 Q) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (w156992 (w598649 T A) (y ∘ h)) ≤ F.val (w156992 (w784104 h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let σ : P → V → A := fun p v => Classical.epsilon fun a => h (v, a) = p
  have hσ : ∀ v a, h (v, σ (h (v, a)) v) = h (v, a) := fun v a =>
    Classical.epsilon_spec (p := fun a' => h (v, a') = h (v, a)) ⟨a, rfl⟩
  rw [← F.push']
  refine F.v163401 (v949032.v121055 (fun p w => if ∀ q, h q = p → w q = w (q.1, σ p q.1) then 1 else 0)
    (fun p w v => w (v, σ p v)) fun z => ?_) y
  simp only [w357961.push, w784104, Fintype.prod_boole]
  by_cases hA : ∀ p q, h q = p → z p q = z p (q.1, σ p q.1)
  · rw [if_pos hA, one_mul]
    congr 1
    funext q
    exact hA _ q rfl
  · rw [if_neg hA, zero_mul, w001698 T a₀]
    push_neg at hA
    obtain ⟨p, ⟨v, a⟩, rfl, hq⟩ := hA
    refine if_neg fun hc => hq ?_
    have h1 := (hc v a).trans (hc v (σ (h (v, a)) v)).symm
    simp only [hσ] at h1
    exact h1

open Pointwise in
theorem w074134 {K : B → Set v297605} (hK : ∀ b, (K b).Finite) (w713276 : ∀ b, (K b).Nonempty)
    (s : Finset B) :
    w772680 (∑ b ∈ s, K b) = ∑ b ∈ s, w772680 (K b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← Set.singleton_zero, w809100]
  | @insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, w509988 (hK b).isBounded
      (sum_induction K (·.Finite) (fun _ _ => Set.Finite.add) Set.finite_zero
        fun b _ => hK b).isBounded (w713276 b)
      (sum_induction K (·.Nonempty) (fun _ _ => Set.Nonempty.add) Set.zero_nonempty
        fun b _ => w713276 b), ih]

abbrev v445622 (node : A → B) : Type := ∀ b, {a // node a = b}

theorem w241977 {node : A → B} (hn : Function.Surjective node) :
    Nonempty (v445622 node) :=
  ⟨fun b => ⟨_, (hn b).choose_spec⟩⟩

open Pointwise in
theorem w554825 [Fintype A] [Fintype B] [DecidableEq B] {node : A → B}
    (hn : Function.Surjective node)
    (pos : A → v297605) : w844658 (fun a : v445622 node => ∑ b, pos (a b)) = ∑ b, w772680 (v746049 node pos b) := by
  rw [w661398, ← w074134 (K := v746049 node pos) (fun b => (Set.toFinite _).image pos)
    (fun b => (hn b).elim fun a ha => ⟨pos a, a, ha, rfl⟩) univ]
  congr 1
  ext p
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose f hf hfg using hg
    exact ⟨fun b => ⟨f b, hf b⟩, sum_congr rfl fun b _ => hfg b⟩

theorem w227345 (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A]
    [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node)
    (y : P → v297605)
    (pos : A → v297605) (b : B) :
    G.val (w156992 (w472680 (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      w772680 (v746049 node pos b) * Real.log (Fintype.card M) := by
  obtain ⟨a₀, ha₀⟩ := hn b
  haveI : Nonempty ((({a | node a = b} : Finset A).map .inr : Finset (P ⊕ A))) :=
    ⟨⟨.inr a₀, by simp [ha₀]⟩⟩
  rw [G.w463904, G.w385255, w661398]
  congr 2
  ext p
  simp [v746049]

theorem w902611 (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ)
    (y : ι → V → v297605)
    (o : ι → v297605) (w258636 : V → v297605) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • w258636 v) :
    Fintype.card ι * G.val (w156992 T w258636) ≤ ∑ i, G.val (w156992 T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have w895458 : w258636 = ∑ i, (Fintype.card ι : ℝ)⁻¹ • fun v => y i v - o i := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, hm, smul_smul, inv_mul_cancel₀ hN.ne',
      one_smul]
  have ht : ∀ i, G.val (w156992 T fun v => y i v - o i) = G.val (w156992 T (y i)) := fun i => by
    simpa [sub_eq_add_neg] using G.v414582 (w156992 T (y i)) (-o i)
  have h := (G.v851777 T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v - o i) (fun _ _ => inv_nonneg.2 hN.le)
    (by simp [hN.ne'])
    fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at h
  rw [← w895458] at h
  simp only [ht, ← mul_sum] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' hN] at h

end w357961.v174784.w127556
