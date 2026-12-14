module

public import P.M13061
public import P.M54500

@[expose] public section

open Finset

namespace w357961.w417094
open v651840

theorem w542126 {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure v232698 (P Z Ω : Type) [Fintype Ω] where
  O : w724855
  F : v412880 P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.v974137 O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace v232698
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : v232698 P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (w156992 B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (v463997 D.F D.w D.σ (w156992 T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem w117586 : 0 < D.G := by linarith [D.F.v881741 (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem w686069 (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem w748532 {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (w595371 B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem w886436 : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem w808136 {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (v463997 D.F D.w D.σ (w156992 T id) / D.G) := by
  simp [u, h]

theorem v317274 (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem w817940 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : v949032 S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.w886436.trans_le (D.v317274 T)
  rw [D.w808136 hS, D.w808136 (h.v915263 hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (v412880.v163401 _ h id) (D.nonneg ω)) D.w117586.le

theorem w726060 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (w595371 S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show w595371 (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, w886436, w886436, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show w595371 S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, w886436, w886436, mul_zero]
  rw [D.w808136 (w085598 hS hT), D.w808136 hS, D.w808136 hT, w410231 _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem w417698 (x : w048932 P) : v463997 D.F D.w D.σ (w156992 x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem w881140 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.w808136 (w081962 h _), w693421 D.F D.σ (w156992 B Sum.inl), φ, ← D.w417698 (w156992 B id)]
  rfl

def w179684 (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem w179684.self (h : Integral T) : D.w179684 T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem w179684.mono (h : D.w179684 T r) (hr : r ≤ r') : D.w179684 T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem w179684.v479103 (h : D.w179684 T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.v317274 _).trans hu

theorem w179684.v950772 (h : D.w179684 T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem w179684.add (h : D.w179684 T r) (h' : D.w179684 T' r') : D.w179684 (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem w179684.w925159 (h : D.w179684 T r) (hW : w356815 W T) : D.w179684 W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, w356815 (w488702 (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (w776273 ..), fun j => (hres j).v950772 (hS j),
    (sum_le_sum fun j _ => D.w817940 (hres j).v163401).trans hu⟩

protected theorem w179684.w595371 (h : D.w179684 T r) (hW : Integral W) : D.w179684 (w595371 T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => w595371 (S j) W, funext fun z => by simp [w595371, sum_mul], fun j => (hS j).w595371 hW, ?_⟩
  simp only [w726060, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.v317274 W)

variable [Nonempty P]

theorem w179684.le {B : (∀ p, X p) → ℚ} (h : D.w179684 T r) (hB : B ≠ 0) (hle : w451035 D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [w542126 (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [w542126 (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, w886436])] at hu
  have hsum := w257366 D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.w117586
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.w808136 j.2]
  rfl

theorem w179684.w260364 {S S' : (∀ v, Y'' v) → ℚ} (h : D.w179684 T r) (h' : D.w179684 W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : w451035 D.O S T) (hS' : w451035 D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, w451035 D.O (S + S') U ∧ D.w179684 U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.w179684 (R true) r := h.w925159 (w356815.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.w179684 (R false) r' := h'.w925159 (w356815.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : v949032 T (R true) := v949032.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : v949032 W (R false) := v949032.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := w451035.w482530 (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.v950772, r₂.v915263 hW⟩, h₁.v950772, r₁.v915263 hT⟩)
    (Bool.forall_bool.2 ⟨hS'.w551437 h₂.v950772 r₂, hS.w551437 h₁.v950772 r₁⟩)
  obtain ⟨R', hR', hres⟩ := w397512 (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.w925159 (hres true)).add (h₂.w925159 (hres false))⟩

end v232698

end w357961.w417094
