module

public import P.M13061
public import P.M54500

@[expose] public section

open Finset

namespace w357961.w417094
open v651840

theorem w542126 {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure v232698 (P Z Ω : Type) [Fintype Ω] where
  O : w724855
  F : v412880 P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.v974137 O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace v232698
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : v232698 P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (w156992 B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  Real.exp (v463997 D.F D.w D.σ (w156992 T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem w117586 : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.v881741 _) one_pos

omit [Fintype Z] [DecidableEq Z] in
theorem w686069 (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem w748532 {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (w595371 B B') = D.φ B * D.φ B' := by
  simp only [φ, D.F.mul _ _ _ h h', add_div, Real.exp_add]

theorem w886436 : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem w808136 {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) :
    D.u T = Real.exp (v463997 D.F D.w D.σ (w156992 T id) / D.G) :=
  if_neg h

theorem v317274 (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u; split_ifs <;> positivity

theorem w817940 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : v949032 S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.w886436.trans_le (D.v317274 T)
  rw [D.w808136 hS, D.w808136 (h.v915263 hS), Real.exp_le_exp, div_le_div_iff_of_pos_right D.w117586]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.v663963 _).v163401 h id) (D.nonneg ω)

theorem w726060 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (w595371 S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show w595371 (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, w886436]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show w595371 S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, w886436]
  rw [D.w808136 (w085598 hS hT), D.w808136 hS, D.w808136 hT, w410231 _ _ hS hT, add_div,
    Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem w417698 (x : w048932 P) : v463997 D.F D.w D.σ (w156992 x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem w881140 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.w808136 (w081962 h _)]
  exact congrArg (fun a => Real.exp (a / D.G))
    ((w693421 D.F D.σ (w156992 B Sum.inl)).trans (D.w417698 (w156992 B id)))

def w179684 (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem w179684.self (h : Integral T) : D.w179684 T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem w179684.mono (h : D.w179684 T r) (hr : r ≤ r') : D.w179684 T r' := by
  obtain ⟨ι, _, S, e, hi, hs⟩ := h
  exact ⟨ι, _, S, e, hi, hs.trans hr⟩

theorem w179684.v479103 (h : D.w179684 T r) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, hs⟩ := h
  exact (sum_nonneg fun _ _ => D.v317274 _).trans hs

theorem w179684.v950772 (h : D.w179684 T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp [hn]⟩

theorem w179684.add (h : D.w179684 T r) (h' : D.w179684 T' r') : D.w179684 (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp [Fintype.sum_sum_type], Sum.rec hi hi',
    by simpa [Fintype.sum_sum_type] using add_le_add hs hs'⟩

theorem w179684.w925159 (h : D.w179684 T r) (hW : w356815 W T) : D.w179684 W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => w488702 (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => w356815.v950772 ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.w817940 ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, w776273]

protected theorem w179684.w595371 (h : D.w179684 T r) (hW : Integral W) :
    D.w179684 (w595371 T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => w595371 (S j) W, funext fun z => ?_, fun j => (hi j).w595371 hW, ?_⟩
  · simp [w595371, sum_mul]
  · simpa [w726060, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.v317274 W)

variable [Nonempty P]

theorem w179684.le {B : (∀ p, X p) → ℚ} (h : D.w179684 T r) (hB : B ≠ 0)
    (hle : w451035 D.O (push Sum.inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [w542126 _ fun j (hj : S j ≠ 0) => hj] at hle
  rw [w542126 (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.w886436)] at hs
  refine (w257366 (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.w117586).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => (D.w808136 j.2).symm

theorem w179684.w260364 {S S' : (∀ v, Y'' v) → ℚ} (h : D.w179684 T r) (h' : D.w179684 W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : w451035 D.O S T) (hS' : w451035 D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, w451035 D.O (S + S') U ∧ D.w179684 U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨w₀, -⟩ := Function.ne_iff.1 hW
  obtain ⟨T₁, hT₁, w294984⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, w356815 T₁ T ∧ v949032 T T₁ :=
    ⟨_, w356815.v121055 (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => Prod.fst) fun _ => rfl,
      (w356815.sub' (fun v y => (y, w₀ v)) fun y => by simp).v163401⟩
  obtain ⟨W₁, hW₁, w021946⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, w356815 W₁ W ∧ v949032 W W₁ :=
    ⟨_, w356815.v121055 (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => Prod.snd) fun _ => rfl,
      (w356815.sub' (fun v y => (t₀ v, y)) fun y => by simp).v163401⟩
  have w769206 := hT₁.v950772 h.v950772
  have w990987 := hW₁.v950772 h'.v950772
  obtain ⟨R, hR, w184270⟩ := w397512 fun b => cond b T₁ W₁
  refine ⟨w264436 fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using w451035.w482530 (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨w990987, w021946.v915263 hW⟩, w769206, w294984.v915263 hT⟩)
      (Bool.forall_bool.2 ⟨hS'.w551437 w990987 w021946, hS.w551437 w769206 w294984⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.w925159 ((w184270 true).trans hT₁)).add (h'.w925159 ((w184270 false).trans hW₁))

end v232698

end w357961.w417094
