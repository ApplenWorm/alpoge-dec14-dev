module

public import P.M76178

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066.w943200
variable {H : w501933} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def w263080 (K : Type) [Fintype K] (P : w943200 H K') : w943200 H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def v121055 (Y : w943200 H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : w943200 H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem w083263 (P P' : w943200 H K') : ((P ⊞ P').w263080 K).v949032 (P.w263080 K ⊞ P'.w263080 K) := by
  refine .w237201 id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

variable (Y : w943200 H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def w881442 : w943200 H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.w263080 K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.v121055 J).w263080 K).T i b
  w := Sum.elim Y.w (Y.v121055 J).w

theorem w935277 : (w881442 Y J).v949032 (Y.w263080 K ⊞ Y.v121055 J) := by
  classical
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.v121055 J).w (ite_ne_right_iff.1 h).1).ge

variable {F : Flat} {h s G : ℝ}

theorem w715167 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.v121055 J).w263080 K) (w881442 Y J) := by
  intro Z
  let α : (w881442 Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (w881442 Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (v949032.w222813 F ?_ hG) (w311164 F (w881442 Y J ⊞ Z) α β 1 ?_ hG)
  · refine .w237201 id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem v254319 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.v121055 J).w263080 K) (Y.w263080 K ⊞ Y.v121055 J) :=
  (w715167 Y J hG).w576345 (w935277 Y J) zero_le_one hG

end w357961.v174784.w142066.w943200
