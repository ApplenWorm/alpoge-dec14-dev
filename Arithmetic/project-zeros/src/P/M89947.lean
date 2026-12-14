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
  refine .w237201 id (fun ((b, k), k') => b.map (fun z => ((z, k), k')) fun z => ((z, k), k'))
    (fun a b => ?_) fun _ => le_rfl
  rcases a with a | a <;> rcases b with ⟨⟨b | b, _⟩, _⟩ <;> funext k x <;> simp [w943200.add]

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
  refine ⟨Sum.elim (fun a a' => if a' = .inl a then 1 else 0)
      fun i a' => (if a' = .inl (J i) then 1 else 0) - if a' = .inr i then 1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b ∧ c.1.2 = c.2 then 1 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0,
    fun a b k x => ?_, fun a a' h => ?_⟩
  · simp only [Fintype.sum_sum_type, mul_assoc, ← mul_sum]
    rcases a with a | i <;> rcases b with b | c <;> simp [w881442, w943200.add] <;>
      first
      | rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
      | rw [sum_eq_single ((b, k), k) (fun ⟨⟨_, _⟩, _⟩ _ _ => by grind) (by simp)]; simp
  · rcases a with a | i <;> rcases a' with a' | a' <;> simp_all [w881442, w943200.add]

variable {F : Flat} {h s G : ℝ}

theorem w715167 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.v121055 J).w263080 K) (w881442 Y J) := fun Z => by
  rw [one_mul]
  refine (w311164 F (w881442 Y J ⊞ Z) (Sum.elim (Sum.elim 1 0) 1) (Sum.elim (Sum.elim 0 1) 0) 1
      (fun a b k x hx => ?_) hG).trans'
    (v949032.w222813 F (.w237201 id id (fun a b => ?_) fun _ => le_rfl) hG) <;>
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try funext k x) <;>
    simp_all [w881442, w943200.add]

theorem v254319 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.v121055 J).w263080 K) (Y.w263080 K ⊞ Y.v121055 J) :=
  (w715167 Y J hG).w576345 (w935277 Y J) zero_le_one hG

end w357961.v174784.w142066.w943200
