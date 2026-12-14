import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M72952
import P.M47118
import P.M82723

namespace w242173.w954241

open w217432

theorem w087431 {Ω : Type} [Field Ω] {v v' : ℕ → Ω} (t : v425721)
    (h : ∀ i ≤ t.v775217, v i = v' i) : t.eval v = t.eval v' := by
  induction t with
  | var i => exact h i (Nat.right_le_pair _ _)
  | nat n => rfl
  | add a b ia ib =>
    simp only [v425721.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | mul a b ia ib =>
    simp only [v425721.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | neg a ia =>
    simp only [v425721.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]
  | inv a ia =>
    simp only [v425721.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]

theorem w040889 (L : List ℕ) (i : ℕ) : L.getD i 0 ≤ Encodable.encode L := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact ((ih i).trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

theorem w717906 {p : ℕ} [Fact p.Prime] (φ : w651995) {v v' : ℕ → PadicAlgCl p}
    (h : ∀ i ≤ φ.v775217, v i = v' i) : φ.v795985 p v ↔ φ.v795985 p v' := by
  have l := @Nat.left_le_pair
  have r := @Nat.right_le_pair
  induction φ generalizing v v' with
  | eq a b =>
    simp only [w651995.v795985]
    rw [w087431 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      w087431 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a => simp only [w651995.v795985]; rw [w087431 a fun i hi => h i (hi.trans (r _ _))]
  | int a => simp only [w651995.v795985]; rw [w087431 a fun i hi => h i (hi.trans (r _ _))]
  | not φ ih => exact not_congr (ih fun i hi => h i (hi.trans (r _ _)))
  | and φ ψ w674330 w399631 =>
    exact and_congr (w674330 fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (w399631 fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex φ ih =>
    refine exists_congr fun x => ih fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | w876644 L φ _ =>
    simp only [w651995.v795985]
    rw [show (fun i => v (L.getD i 0)) = fun i => v' (L.getD i 0) from
      funext fun i => h _ ((w040889 L i).trans ((l _ _).trans (r _ _)))]

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem w341449 {Q : w209874 A} (h : v750849 Q) {r : A → ℕ → ℕ}
    (hr : Computable fun x : A × ℕ => r x.1 x.2) :
    v750849 fun a p _ v => Q a p fun i => v (r a i) := by
  obtain ⟨φ, hφ, h⟩ := h
  have h0 : v750849 fun a p _ v => (φ a).v795985 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (h0.comp Computable.id (l := fun a => (List.range ((φ a).v775217 + 1)).map (r a))
    (w686899.map (w686899.v377363 (w686899.v639272 hφ)) hr)).w587039 fun a p _ v => ?_
  rw [h]
  refine w717906 _ fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

def w888968 (B : Type) [Primcodable B] [Inhabited B] (n : ℕ) : B :=
  (Encodable.decode n : Option B).getD default

theorem w878225 [Inhabited B] (b : B) : w888968 B (Encodable.encode b) = b := by simp [w888968]

@[fun_prop] theorem w125740 [Inhabited B] {f : A → ℕ} (hf : Computable f) :
    Computable fun a => w888968 B (f a) :=
  Computable.option_getD (Computable.decode.comp hf) (Computable.const _)

variable {l : ℕ} [Fact l.Prime] [Primcodable w340002] (e : w340002 →+* PadicAlgCl l)

abbrev w579524 (l : ℕ) [Fact l.Prime] := ℕ → ℕ → PadicAlgCl l

noncomputable def w392675 (V : w579524 l) (n : ℕ) : PadicAlgCl l :=
  Nat.casesOn n.unpair.1 (e (w888968 w340002 n.unpair.2)) fun s => V s n.unpair.2

variable {e} {P Q : A → w579524 l → Prop} {F G : A → w579524 l → PadicAlgCl l}
  {Z Z' : A → w579524 l → List (PadicAlgCl l)}
end w242173.w954241
