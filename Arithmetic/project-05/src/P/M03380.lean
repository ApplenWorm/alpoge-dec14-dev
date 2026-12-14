module
public import P.M66698
public import P.M19983

@[expose] public section

namespace w439130.w966260.v534810
open w439130.w966260.Core w439130.w966260.w930355 w439130.w966260.w930355.w003757

section Calculus
variable {α : Type} [Primcodable α]

theorem w813507 : Computable fun a : ℕ => a := Computable.id

theorem w970657 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) k = k.factorial := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => (k + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => (q.2.1 + 1) * q.2.2 :=
    w040872 (w947723 (Computable.fst.comp Computable.snd) (w004186 1)) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (h := fun _ p => (p.1 + 1) * p.2) hf (w004186 1) step.to₂).of_eq fun _ => key _

theorem w031071 {G : ℕ → ℕ} {m n : α → ℕ} (hG : Computable G) (hm : Computable m) (hn : Computable n) :
    Computable fun a => G^[m a] (n a) := by
  have key : ∀ k a : ℕ, Nat.rec (motive := fun _ => ℕ) a (fun _ IH => G IH) k = G^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G k a).symm
  exact (Computable.nat_rec (h := fun _ p => G p.2) hm hn
    (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ => key _ _

theorem w368219 {f : ℕ → ℕ} (hf : Computable f) : Computable fun b => ∑ i ∈ Finset.range (b + 1), f i := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) k = ∑ i ∈ Finset.range k, f i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun x => x + f k) ih).trans (Finset.sum_range_succ f k).symm
  have step : Computable fun q : ℕ × ℕ × ℕ => q.2.2 + f q.2.1 :=
    w947723 (Computable.snd.comp Computable.snd) (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec (h := fun _ p => p.2 + f p.1) (w947723 w813507 (w004186 1)) (w004186 0) step.to₂).of_eq
    fun b => key (b + 1)

end Calculus

theorem w716199 {G : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} (hG : Computable G) (ht : Computable₂ w668957) :
    Computable₂ (w821661 G w668957) := by
  have key : ∀ s b j : ℕ, j ≤ s → Nat.rec (motive := fun _ => ℕ) (G (G^[4 * s] b))
      (fun y IH => w668957 (G (G^[4 * (s - (y + 1))] b)) (2 * IH) + 4 * IH + 2 * G (G (G^[4 * (s - (y + 1))] b))) j =
      w821661 G w668957 j (G^[4 * (s - j)] b) := by
    intro s b j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      have e : 4 + 4 * (s - (j + 1)) = 4 * (s - j) := by omega
      have e' : G^[4] (G^[4 * (s - (j + 1))] b) = G^[4 * (s - j)] b := by rw [← Function.iterate_add_apply, e]
      rw [w821661, e']
      exact congrArg (fun x => w668957 (G (G^[4 * (s - (j + 1))] b)) (2 * x) + 4 * x +
        2 * G (G (G^[4 * (s - (j + 1))] b))) (ih (by omega))
  have hs : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hy : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have hq : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd
  have hsub : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 - (q.2.1 + 1) :=
    Primrec.nat_sub.to_comp.comp hs (w947723 hy (w004186 1))
  have hβ : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2) :=
    hG.comp (w031071 hG (w040872 (w004186 4) hsub) hb)
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => w668957 (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) (2 * q.2.2) +
      4 * q.2.2 + 2 * G (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) :=
    w947723 (w947723 (ht.comp hβ (w040872 (w004186 2) hq)) (w040872 (w004186 4) hq)) (w040872 (w004186 2) (hG.comp hβ))
  have base : Computable fun a : ℕ × ℕ => G (G^[4 * a.1] a.2) :=
    hG.comp (w031071 hG (w040872 (w004186 4) Computable.fst) Computable.snd)
  refine Computable₂.mk ((Computable.nat_rec (h := fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
    w668957 (G (G^[4 * (a.1 - (p.1 + 1))] a.2)) (2 * p.2) + 4 * p.2 + 2 * G (G (G^[4 * (a.1 - (p.1 + 1))] a.2)))
    Computable.fst base step.to₂).of_eq fun a => (key a.1 a.2 a.1 le_rfl).trans ?_)
  rw [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply]

theorem w854938 : Computable w218129 ∧ Computable w402889.w255616 ∧
    Computable v633830.w888053 ∧ Computable w681729 ∧ Computable w781288.w118327 ∧
    Computable w251779.w212562 ∧ Computable w974133.w532063 ∧
    Computable w549963.w017038 ∧ Computable w314825 ∧ Computable w353694 ∧ Computable w491716 := by
  delta w218129 w402889.w255616 v633830.w888053 v633830.w074487 v633830.w249736
    v633830.w227166 v633830.w774553 w681729 w781288.w118327 w251779.w212562
    w251779.w701933 w251779.w019453 w251779.w566407
    w251779.w285519 w974133.w532063 w974133.w863038
    w974133.w950061 w549963.w017038 w549963.w494040 w549963.w802950 w549963.w589994
    w549963.w597708 w314825 w491716 w353694 w621050
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  repeat' first
    | with_reducible exact w813507
    | with_reducible exact w004186 _
    | with_reducible apply w947723
    | with_reducible apply w040872
    | with_reducible apply v100079
    | with_reducible apply w970657

theorem w900748 : Computable w391297 := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := w854938
  have field : Computable (w781288.w720181 w681729) := w947723 ((w368219 hP).comp hI) hI
  have values : Computable w054115 := hF.comp (w947723 (w947723 (w040872 (w004186 2) w813507) (w004186 1)) hS)
  have u₁ : Computable fun b => w054115 b + 2 * b + 2 := w947723 (w947723 values (w040872 (w004186 2) w813507)) (w004186 2)
  have w188269 := w947723 (hF.comp u₁) u₁
  have family : Computable (w261752.w386924 w549963.w017038 w054115) := w947723 (hF.comp w188269) w188269
  have v₀ : Computable fun b : ℕ => 2 * (b * b + b) := w040872 (w004186 2) (w947723 (w040872 w813507 w813507) w813507)
  have v₁ := w947723 (w947723 w813507 v₀) (w040872 w813507 v₀)
  have v₂ := w947723 (hC.comp v₁) v₁
  have v₃ : Computable fun b : ℕ => b + 1 := w947723 w813507 (w004186 1)
  have rep : Computable (w406237 w974133.w532063) :=
    w040872 v₃ (w040872 v₃ (w947723 v₂ (w040872 w813507 (hC.comp v₂))))
  have parts : Computable (w638529 (w781288.w720181 w681729) w251779.w212562
      w974133.w532063) := w947723 (w947723 (w947723 (w947723 field hE) rep) values) family
  delta w391297
  generalize w638529 (w781288.w720181 w681729) w251779.w212562
    w974133.w532063 = G at parts ⊢
  have step : Computable (w579509 G) := w947723 w813507 parts
  exact w947723 (step.comp (w947723 (step.comp (step.comp (step.comp step))) hN)) (w970657 (w947723 parts w813507))

theorem w645218 {w927159 : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} (hk : Computable w927159) (ht : Computable₂ w668957) :
    Computable₂ (w952583 w927159 w668957) := by
  obtain ⟨w512847, hH, hD, -, -, -, -, -, -, -, hF⟩ := w854938
  have hG : Computable (w141935 v633830.w888053 w402889.w255616 w391297
      fun b => w927159 (w491716 b)) :=
    w368219 (w947723 (w947723 (w947723 (w947723 (w947723 hD w512847) hH) w900748) (hk.comp hF))
      (w040872 (w004186 100) (v100079 (w947723 w813507 (w004186 1)) (w004186 5))))
  have hF₁ : Computable fun p : ℕ × ℕ => w491716 p.1 := hF.comp Computable.fst
  have hT : Computable₂ fun b m => 2 * w509768 w491716 w668957 b m :=
    Computable₂.mk (w040872 (w004186 2) (w040872 (w947723 (ht.comp hF₁ Computable.snd) (w004186 1)) hF₁))
  have hb : Computable fun p : ℕ × ℕ => p.1 + 2 * p.2 + 5 :=
    w947723 (w947723 Computable.fst (w040872 (w004186 2) Computable.snd)) (w004186 5)
  exact Computable₂.mk ((w716199 hG hT).comp Computable.fst hb)

theorem w747928 {w927159 : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} (hV : w537669 w927159 w668957) (hk : Computable w927159)
    (ht : Computable₂ w668957) : w351061.w253360 :=
  ⟨w952583 w927159 w668957, w645218 hk ht, w922504 hV⟩

end w439130.w966260.v534810
