import P.M46112
import P.M82279
import P.M26923
import P.M43720
import P.M78158
import P.M86301
import P.M28552

namespace w630365

open CategoryTheory NumberField Module w595962 w325710
open w293838 (w539110)

def v918386 : Prop := w731238 ∧ ∀ e C, (w313156.w299671 e C → v849713 (w582285 e C) ∧
  v502029 (w026530 e C) ∧ v028199 (w539110 e C) ∧ v954533 (fun T => w344547 T e C) Exists ∧
    v954533 (fun T δ => w174425 T δ e C) ExistsUnique) ∧ (v954533 (fun T => w344547 T e C) fun _ => True) ∧
    (Computable e → Computable₂ C →
      Computable (w582285 e C) ∧ Computable₂ (w026530 e C) ∧ Computable₂ (w539110 e C))

variable {K : w186652} {A : w864268 K} {b m : ℕ}

abbrev w864268.w521366 {F : Type} [Field F] (A : w864268 F) : w293838.w864268 F :=
  ⟨A.toGrp, A.proper, A.integral⟩

abbrev v297793 (A : w293838.w864268 K) : w864268 K := ⟨A.toGrp, A.proper, A.integral⟩

theorem w892896 {o : Fin m → _} {Z} : A.w848504 o Z ↔ A.w521366.w848504 o Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

variable [NumberField K]

theorem w032898 {w} : A.w966096 w ↔ A.w521366.w966096 w :=
  (w293838.w032898.trans (w954889 K A.w521366.w944370 w)).symm

theorem w921658 {δ} : A.w085875 b δ ↔ A.w521366.w085875 b δ :=
  and_congr_right' (forall₂_congr fun _ _ => w032898)

theorem w395860 : w731238 := by
  obtain ⟨h₁, h₂⟩ := w293838.w395860
  refine ⟨fun K _ => ⟨⟨(h₁ K).1.1, (h₁ K).1.2.2⟩, fun A => ?_⟩, fun F _ A => w293838.w496318 A.w521366,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · obtain ⟨-, a, b, c⟩ := (h₁ K).2 A.w521366
    exact ⟨w293838.w374468 A.w521366, fun _ => w032898, a.subset fun w => mt w032898.2, b, fun B => ⟨fun m o Z h =>
      ⟨fun k => (c B.w521366).1 m o Z (w892896.1 h) (w892896.1 k), fun ⟨f⟩ =>
        w892896.2 (w293838.w515974 (A := B.w521366) (B := A.w521366) f.symm (w892896.1 h))⟩,
      fun b δ f k => w921658.2 ((c B.w521366).2 b δ f (w921658.1 k))⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, v297793 A, h⟩
  · obtain ⟨K, _, A, d, w, h⟩ := (h₂ g).2.2.1
    exact ⟨K, ‹_›, v297793 A, d, w, mt w032898.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2.2 n n₀
    exact ⟨K, ‹_›, v297793 A, h⟩

theorem sound (e C) : v954533 (fun T => w344547 T e C) fun _ => True := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : v864631)) = v994059 β := funext fun v => by
    rw [v994059, Basis.equivFun_symm_apply]
  have e₂ : v994059 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  have h := w403414 e C K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at h
  rw [e₁]
  exact ⟨fun x hx => (h x hx).elim fun A k => ⟨v297793 (w293838.w893533 A), w921658.2
    (w293838.w921658.2 k.1), w892896.2 (w293838.w807485.w998697 k.2)⟩, fun _ _ => trivial⟩

theorem w562623 : v918386 := by
  refine ⟨w395860, fun e C => ⟨fun h => ?_, sound e C, (w293838.w562623.2 e C).2⟩⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := (w293838.w562623.2 e C).1 h
  refine ⟨fun K _ A S σ Λ k good => h₁ K A.w521366 S σ Λ k fun w hw => w032898.1 (good w hw),
    fun g d F _ _ A => h₂ g d F A.w521366, fun b n K _ d D => ?_, fun K _ n β T δ b t o => ?_,
    fun K _ n β T δ b t o => ?_⟩
  · obtain ⟨l, hl, k⟩ := h₃ b n K d D
    exact ⟨l.map v297793, (l.length_map _).trans_le hl, fun A good =>
      (k A.w521366 (w921658.1 good)).elim fun B k => ⟨v297793 B, List.mem_map_of_mem k.1, k.2⟩⟩
  · obtain ⟨_, mem, -, q⟩ := w293838.w186742 h K n β T δ b t o
    obtain rfl := Part.mem_some_iff.1 mem
    exact ⟨(sound e C K n β T δ b t o).1,
      fun A good => ((q A.w521366).1 (w921658.1 good)).imp fun _ => And.imp_right w892896.2⟩
  · obtain ⟨p, q⟩ := w293838.w300398 w211716 h K n β T δ b t o
    exact ⟨fun x hx => (p x hx).1.elim fun A k => ⟨v297793 A, w921658.2 ((p x hx).2 A k).1, w892896.2 k⟩,
      fun A good => (existsUnique_congr fun _ => and_congr_right' w892896).2 (q A.w521366 (w921658.1 good))⟩

end w630365
